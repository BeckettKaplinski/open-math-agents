import OMAReductions.R_oeis_a087595_R1_H2_R1_H2_R1_H2_R1

/-!
One common prime of successive digit differences over an interval of lengths.

The shape calculation and the prime-divisor order argument adapt DigitWalks800
in proofs/oeis-a087595.R1.H2.R1.H2.R1.H1.lean from lefttosolve2/open-math-agents.
That proof in turn credits @ErwinTxp's shorter interval.

We select words by rank among paths with the same absolute steps.
For the 19 unit steps, the suffix counts satisfy the recurrence from the
matching polynomial X^10 - 9 X^8 + 28 X^6 - 35 X^4 + 15 X^2 - 1
of the path on ten digits. The proof checks each short path directly.
It proves uniformly that repeating the leading digit adds only leading
zeros to the differences.

The order test supplies a common divisor F of p-1 for every prime divisor p.
Here F squared can be too small. The cubic bound and a discriminant check
exclude the remaining possibility of a product of two factors.
-/

namespace SharedDifference

open OMA.S_oeis_a087595

private def changes (l : List ℕ) : List ℕ :=
  List.zipWith (fun a b : ℕ => Int.natAbs ((a : ℤ) - (b : ℤ))) l l.tail

private theorem prefix_zeros (t : ℕ) (l : List ℕ) :
    changes (0 :: (List.replicate t 0 ++ l)) =
    List.replicate t 0 ++ changes (0 :: l) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append]
    exact congrArg (List.cons 0) ih

private theorem shape (A t : ℕ) (hA : 0 < A) :
    (Nat.digits 10 (A * 10^(t+2) + 1)).length = (Nat.digits 10 A).length + t + 2 ∧
    dd (A * 10^(t+2) + 1) = dd (10*A) * 10^(t+1) + 1 := by
  have he : A * 10^(t+2) + 1 = 1 + 10 * (10^(t+1)*A) := by ring
  have hd : Nat.digits 10 (A * 10^(t+2) + 1) =
      1 :: 0 :: (List.replicate t 0 ++ Nat.digits 10 A) := by
    rw [he, Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide)),
      Nat.digits_base_pow_mul (by decide) hA, List.replicate_succ, List.cons_append]
  constructor
  · rw [hd]
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega
  · change Nat.ofDigits 10 (changes (Nat.digits 10 (A * 10^(t+2) + 1))) =
      Nat.ofDigits 10 (changes (Nat.digits 10 (10*A))) * 10^(t+1) + 1
    rw [hd, Nat.digits_base_mul (by decide) hA]
    change 1 + 10 * Nat.ofDigits 10 (changes (0 :: (List.replicate t 0 ++ Nat.digits 10 A))) = _
    rw [prefix_zeros, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, List.length_replicate]
    ring

private def rep (d t : ℕ) := d * ((10^t-1)/9)

private lemma rep_id (t : ℕ) : 9 * ((10^t-1)/9) + 1 = 10^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    omega

private lemma rep_digits (d t : ℕ) (h : 0 < d) (lt : d < 10) :
    Nat.digits 10 (rep d t) = List.replicate t d := by
  induction t with
  | zero => simp [rep]
  | succ t ih =>
    have step : rep d (t+1) = d + 10 * rep d t := by
      have ht := rep_id t
      have hs := rep_id (t+1)
      rw [pow_succ] at hs
      unfold rep
      rw [show (10^(t+1)-1)/9 = 1 + 10*((10^t-1)/9) by rw [pow_succ]; omega]
      ring
    rw [step, Nat.digits_add 10 (by decide) d _ lt (Or.inl h.ne'), ih, List.replicate_succ]

private lemma const_changes (d t : ℕ) :
    changes (d :: List.replicate t d) = List.replicate t 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.replicate_succ]
    change Int.natAbs ((d : ℤ)-d) :: changes (d :: List.replicate t d) = _
    rw [sub_self, ih]
    rfl

private lemma extend_changes (l : List ℕ) (d t : ℕ) (h : l.getLast? = some d) :
    changes (l ++ List.replicate t d) = changes l ++ List.replicate t 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil =>
      have ha : a = d := by simpa using h
      subst a
      exact const_changes d t
    | cons b l =>
      rw [List.cons_append, List.cons_append]
      change Int.natAbs ((a : ℤ)-b) :: changes ((b :: l) ++ List.replicate t d) =
        Int.natAbs ((a : ℤ)-b) :: (changes (b :: l) ++ List.replicate t 0)
      exact congrArg (List.cons _) (ih (by simpa using h))

private def prefixA (w d t : ℕ) := w + 10^28 * rep d t

private theorem extend_shape (w d t : ℕ)
    (hw : 0 < w) (len : (Nat.digits 10 w).length = 28)
    (hd : 0 < d) (lt : d < 10) (last : (0 :: Nat.digits 10 w).getLast? = some d) :
    (Nat.digits 10 (prefixA w d t)).length = 28 + t ∧
    dd (10 * prefixA w d t) = dd (10*w) := by
  have eq : Nat.digits 10 (prefixA w d t) = Nat.digits 10 w ++ List.replicate t d := by
    rw [← rep_digits d t hd lt, Nat.digits_append_digits (by decide), len]
    rfl
  have pos : 0 < prefixA w d t := Nat.add_pos_left hw _
  constructor
  · rw [eq, List.length_append, List.length_replicate, len]
  · change Nat.ofDigits 10 (changes (Nat.digits 10 (10 * prefixA w d t))) =
      Nat.ofDigits 10 (changes (Nat.digits 10 (10*w)))
    rw [Nat.digits_base_mul (by decide) pos, Nat.digits_base_mul (by decide) hw, eq,
      ← List.cons_append, extend_changes _ _ _ last, Nat.ofDigits_append_replicate_zero]


/-- Evaluate a power modulo n in base 8. The explicit fuel bound
is checked along with each use, so running out cannot prove a false fact. -/
private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | t+1, k =>
    if k = 0 then 1 % n else
    ((mpow n a t (k/8))^8 * a^(k%8)) % n

private theorem mpow_eq (n a t k : ℕ) (hk : k < 8^t) :
    mpow n a t k = a^k % n := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, mpow]
  | succ t ih =>
    rw [mpow]
    split
    · rename_i he
      simp [he]
    · rw [pow_succ] at hk
      rw [ih (k/8) (by omega), Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [← pow_mul, ← pow_add, show k/8 * 8 + k%8 = k by omega]

private theorem pock (n r a : ℕ)
    (hn : 1 < n) (hr : 0 < r) (hd : 5^r ∣ n-1)
    (x : ℕ) (hx : x = a^((n-1)/5) % n)
    (h5 : x^5 % n = 1) (hc : Nat.gcd n (x-1) = 1) :
    ∀ p : ℕ, p.Prime → p ∣ n → 5^r ∣ p-1 := by
  intro p hp hpn
  have hp1 := hp.one_lt
  have : Fact p.Prime := ⟨hp⟩
  have hxq : (x : ZMod p) = (a : ZMod p)^((n-1)/5) := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', hx, Nat.mod_mod_of_dvd _ hpn]
  have hx5 : (x : ZMod p)^5 = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff']
    rw [← Nat.mod_mod_of_dvd _ hpn, h5]
  have hne : (x : ZMod p) ≠ 1 := by
    intro h
    rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff'] at h
    have hpd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (show n.Coprime (x-1) from hc) hpn hpd)
  have hdiv : 5 ∣ n-1 := dvd_trans (dvd_pow_self _ (ne_of_gt hr)) hd
  have ha : (a : ZMod p)^(n-1) = 1 := by
    conv_lhs => rhs; rw [← Nat.div_mul_cancel hdiv]
    rw [pow_mul, ← hxq, hx5]
  have hanz : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : n-1 ≠ 0)] at ha
    exact zero_ne_one ha
  let d := orderOf (a : ZMod p)
  obtain ⟨s, hs⟩ := (show d ∣ n-1 from orderOf_dvd_of_pow_eq_one ha)
  have hns : ¬ 5 ∣ s := by
    rintro ⟨v, hv⟩
    have he : (n-1)/5 = d*v :=
      Nat.div_eq_of_eq_mul_left (by decide) (by rw [hs, hv]; ring)
    apply hne
    rw [hxq, he, pow_mul]
    exact (congrArg (fun y : ZMod p => y^v) (pow_orderOf_eq_one (a : ZMod p))).trans
      (one_pow v)
  have hpow : 5^r ∣ d := by
    rw [hs] at hd
    have hcop := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hns).pow_left r
    exact hcop.dvd_of_dvd_mul_right hd
  have hpd : d ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hanz)
  exact dvd_trans hpow hpd


private theorem splitObstruction (F a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hf : 2 < F)
    (h : 2 * ((1+F*a)*(1+F*b)) < F^3) :
    let v := ((1+F*a)*(1+F*b)-1) / F
    let s := v % F
    let t := v / F
    4*t ≤ s^2 ∧ IsSquare (s^2 - 4*t) := by
  have hf' : 0 < F := by omega
  have hprod : 2*(a*b) < F := by
    apply Nat.lt_of_mul_lt_mul_left (a := F^2)
    nlinarith
  have sum : a + b < F := by
    have : a+b ≤ a*b+1 := by nlinarith
    omega
  have div : ((1+F*a)*(1+F*b)-1) / F = a+b+F*(a*b) := by
    rw [show (1+F*a)*(1+F*b) = 1 + F*(a+b+F*(a*b)) by ring,
      Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hf']
  dsimp only
  rw [div, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sum,
      Nat.add_mul_div_left _ _ hf', Nat.div_eq_of_lt sum, zero_add]
  constructor
  · nlinarith [sq_nonneg ((a:ℤ)-b)]
  · rcases le_total b a with h|h
    · refine ⟨a-b,?_⟩
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      apply Nat.sub_eq_of_eq_add
      ring
    · refine ⟨b-a,?_⟩
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      apply Nat.sub_eq_of_eq_add
      ring

private def pass (n F : ℕ) : Bool :=
  let v := (n-1)/F
  let s := v%F
  let t := v/F
  let D := s^2 - 4*t
  decide (n < F^2 ∨ (2*n < F^3 ∧ (s^2 < 4*t ∨ (Nat.sqrt D)^2 ≠ D)))

private theorem pass_sound (n F : ℕ) (hn : 1 < n) (hf : 2 < F) (hd : F ∣ n-1)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ n → F ∣ p-1) (check : pass n F) : n.Prime := by
  by_contra hc
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp1 : 1 < p := hp.one_lt
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp2 : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  obtain ⟨a,ea⟩ := hdiv p hp hpn
  have ep : p = 1+F*a := by omega
  have ha : 0 < a := by
    by_contra! hz
    rw [show a=0 by omega, mul_zero] at ep
    omega
  have hle : F ≤ p := by
    have := Nat.le_mul_of_pos_right F ha
    omega
  obtain ⟨k,ek⟩ := hpn
  have hk : 1 < k := by
    have : p*p ≤ p*k := by rw [← ek, ← sq]; exact hp2
    exact lt_of_lt_of_le hp1 (Nat.le_of_mul_le_mul_left this (by omega))
  have hkdiv : F ∣ k-1 := by
    have e : n-1 = (k-1) + F*(a*k) := by
      rw [ek, ep, add_mul, one_mul, mul_assoc]
      omega
    rw [e] at hd
    exact (Nat.dvd_add_iff_left (dvd_mul_right F _)).mpr hd
  obtain ⟨b,eb⟩ := hkdiv
  have hb : 0 < b := by
    by_contra! hz
    rw [show b=0 by omega, mul_zero] at eb
    omega
  have en : n = (1+F*a)*(1+F*b) := by rw [ek, ← ep, show k = 1+F*b by omega]
  unfold pass at check
  dsimp only at check
  rcases of_decide_eq_true check with h|⟨h,h'⟩
  · exact Nat.not_lt_of_le ((Nat.pow_le_pow_left hle 2).trans hp2) h
  · rw [en] at h h'
    obtain ⟨h₁,⟨z,h₂⟩⟩ := splitObstruction F a b ha hb hf h
    rcases h' with h'|h'
    · exact Nat.not_lt_of_le h₁ h'
    · apply h'
      rw [h₂, Nat.sqrt_eq, sq]

private def good (n r a : ℕ) : Bool :=
  let x := mpow n a 1800 ((n-1)/5)
  decide (1 < n ∧ 0 < r ∧ n < 8^1800 ∧ 5^r ∣ n-1 ∧
    x^5 % n = 1 ∧ Nat.gcd n (x-1) = 1) && pass n (5^r)

private theorem good_prime {n r a : ℕ} (ok : good n r a) : n.Prime := by
  unfold good at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨info,small⟩ := ok
  obtain ⟨hn,hr,hu,hd,h5,hc⟩ := of_decide_eq_true info
  have hf : 2 < 5^r := by
    have hx : 5^1 ≤ (5:ℕ)^r := Nat.pow_le_pow_right (by decide) hr
    omega
  exact pass_sound n _ hn hf hd
    (pock n r a hn hr hd _ (mpow_eq n a 1800 _ ((Nat.div_le_self _ _).trans_lt (by omega))) h5 hc)
    small


def B : ℕ := 2121332311111111111111111117
def Q : ℕ := B * 10^772 + 1

private def row (j w d a : ℕ) : Bool :=
  decide (0 < w ∧ (Nat.digits 10 w).length = 28 ∧ 0 < d ∧ d < 10 ∧
    (0 :: Nat.digits 10 w).getLast? = some d ∧ dd (10*w) = B) &&
    good (prefixA w d j * 10^773 + 1) 773 a

private def represented (j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 801 + j ∧ dd p = Q

private theorem row_sound {j w d a : ℕ} (h : row j w d a) : represented j := by
  rw [row, Bool.and_eq_true] at h
  obtain ⟨hw, hl, hd, hu, he, hv⟩ := of_decide_eq_true h.1
  obtain ⟨h₁,h₂⟩ := extend_shape w d j hw hl hd hu he
  obtain ⟨len,diff⟩ := shape (prefixA w d j) 771 (Nat.add_pos_left hw _)
  rw [show 771+2=773 by decide, h₁] at len
  rw [show 771+2=773 by decide, show 771+1=772 by decide, h₂,hv] at diff
  have e : 28+j+771+2 = 801+j := by omega
  exact ⟨_, good_prime h.2, len.trans e, diff⟩

private def rows : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | i, (w,d,a) :: xs => row i w d a && rows (i+1) xs

private theorem block {i : ℕ} {L : List (ℕ × ℕ × ℕ)} (ok : rows i L)
    (j : ℕ) (hl : i ≤ j) (hu : j < i + L.length) : represented j := by
  induction L generalizing i with
  | nil => simp at hu; omega
  | cons e L ih =>
    obtain ⟨w,d,a⟩ := e
    simp only [rows, Bool.and_eq_true] at ok
    simp only [List.length_cons] at hu
    rcases hl.eq_or_lt with h|h
    · subst j; exact row_sound ok.1
    · exact ih ok.2 (by omega) (by omega)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
theorem commonPrime : Q.Prime :=
  good_prime (a:=2) (r:=772) (by decide +kernel)


private def span (i k : ℕ) : Prop := ∀ j, i ≤ j → j < k → represented j

private theorem chain {i j k : ℕ} (l : span i j) (r : span j k) : span i k := by
  intro n hn hk
  rcases lt_or_ge n j with h|h
  · exact l n hn h
  · exact r n h hk

private theorem batch {i k : ℕ} {L : List (ℕ × ℕ × ℕ)}
    (ok : rows i L) (eq : i + L.length = k) : span i k := by
  intro j lo hi
  exact block ok j lo (eq.symm ▸ hi)

-- For each consecutive length the entries are the 28-digit word,
-- its leading digit, and an order witness.

private def path801 : List (ℕ × ℕ × ℕ) :=
  [(9786741365678765454343456767, 9, 2),
   (1324363523456765456567654567, 1, 3),
   (7542369743232121234565456567, 7, 2),
   (3564585367878987676765656567, 3, 2),
   (3102147967656545456543456787, 3, 2),
   (7564363521212123434545434567, 7, 2),
   (1346747589898765654545656787, 1, 2),
   (5786747967878767654565676767, 5, 2),
   (1346585301012343454545654567, 1, 2),
   (3542147523454323234567878787, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from801 : span 0 10 :=
  batch (L := path801) (by decide +kernel) (by rfl)

private def path811 : List (ℕ × ℕ × ℕ) :=
  [(3102303523434345678767876787, 3, 2),
   (9786585367654567678787676787, 9, 2),
   (5324303145678767876787678987, 5, 2),
   (3564585367676567878767678787, 3, 3),
   (3120147965432345454567898767, 3, 2),
   (3102363587676565456765456767, 3, 2),
   (3564303523212123432123456567, 3, 2),
   (1342363521234567898767656767, 1, 2),
   (1342141367676543456765678787, 1, 2),
   (9768963587898765654567898987, 9, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from811 : span 10 20 :=
  batch (L := path811) (by decide +kernel) (by rfl)

private def path821 : List (ℕ × ℕ × ℕ) :=
  [(3546585743210123432323456767, 3, 2),
   (3568747523234567878987654567, 3, 3),
   (7568747587678987676543456787, 7, 3),
   (9768969743432343432343456767, 9, 3),
   (9764525743456543212123234567, 9, 2),
   (9764525367676565676787898767, 9, 7),
   (7986585745434343456565678987, 7, 2),
   (7986747523434343212323454567, 7, 2),
   (3546747523454565656565656787, 3, 2),
   (7568963587654565654343456767, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from821 : span 20 30 :=
  batch (L := path821) (by decide +kernel) (by rfl)

private def path831 : List (ℕ × ℕ × ℕ) :=
  [(5342147587654545654345654567, 5, 2),
   (7542303523454545434565678787, 7, 2),
   (7568963587878787676543456767, 7, 2),
   (5768747523210121232323234567, 5, 2),
   (9786525301212345678765456787, 9, 2),
   (7568963521210123432323454567, 7, 2),
   (7986585301212343232345434567, 7, 3),
   (5786585365676543456767676567, 5, 2),
   (5786585367878787878787656567, 5, 2),
   (5786747967678789898767878787, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from831 : span 30 40 :=
  batch (L := path831) (by decide +kernel) (by rfl)

private def path841 : List (ℕ × ℕ × ℕ) :=
  [(7986585367654545456567876567, 7, 2),
   (1346741367876765656545454567, 1, 2),
   (1346585301234565676565656767, 1, 2),
   (3564303587654567656789898787, 3, 2),
   (3542369745676787656567876767, 3, 7),
   (1346585743454567656565676567, 1, 2),
   (3564525743234321234345678767, 3, 2),
   (5786525743432343456787656567, 5, 2),
   (7564363587876567878765456767, 7, 3),
   (3542141365456765456787656567, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from841 : span 40 50 :=
  batch (L := path841) (by decide +kernel) (by rfl)

private def path851 : List (ℕ × ℕ × ℕ) :=
  [(9764303521210123234323456567, 9, 2),
   (7542147965456765676545676567, 7, 2),
   (7546585301234565678987898767, 7, 2),
   (7986741365656545656567876767, 7, 2),
   (7546747523432121212345678767, 7, 2),
   (3542369745434565656567878987, 3, 2),
   (1346747587678765678787878787, 1, 2),
   (9786585365678989898789898787, 9, 2),
   (7542147523234323232345678767, 7, 2),
   (7986525743456765676765434567, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from851 : span 50 60 :=
  batch (L := path851) (by decide +kernel) (by rfl)

private def path861 : List (ℕ × ℕ × ℕ) :=
  [(1324363589878765676767876767, 1, 2),
   (1342141365678787876567898987, 1, 2),
   (5342303587898789876545434567, 5, 2),
   (7568963587654343212343456787, 7, 7),
   (1346585743434567898987676567, 1, 2),
   (3102363589876789878767898987, 3, 2),
   (7564525745454565434567898767, 7, 2),
   (5786525365456787676545678987, 5, 2),
   (3568963521234565456787878767, 3, 2),
   (3568741367898987654345454567, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from861 : span 60 70 :=
  batch (L := path861) (by decide +kernel) (by rfl)

private def path871 : List (ℕ × ℕ × ℕ) :=
  [(3546585301232323456565456787, 3, 7),
   (5342147521010123234545676567, 5, 2),
   (1346747523456567878787898767, 1, 2),
   (7568963145456545654323456767, 7, 2),
   (5768741365454345654567878767, 5, 2),
   (7986525743234565454343456787, 7, 2),
   (5320141367654545676565456787, 5, 2),
   (3124585745456765456567656567, 3, 2),
   (5764303523434543454345454567, 5, 3),
   (5346585365456787678789878767, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from871 : span 70 80 :=
  batch (L := path871) (by decide +kernel) (by rfl)

private def path881 : List (ℕ × ℕ × ℕ) :=
  [(1324369745454321234345454567, 1, 2),
   (5324525745656765454565676787, 5, 2),
   (1342303521010121232345678987, 1, 2),
   (3568747521232345656787676767, 3, 2),
   (1346747523454323234567654567, 1, 2),
   (9764303587878767898765678787, 9, 2),
   (5324303145678987656567676567, 5, 2),
   (3102363589876567656565656787, 3, 3),
   (9764585365656565656565434567, 9, 2),
   (5342363143212343456789898787, 5, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from881 : span 80 90 :=
  batch (L := path881) (by decide +kernel) (by rfl)

private def path891 : List (ℕ × ℕ × ℕ) :=
  [(5346525743432101210123456567, 5, 2),
   (3102369743434345678789898767, 3, 2),
   (3542147523234345434545678987, 3, 2),
   (5342369745456787654345678987, 5, 2),
   (3124303587678787654545656787, 3, 2),
   (7546747967676565676787676787, 7, 2),
   (5342147967676765654567876767, 5, 2),
   (5342141365434567678987678767, 5, 2),
   (5320147587654565654545678987, 5, 7),
   (5764303587878767654545454567, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from891 : span 90 100 :=
  batch (L := path891) (by decide +kernel) (by rfl)

private def path901 : List (ℕ × ℕ × ℕ) :=
  [(5786525301210123456543434567, 5, 3),
   (3120147967678789876567678987, 3, 3),
   (5764585365656765654545656787, 5, 3),
   (5764585745456567876765656567, 5, 2),
   (9768963145454567898987878787, 9, 2),
   (3542141367876567878787656767, 3, 2),
   (7542303145676765654345456567, 7, 2),
   (7564585745434343456545676767, 7, 2),
   (9786585367678989878987678787, 9, 2),
   (1320147967678987878989878767, 1, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from901 : span 100 110 :=
  batch (L := path901) (by decide +kernel) (by rfl)

private def path911 : List (ℕ × ℕ × ℕ) :=
  [(3124585301232121234323456567, 3, 3),
   (7564303521234323456567898987, 7, 2),
   (1342147587678767678989876767, 1, 2),
   (1346525367898989876543454567, 1, 3),
   (1320147587656545678765456567, 1, 2),
   (1320147523456767656565678767, 1, 7),
   (9764363145454323434545456767, 9, 3),
   (9768747587676787876767654567, 9, 2),
   (3542147967654565454323434567, 3, 2),
   (7568963143210123234567656787, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from911 : span 110 120 :=
  batch (L := path911) (by decide +kernel) (by rfl)

private def path921 : List (ℕ × ℕ × ℕ) :=
  [(5342147965656787878765654567, 5, 2),
   (5768741365434567876765678787, 5, 2),
   (3546525365656565656545676567, 3, 2),
   (1342369743454543232345656767, 1, 3),
   (1342303145654323234565656787, 1, 2),
   (7542363523456765456565656567, 7, 2),
   (7986585365432323234567676787, 7, 2),
   (5320147587654321232323454567, 5, 2),
   (1342303145434567678765654567, 1, 2),
   (1342141367876767876545678787, 1, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from921 : span 120 130 :=
  batch (L := path921) (by decide +kernel) (by rfl)

private def path931 : List (ℕ × ℕ × ℕ) :=
  [(7564585365434345678987678787, 7, 7),
   (9764303587876789898789876767, 9, 3),
   (3568963521234323434567878987, 3, 2),
   (9786741301234545456543456567, 9, 2),
   (1320141365654545656789878987, 1, 2),
   (3564585745454565676565678767, 3, 2),
   (3546747523456565654345656767, 3, 2),
   (7546741365454343454323456767, 7, 2),
   (7568741365676787878789898787, 7, 2),
   (1346747589878789898767876787, 1, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from931 : span 130 140 :=
  batch (L := path931) (by decide +kernel) (by rfl)

private def path941 : List (ℕ × ℕ × ℕ) :=
  [(5768969743212345676787876787, 5, 3),
   (9786741301234321234565456767, 9, 3),
   (5324585301010101234567676787, 5, 2),
   (3124363145434323456567678787, 3, 2),
   (5342303143434565432123456567, 5, 2),
   (9768963145678787654343456787, 9, 2),
   (5324525367654567898787878787, 5, 2),
   (7564363587656545454567876787, 7, 2),
   (1324369743210121234543434567, 1, 2),
   (9764303143212345654543234567, 9, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from941 : span 140 150 :=
  batch (L := path941) (by decide +kernel) (by rfl)

private def path951 : List (ℕ × ℕ × ℕ) :=
  [(7542369743432343456545456767, 7, 3),
   (5320141367654545676787876767, 5, 2),
   (9764525365432343432323456567, 9, 2),
   (3564363589878987898767678987, 3, 2),
   (5768963143432345656567878767, 5, 2),
   (3568741301210101234345678767, 3, 3),
   (9768969745434565456767898987, 9, 2),
   (9768963145432323212343456567, 9, 2),
   (5786747587676565454567678767, 5, 2),
   (3564585745678787876789878987, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from951 : span 150 160 :=
  batch (L := path951) (by decide +kernel) (by rfl)

private def path961 : List (ℕ × ℕ × ℕ) :=
  [(7564363587656765434567656567, 7, 3),
   (1346585365456787676787898767, 1, 2),
   (7986741365678787676565676787, 7, 2),
   (5768741367678767654543434567, 5, 2),
   (1324369743232121232345656767, 1, 2),
   (5346747965456787676543456567, 5, 7),
   (9768963145456767878767898787, 9, 2),
   (5342147587676567656765456787, 5, 2),
   (1346747965676545434321234567, 1, 2),
   (3120147589876565434567676787, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from961 : span 160 170 :=
  batch (L := path961) (by decide +kernel) (by rfl)

private def path971 : List (ℕ × ℕ × ℕ) :=
  [(5786525743454545434567654567, 5, 2),
   (5320147587656787876543456787, 5, 2),
   (1324525365454567876767654567, 1, 2),
   (5342147965676789878787678987, 5, 2),
   (3564585367878787876543456767, 3, 3),
   (5346525745454567876787676567, 5, 2),
   (5764585365456767898765654567, 5, 2),
   (5768747523232321210123456767, 5, 2),
   (7546585301210123456567656767, 7, 2),
   (1346747587678767676565678767, 1, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from971 : span 170 180 :=
  batch (L := path971) (by decide +kernel) (by rfl)

private def path981 : List (ℕ × ℕ × ℕ) :=
  [(5346585743234345456765678787, 5, 2),
   (9786741365656565456545456567, 9, 2),
   (3564363143454545456767876567, 3, 2),
   (5764303143456565676765454567, 5, 2),
   (9786585367676565434343454567, 9, 2),
   (3568963589898987678987678987, 3, 2),
   (7542363143456787876789878767, 7, 2),
   (3542141367878787878787878787, 3, 2),
   (7542147965656565432123234567, 7, 2),
   (5764585367678767676567656767, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from981 : span 180 190 :=
  batch (L := path981) (by decide +kernel) (by rfl)

private def path991 : List (ℕ × ℕ × ℕ) :=
  [(1342303143234345456789898767, 1, 2),
   (5346525743434567876767678767, 5, 3),
   (1346585743432101234567878787, 1, 3),
   (3546747965432123456565676767, 3, 2),
   (5768741367678767898987656787, 5, 2),
   (5346585745656765676765656567, 5, 2),
   (3102147523210123434345676567, 3, 3),
   (7564363587898765434345678787, 7, 2),
   (7986525365678767876787678767, 7, 2),
   (3124585367876765656567898787, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from991 : span 190 200 :=
  batch (L := path991) (by decide +kernel) (by rfl)

private def path1001 : List (ℕ × ℕ × ℕ) :=
  [(3564525745678789898987656767, 3, 2),
   (7564363143210101012345656767, 7, 3),
   (9764369743234323456545678787, 9, 2),
   (9768969743234545434323434567, 9, 2),
   (1342303145456543456543456787, 1, 2),
   (3124525745434545434545678987, 3, 2),
   (1342363587676767656787678767, 1, 2),
   (1342369743456567656767678987, 1, 2),
   (7986525743234543434543434567, 7, 2),
   (5764525301232123434543234567, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1001 : span 200 210 :=
  batch (L := path1001) (by decide +kernel) (by rfl)

private def path1011 : List (ℕ × ℕ × ℕ) :=
  [(9768969745656543454565678787, 9, 2),
   (3542363587654567876543456767, 3, 2),
   (1320147965676543434565676567, 1, 2),
   (7564363523232123434343456567, 7, 2),
   (3102363587654345454345656767, 3, 2),
   (3542303587654565678789876787, 3, 2),
   (3546585745454565432345656767, 3, 2),
   (1342363587878789876545676567, 1, 2),
   (1342141301234345656787876767, 1, 3),
   (3546525743232123454323234567, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1011 : span 210 220 :=
  batch (L := path1011) (by decide +kernel) (by rfl)

private def path1021 : List (ℕ × ℕ × ℕ) :=
  [(7568747967676787878989878787, 7, 2),
   (1324363587654543456567676787, 1, 2),
   (3542303587656545454565676787, 3, 2),
   (3546741365654565454543456567, 3, 2),
   (1342363143456787876767676567, 1, 2),
   (3564525365656767676545676567, 3, 2),
   (7546585365432323212123454567, 7, 2),
   (3564369743234543456565456787, 3, 7),
   (9786741367678987654565454567, 9, 2),
   (7546585745656787678787676767, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1021 : span 220 230 :=
  batch (L := path1021) (by decide +kernel) (by rfl)

private def path1031 : List (ℕ × ℕ × ℕ) :=
  [(5346525301232123456787898767, 5, 2),
   (1324303589878767654567876787, 1, 3),
   (3102303143454565676565456787, 3, 2),
   (1346525365678765434567656767, 1, 2),
   (5768963521234343232323456787, 5, 2),
   (3120147967898767878987676767, 3, 2),
   (7986747965456565456545678987, 7, 3),
   (1324525743454565676765656787, 1, 2),
   (1320147521234343454345456767, 1, 2),
   (7542147523454323456565434567, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1031 : span 230 240 :=
  batch (L := path1031) (by decide +kernel) (by rfl)

private def path1041 : List (ℕ × ℕ × ℕ) :=
  [(7568747523434543212345676767, 7, 2),
   (9786585365432121234567876787, 9, 2),
   (9786747967878787654543234567, 9, 7),
   (9768963143454565676543456767, 9, 2),
   (3542141367876567654345676567, 3, 2),
   (9786747521210121234567876567, 9, 2),
   (3102363587876787878989898787, 3, 3),
   (5324525365454545678765456787, 5, 3),
   (3102363587898787878787878787, 3, 2),
   (1324363145678767654565656567, 1, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1041 : span 240 250 :=
  batch (L := path1041) (by decide +kernel) (by rfl)

private def path1051 : List (ℕ × ℕ × ℕ) :=
  [(3564363521010121012343456767, 3, 2),
   (7564363521210123434345656567, 7, 3),
   (3102363589876765678987876767, 3, 2),
   (5764525301212123434545456567, 5, 2),
   (3564303523456765654543456767, 3, 2),
   (9768963523234323432343456567, 9, 2),
   (5320141365678987654567876767, 5, 2),
   (5764525743454565432345676567, 5, 2),
   (7546741365654321234345456787, 7, 3),
   (5342369743454545454345676767, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1051 : span 250 260 :=
  batch (L := path1051) (by decide +kernel) (by rfl)

private def path1061 : List (ℕ × ℕ × ℕ) :=
  [(1346747965654545656545676767, 1, 3),
   (7986585365654345456789878987, 7, 2),
   (3546741367878787678987876767, 3, 7),
   (9786741367656565454345434567, 9, 2),
   (3542303523234567878767676767, 3, 2),
   (7564363521234343232343456567, 7, 2),
   (9768963143454323234565656787, 9, 3),
   (3124303523432323456767678987, 3, 2),
   (5342363145456567656545656767, 5, 2),
   (7542363145656545678789876767, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1061 : span 260 270 :=
  batch (L := path1061) (by decide +kernel) (by rfl)

private def path1071 : List (ℕ × ℕ × ℕ) :=
  [(7568963523210121012343454567, 7, 2),
   (3124363143212323234323454567, 3, 2),
   (5764363589876567876767878987, 5, 2),
   (9764363521232345656567898787, 9, 2),
   (1342147523234545676567656767, 1, 2),
   (1342141365654323234565676567, 1, 2),
   (7546585365434545676543456767, 7, 2),
   (7542141301012345456767676767, 7, 7),
   (7542303589898767676765656787, 7, 2),
   (7986525301012345456545456567, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1071 : span 270 280 :=
  batch (L := path1071) (by decide +kernel) (by rfl)

private def path1081 : List (ℕ × ℕ × ℕ) :=
  [(3102363143456567876789876767, 3, 2),
   (5324525743434323456543456567, 5, 2),
   (9786525365676767676767678787, 9, 2),
   (5342147523456545676545676767, 5, 3),
   (3568741365454545676567878787, 3, 2),
   (5342147523212345434567898767, 5, 2),
   (3546747967876567656787878787, 3, 2),
   (5342369743232345676567876767, 5, 2),
   (1342303587876787898767878787, 1, 2),
   (3102369743456765656567678987, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1081 : span 280 290 :=
  batch (L := path1081) (by decide +kernel) (by rfl)

private def path1091 : List (ℕ × ℕ × ℕ) :=
  [(7564525745654345656765656767, 7, 2),
   (7986525743232345454323456567, 7, 2),
   (5346585367898987676543456787, 5, 2),
   (7542303143454565656565456787, 7, 3),
   (5324585745456567876567878787, 5, 3),
   (7542147967678767898989878787, 7, 2),
   (7568969743432345456789878787, 7, 2),
   (9764585365676545656765678987, 9, 2),
   (7564585745654345456545676787, 7, 2),
   (3564525745656767678987898787, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1091 : span 290 300 :=
  batch (L := path1091) (by decide +kernel) (by rfl)

private def path1101 : List (ℕ × ℕ × ℕ) :=
  [(3124363587898767876567876567, 3, 2),
   (1342363523234543234323456787, 1, 2),
   (7564525365676567678989878767, 7, 2),
   (9786741365676565434323434567, 9, 2),
   (9768747587654545678787678787, 9, 2),
   (3102141365456545432345656567, 3, 2),
   (7564585745454543432345454567, 7, 2),
   (9764585743212123454567676767, 9, 2),
   (5786585743232101012123434567, 5, 2),
   (5768963143454567676787656567, 5, 7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1101 : span 300 310 :=
  batch (L := path1101) (by decide +kernel) (by rfl)

private def path1111 : List (ℕ × ℕ × ℕ) :=
  [(1324303523212343434345656767, 1, 2),
   (3564363523454343456765456787, 3, 2),
   (9768747521234567656545678787, 9, 3),
   (5786525745432123434345678767, 5, 3),
   (1324585301010123434567678767, 1, 2),
   (5320147521012101232323454567, 5, 2),
   (5342303145654345434545456787, 5, 2),
   (3542369743234323434565654567, 3, 2),
   (3546525745678787654345678767, 3, 2),
   (5346525365656565678989898987, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1111 : span 310 320 :=
  batch (L := path1111) (by decide +kernel) (by rfl)

private def path1121 : List (ℕ × ℕ × ℕ) :=
  [(3124525365656765656765434567, 3, 2),
   (7546747587876787654567876567, 7, 2),
   (5764525365434321234345654567, 5, 2),
   (7564363587656787876787878767, 7, 2),
   (5324525367676567898767678767, 5, 3),
   (7564585365656765676789898767, 7, 2),
   (3102363523210121234545456567, 3, 2),
   (5764303143454345456567898787, 5, 2),
   (7546747587676543212345676787, 7, 2),
   (3102363521012123432343454567, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1121 : span 320 330 :=
  batch (L := path1121) (by decide +kernel) (by rfl)

private def path1131 : List (ℕ × ℕ × ℕ) :=
  [(5768747965456565676767898987, 5, 2),
   (5786525743456765434565656767, 5, 2),
   (1342147587656567898987878767, 1, 2),
   (1346525743434343456767676767, 1, 2),
   (1324585301232121232321234567, 1, 3),
   (3546525365432323454567676567, 3, 3),
   (9786585743434543454345656567, 9, 2),
   (9768747523432123210123456567, 9, 3),
   (7542369745456567656565656787, 7, 2),
   (3124525365678767898787654567, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1131 : span 330 340 :=
  batch (L := path1131) (by decide +kernel) (by rfl)

private def path1141 : List (ℕ × ℕ × ℕ) :=
  [(3564525301234567656567898767, 3, 2),
   (7568741367876765678765434567, 7, 2),
   (7568969743454565456765454567, 7, 2),
   (1346525367676543212343454567, 1, 2),
   (3568963523454343432345676767, 3, 2),
   (7546585743456543212343456787, 7, 2),
   (3568747521212323232345456767, 3, 2),
   (1346747965654567678989878767, 1, 2),
   (5324585745676545454323454567, 5, 2),
   (5786747587876787678987898787, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1141 : span 340 350 :=
  batch (L := path1141) (by decide +kernel) (by rfl)

private def path1151 : List (ℕ × ℕ × ℕ) :=
  [(5786741301012321234345678767, 5, 2),
   (3564525743456765454345456787, 3, 2),
   (5346585745654323234345676567, 5, 7),
   (5768963143432345676765654567, 5, 2),
   (9768747967676543232323434567, 9, 2),
   (5324303143434545434545456767, 5, 2),
   (3542363143232345654565656767, 3, 3),
   (3568747967678787654565656787, 3, 2),
   (9764303587676787878787676767, 9, 2),
   (3542141367656567678987898787, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1151 : span 350 360 :=
  batch (L := path1151) (by decide +kernel) (by rfl)

private def path1161 : List (ℕ × ℕ × ℕ) :=
  [(5346585365456765676567676567, 5, 3),
   (3564303143234323434545656567, 3, 2),
   (1342303145656787654545656767, 1, 2),
   (1324303521210123456567898767, 1, 2),
   (3124525365434323456545656767, 3, 7),
   (3546585743454565434545454567, 3, 2),
   (3124303145676545454567876567, 3, 2),
   (1342303523212345656765456767, 1, 2),
   (1324363143432123434543434567, 1, 3),
   (9764525365456567878987654567, 9, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1161 : span 360 370 :=
  batch (L := path1161) (by decide +kernel) (by rfl)

private def path1171 : List (ℕ × ℕ × ℕ) :=
  [(9768741365656787678765454567, 9, 3),
   (3546747965432101212123454567, 3, 2),
   (5786585745434565656767656787, 5, 2),
   (1324303587878767656565456787, 1, 2),
   (5342363143432345676565676787, 5, 7),
   (9764369743210123454323456767, 9, 2),
   (5768747965656787898787878767, 5, 2),
   (9786747965678987878787898987, 9, 2),
   (7986525745434323456565456787, 7, 3),
   (1324303145432123456565656787, 1, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1171 : span 370 380 :=
  batch (L := path1171) (by decide +kernel) (by rfl)

private def path1181 : List (ℕ × ℕ × ℕ) :=
  [(3124363587878767654567876567, 3, 3),
   (1346525367676787876765678787, 1, 3),
   (9764525743210101212123456787, 9, 2),
   (1324585365656789898767656567, 1, 3),
   (3102303587898987678765654567, 3, 2),
   (3102147589876567656787678987, 3, 3),
   (9786585745456545654567656787, 9, 2),
   (9786525745434343432123234567, 9, 2),
   (7986747521212345454543234567, 7, 2),
   (9764363143210121232343456567, 9, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1181 : span 380 390 :=
  batch (L := path1181) (by decide +kernel) (by rfl)

private def path1191 : List (ℕ × ℕ × ℕ) :=
  [(3546585743456787898767654567, 3, 2),
   (3542147589878789876565654567, 3, 2),
   (5764585367676767878987878767, 5, 2),
   (3568747589878989878789876787, 3, 2),
   (3124363587878787876787656787, 3, 3),
   (5320147967656565656765676567, 5, 3),
   (3568969743434323434543456567, 3, 3),
   (7542303587898767678767878767, 7, 2),
   (1324585367678767676545654567, 1, 2),
   (3102363587876565434567878767, 3, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1191 : span 390 400 :=
  batch (L := path1191) (by decide +kernel) (by rfl)

private def path1201 : List (ℕ × ℕ × ℕ) :=
  [(9764525365432321234565454567, 9, 3),
   (5324585745454345454345454567, 5, 2),
   (3124303145678789878987878987, 3, 2),
   (1346585745676543454345656787, 1, 2),
   (1324369743232345454567676767, 1, 2),
   (5342369745454567676789876767, 5, 2),
   (3564363587898989876767898767, 3, 2),
   (3124369743454323234567878787, 3, 2),
   (9768969745454345656787678767, 9, 2),
   (7568963523434567676787876787, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1201 : span 400 410 :=
  batch (L := path1201) (by decide +kernel) (by rfl)

private def path1211 : List (ℕ × ℕ × ℕ) :=
  [(3124525365434321012343234567, 3, 2),
   (1342147523454321212123454567, 1, 2),
   (7542363145456787878765456767, 7, 3),
   (7564369743434565656767876567, 7, 2),
   (9764363523434345656787876787, 9, 2),
   (1346525745656545656543234567, 1, 2),
   (3542303145656765656567898787, 3, 2),
   (9768741367678787678767654567, 9, 2),
   (7986585743234345654545454567, 7, 2),
   (5768963521234545434567876787, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1211 : span 410 420 :=
  batch (L := path1211) (by decide +kernel) (by rfl)

private def path1221 : List (ℕ × ℕ × ℕ) :=
  [(1324369745432345654345676567, 1, 3),
   (3564525745434567654343456567, 3, 2),
   (9764363143454343454543456567, 9, 2),
   (3546585365456545434345676567, 3, 2),
   (9786585301234543434345456567, 9, 2),
   (3124585365678987876787656787, 3, 2),
   (1324303587676565678767678767, 1, 2),
   (7542147967656765434345654567, 7, 2),
   (9786525365676765456765456567, 9, 2),
   (5324585745454567678989878767, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1221 : span 420 430 :=
  batch (L := path1221) (by decide +kernel) (by rfl)

private def path1231 : List (ℕ × ℕ × ℕ) :=
  [(3568747523234543432323456767, 3, 2),
   (5342141301212323454343434567, 5, 2),
   (5346585367676545678787898987, 5, 2),
   (3542303587654545454543456567, 3, 2),
   (3564303587898767878765656567, 3, 2),
   (3102147965456787656765434567, 3, 2),
   (3542141365456765454565656767, 3, 2),
   (5764303521012121234345656567, 5, 3),
   (5342141301012123434323456567, 5, 2),
   (1320147587654545678989878987, 1, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1231 : span 430 440 :=
  batch (L := path1231) (by decide +kernel) (by rfl)

private def path1241 : List (ℕ × ℕ × ℕ) :=
  [(9768741365434343454345676767, 9, 3),
   (3102147587656545454343456787, 3, 7),
   (9768747521234323232345678787, 9, 2),
   (5786585367876765434321234567, 5, 2),
   (7568747521012101234545456787, 7, 2),
   (5786525745676765654565654567, 5, 2),
   (7546741301012123454545678767, 7, 3),
   (5324303523454565676765676767, 5, 3),
   (9764369743434323456565676767, 9, 2),
   (9786525365432343456565434567, 9, 7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1241 : span 440 450 :=
  batch (L := path1241) (by decide +kernel) (by rfl)

private def path1251 : List (ℕ × ℕ × ℕ) :=
  [(5764585365656545654567878987, 5, 2),
   (7542303145456767876565434567, 7, 2),
   (5786747523456767878765454567, 5, 2),
   (7568963521232123234565676767, 7, 2),
   (3564585367678787876565656787, 3, 3),
   (3546585743456545654545654567, 3, 2),
   (9786525365456545454567876787, 9, 2),
   (1346741301210123234567678987, 1, 2),
   (1342303145654567656567878787, 1, 2),
   (7546525743434565456567876787, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1251 : span 450 460 :=
  batch (L := path1251) (by decide +kernel) (by rfl)

private def path1261 : List (ℕ × ℕ × ℕ) :=
  [(1342363587656787678787676787, 1, 2),
   (7546747587654545676787898987, 7, 2),
   (5346747523454323456787878767, 5, 2),
   (5764525367876567676545434567, 5, 2),
   (1342369743234323454545456567, 1, 2),
   (3546747967898787654543456787, 3, 2),
   (3564585745676545432345434567, 3, 2),
   (5764369743454543232123454567, 5, 2),
   (7542369743234567878787676567, 7, 2),
   (5324585745656545676787878767, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1261 : span 460 470 :=
  batch (L := path1261) (by decide +kernel) (by rfl)

private def path1271 : List (ℕ × ℕ × ℕ) :=
  [(9786585745676789876789878767, 9, 2),
   (1324585743234567654565656787, 1, 2),
   (7564363521232123434545456567, 7, 2),
   (3564525743454545656767678987, 3, 2),
   (1324363521012343456565454567, 1, 2),
   (7986525367676787676767898787, 7, 2),
   (1324585367654543454565656787, 1, 2),
   (7564525745454345456765456787, 7, 3),
   (9764585743234545434545434567, 9, 2),
   (7564525743434545676545654567, 7, 7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1271 : span 470 480 :=
  batch (L := path1271) (by decide +kernel) (by rfl)

private def path1281 : List (ℕ × ℕ × ℕ) :=
  [(9786741367656565454343234567, 9, 2),
   (5786747521010123456567656787, 5, 2),
   (7542147965432343212123456567, 7, 11),
   (1324525301010121012345676767, 1, 2),
   (5786585301232121232345656567, 5, 2),
   (7568747587898989876567656787, 7, 7),
   (3564585745656787876765676767, 3, 2),
   (3564369745456787654343456567, 3, 2),
   (3568747521012323456765676567, 3, 2),
   (7568963145432121012345656567, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1281 : span 480 490 :=
  batch (L := path1281) (by decide +kernel) (by rfl)

private def path1291 : List (ℕ × ℕ × ℕ) :=
  [(3542147967678787656567656767, 3, 2),
   (1346747589876543456545456767, 1, 2),
   (3564363145456543232345454567, 3, 2),
   (1346747967876567876765434567, 1, 2),
   (3564363145676545654565456767, 3, 2),
   (5768741365456767876789876567, 5, 2),
   (3124363143456543454345676767, 3, 2),
   (5346741367876765434565456787, 5, 2),
   (3546525745432101232323234567, 3, 2),
   (5764525743432323234345676767, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1291 : span 490 500 :=
  batch (L := path1291) (by decide +kernel) (by rfl)

private def path1301 : List (ℕ × ℕ × ℕ) :=
  [(5786585743456789878767676567, 5, 3),
   (5346585301210121234567878987, 5, 11),
   (1342369745456545676767876787, 1, 2),
   (5786525745454345432345454567, 5, 2),
   (1342141301210121012345456787, 1, 2),
   (7564585745654567656767878987, 7, 3),
   (3568747965454543434567676567, 3, 3),
   (5786585365656565654567676767, 5, 2),
   (3564525745656787654565656567, 3, 2),
   (7564525745676765656545678787, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1301 : span 500 510 :=
  batch (L := path1301) (by decide +kernel) (by rfl)

private def path1311 : List (ℕ × ℕ × ℕ) :=
  [(5786747521012321232323434567, 5, 2),
   (7564525743454565656567656567, 7, 2),
   (7564303523434565456567678987, 7, 3),
   (3542303145676767878765656767, 3, 2),
   (5346747523232343434565678787, 5, 2),
   (5764363523212123232345656767, 5, 2),
   (1324585301234567898787898787, 1, 7),
   (1324363589876787898987878767, 1, 2),
   (3542363145454567876787898787, 3, 3),
   (5764363589876565654545456787, 5, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1311 : span 510 520 :=
  batch (L := path1311) (by decide +kernel) (by rfl)

private def path1321 : List (ℕ × ℕ × ℕ) :=
  [(9764303145656567678767678987, 9, 3),
   (7546747965654321212123456567, 7, 2),
   (3124363145654345678767654567, 3, 3),
   (1346741301234345456565676787, 1, 2),
   (3542363521210121212123456767, 3, 3),
   (9764525367878767676767876767, 9, 2),
   (3542363143454345676545434567, 3, 3),
   (9786525367654345656767678787, 9, 2),
   (5324303523234567876567878787, 5, 3),
   (9764369745678987878987678767, 9, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1321 : span 520 530 :=
  batch (L := path1321) (by decide +kernel) (by rfl)

private def path1331 : List (ℕ × ℕ × ℕ) :=
  [(3564303589876787876567676567, 3, 2),
   (1342363145456565654545678767, 1, 2),
   (5786525745456767878987678987, 5, 2),
   (5764525743434543454543456567, 5, 2),
   (5342303521012343454567878767, 5, 2),
   (3564525367876543434567676567, 3, 3),
   (7564585367678767876787656787, 7, 2),
   (3102141367654323432343456767, 3, 2),
   (7568741301234321212345454567, 7, 3),
   (3542141365654545434323456767, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1331 : span 530 540 :=
  batch (L := path1331) (by decide +kernel) (by rfl)

private def path1341 : List (ℕ × ℕ × ℕ) :=
  [(9786525365434545454565656567, 9, 3),
   (5346741301210121212343456767, 5, 2),
   (9764303587676565654567654567, 9, 2),
   (7542303145656767656765456767, 7, 2),
   (7986525743232345434567878787, 7, 2),
   (3102147523454567898987654567, 3, 2),
   (5324303587876765656787898767, 5, 2),
   (5346741365656543212123456787, 5, 2),
   (3564585301232343454565676787, 3, 2),
   (3564525365654345456787878767, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1341 : span 540 550 :=
  batch (L := path1341) (by decide +kernel) (by rfl)

private def path1351 : List (ℕ × ℕ × ℕ) :=
  [(3120141301212323454543234567, 3, 2),
   (7568963143234323456567876767, 7, 2),
   (7986585367876545656543434567, 7, 2),
   (1342147967878767656765656767, 1, 2),
   (9786585367876765676545678987, 9, 2),
   (7564525745454565656789898767, 7, 3),
   (7542363143454565454567878787, 7, 3),
   (5786525301234545454343434567, 5, 2),
   (7542147967878787876567876567, 7, 2),
   (1346747967654345678767678787, 1, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1351 : span 550 560 :=
  batch (L := path1351) (by decide +kernel) (by rfl)

private def path1361 : List (ℕ × ℕ × ℕ) :=
  [(3542303143454323234565678767, 3, 2),
   (5346741365432345656789878987, 5, 3),
   (5764525365676543232123434567, 5, 2),
   (5764303523234567656787678787, 5, 2),
   (9764303587654567676567656567, 9, 2),
   (5342363145454545456789876787, 5, 2),
   (7546747965454545656545454567, 7, 2),
   (5324525745454343432123434567, 5, 2),
   (7542303145434545676787878987, 7, 2),
   (7986747523432321012121234567, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1361 : span 560 570 :=
  batch (L := path1361) (by decide +kernel) (by rfl)

private def path1371 : List (ℕ × ℕ × ℕ) :=
  [(3568747967656765676543456767, 3, 2),
   (5764369743234567878765456567, 5, 2),
   (9764525745654565434343456567, 9, 2),
   (1342369743454565678765676787, 1, 2),
   (1342303523456543434345676567, 1, 2),
   (5346525365656565454567678767, 5, 2),
   (7542303587676767876787678987, 7, 2),
   (5324525365656789876567656767, 5, 2),
   (5324303145676787678789898987, 5, 2),
   (5786525743234567876767676567, 5, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1371 : span 570 580 :=
  batch (L := path1371) (by decide +kernel) (by rfl)

private def path1381 : List (ℕ × ℕ × ℕ) :=
  [(3542147965654567876543434567, 3, 2),
   (5764585365676545654345456567, 5, 2),
   (1324363145676565656765678787, 1, 2),
   (3124369745656787654343454567, 3, 2),
   (5764525745454545456787878987, 5, 2),
   (7542363145676545454543454567, 7, 11),
   (3124525365654567678767876767, 3, 2),
   (3124369745678767676787878787, 3, 2),
   (3124363145432345678787656767, 3, 2),
   (9786525745434345656765676567, 9, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1381 : span 580 590 :=
  batch (L := path1381) (by decide +kernel) (by rfl)

private def path1391 : List (ℕ × ℕ × ℕ) :=
  [(3546747967676543212123434567, 3, 2),
   (1320141367898765676787676787, 1, 2),
   (1324303523456565434565654567, 1, 2),
   (5768963587656765454567676567, 5, 2),
   (9764363145454345654345676787, 9, 2),
   (3568963143210123454545678987, 3, 2),
   (3124303587654545676567678787, 3, 2),
   (3124585367876543434321234567, 3, 2),
   (9764363143434565454345676787, 9, 2),
   (7546741365434565654545654567, 7, 7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1391 : span 590 600 :=
  batch (L := path1391) (by decide +kernel) (by rfl)

private def path1401 : List (ℕ × ℕ × ℕ) :=
  [(3546747521012343434345678787, 3, 2),
   (3102303523456787656565456767, 3, 2),
   (7542147523232345456567676787, 7, 2),
   (1324303589878787676787676787, 1, 2),
   (9764303589878789878767876787, 9, 2),
   (3542147587656765654565656787, 3, 2),
   (7568747587676767678765434567, 7, 2),
   (5324525367878767876787898787, 5, 3),
   (7568747587676545676765676767, 7, 2),
   (1324369743434323434543234567, 1, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1401 : span 600 610 :=
  batch (L := path1401) (by decide +kernel) (by rfl)

private def path1411 : List (ℕ × ℕ × ℕ) :=
  [(5346741365434567898787876787, 5, 2),
   (7986741301234345654343456567, 7, 2),
   (9786741301012343232123456567, 9, 3),
   (1342369745434565456789878767, 1, 2),
   (5764303587656565456787878987, 5, 2),
   (3564369745456545456765656787, 3, 2),
   (5324369745678765678989878987, 5, 2),
   (5342141367898989878787656567, 5, 2),
   (5324525365456565654565656767, 5, 3),
   (1324585301232343434545656767, 1, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1411 : span 610 620 :=
  batch (L := path1411) (by decide +kernel) (by rfl)

private def path1421 : List (ℕ × ℕ × ℕ) :=
  [(7564585301212323454545456787, 7, 2),
   (7546585367898987656787656767, 7, 2),
   (1342369745434567654567898787, 1, 2),
   (3564303521012345454545434567, 3, 7),
   (7986585745656789878767676767, 7, 2),
   (9764585743454567676767678767, 9, 2),
   (5324369745456765456787656767, 5, 2),
   (1324525745656543212123456787, 1, 2),
   (5342369743234543454345656567, 5, 2),
   (5324369745432345676567876767, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1421 : span 620 630 :=
  batch (L := path1421) (by decide +kernel) (by rfl)

private def path1431 : List (ℕ × ℕ × ℕ) :=
  [(7546741301210101234565456787, 7, 2),
   (5764303143232101010121234567, 5, 2),
   (5320141365456789878987898767, 5, 7),
   (1342147523432345434545656767, 1, 2),
   (5346747521010121232323456567, 5, 2),
   (9764585367878987678765454567, 9, 2),
   (9768747523432343234565454567, 9, 2),
   (5324585365654321232345656567, 5, 3),
   (1346585301010123434345656767, 1, 2),
   (3568747965676787676567654567, 3, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1431 : span 630 640 :=
  batch (L := path1431) (by decide +kernel) (by rfl)

private def path1441 : List (ℕ × ℕ × ℕ) :=
  [(9764363143454345656767898767, 9, 2),
   (7986747587678767676545656787, 7, 2),
   (7568747965454543212343456787, 7, 2),
   (5324525365676765654565454567, 5, 2),
   (7546585745454345676789898767, 7, 2),
   (5324585743454543434545676767, 5, 2),
   (5764369745456567876567678767, 5, 2),
   (1324363587676565432323456787, 1, 2),
   (5768741365432343456567678767, 5, 2),
   (5320147523234343234565678787, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1441 : span 640 650 :=
  batch (L := path1441) (by decide +kernel) (by rfl)

private def path1451 : List (ℕ × ℕ × ℕ) :=
  [(5786525367676765676545676567, 5, 2),
   (5768963145676567678767876567, 5, 3),
   (3568747965676787676789878787, 3, 2),
   (5320141365434567678765678987, 5, 2),
   (3564303587654567876567678787, 3, 2),
   (9764525743234567654567656787, 9, 2),
   (3546525301234321212345676767, 3, 2),
   (9768747587678789878765656567, 9, 3),
   (3542303143210121212321234567, 3, 2),
   (3542303143232343234567876787, 3, 13)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1451 : span 650 660 :=
  batch (L := path1451) (by decide +kernel) (by rfl)

private def path1461 : List (ℕ × ℕ × ℕ) :=
  [(7542363587876543434323456567, 7, 2),
   (7986585743234567898765456567, 7, 2),
   (3546585365456567878767676567, 3, 2),
   (9764363145678767654567878987, 9, 2),
   (3546585743454543434343456567, 3, 2),
   (5342303521232123456543456787, 5, 7),
   (7546747523434565676787676787, 7, 3),
   (1346747967676565676789898787, 1, 2),
   (1346585743234567654345656787, 1, 2),
   (9768969745678765656765454567, 9, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1461 : span 660 670 :=
  batch (L := path1461) (by decide +kernel) (by rfl)

private def path1471 : List (ℕ × ℕ × ℕ) :=
  [(5764525745654567876787878767, 5, 2),
   (9764303521234545656567656567, 9, 2),
   (1324525365434543454567656787, 1, 2),
   (7542147965434545454567878767, 7, 2),
   (1324363143432345454565456567, 1, 3),
   (1346525745434321234565676767, 1, 2),
   (5320147523434343232343454567, 5, 3),
   (5342141365676765656545434567, 5, 2),
   (5764525743232343434321234567, 5, 2),
   (5346525367654567876565654567, 5, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1471 : span 670 680 :=
  batch (L := path1471) (by decide +kernel) (by rfl)

private def path1481 : List (ℕ × ℕ × ℕ) :=
  [(3564525365432101234545676567, 3, 2),
   (5768747589876565434565456567, 5, 3),
   (3568963145434345456565656767, 3, 2),
   (1324525745676787878989876567, 1, 2),
   (3124303523212343434565456787, 3, 2),
   (7564303145654565454323234567, 7, 3),
   (5342141367898765654345656567, 5, 3),
   (9764585743434565434343456767, 9, 2),
   (5764363587656767676545678987, 5, 2),
   (1342147967654543432345676767, 1, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1481 : span 680 690 :=
  batch (L := path1481) (by decide +kernel) (by rfl)

private def path1491 : List (ℕ × ℕ × ℕ) :=
  [(5320147523434343454545456787, 5, 2),
   (9786741301212321232321234567, 9, 2),
   (9786747523232345654565456567, 9, 2),
   (3124525367876765456545676787, 3, 2),
   (1342303145434345432123456787, 1, 2),
   (5346747965676787678789898987, 5, 2),
   (3546747589898789876767878787, 3, 2),
   (7986747587656767656765678787, 7, 3),
   (3564303145654565654543456767, 3, 2),
   (5786585743434323454567656787, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1491 : span 690 700 :=
  batch (L := path1491) (by decide +kernel) (by rfl)

private def path1501 : List (ℕ × ℕ × ℕ) :=
  [(3102141365654565454545676767, 3, 2),
   (3564525301234565454343456767, 3, 2),
   (5768741367656543456767898787, 5, 2),
   (9786525367678765456787676787, 9, 3),
   (1324363587898765434545676767, 1, 2),
   (5346585365654343456767676787, 5, 2),
   (3542141365456787676545678787, 3, 2),
   (3564585745432121234343456787, 3, 2),
   (5764363587656545676567898787, 5, 2),
   (1320147965454567654343454567, 1, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1501 : span 700 710 :=
  batch (L := path1501) (by decide +kernel) (by rfl)

private def path1511 : List (ℕ × ℕ × ℕ) :=
  [(1342141301212123212345678767, 1, 2),
   (5768741367656543432345434567, 5, 2),
   (1342147967878789878767678787, 1, 2),
   (7564303143454345656545676767, 7, 2),
   (9768969743434567656789898987, 9, 2),
   (3542303521234343454323434567, 3, 2),
   (1324303145432123456565656767, 1, 2),
   (7564585365432345678787878787, 7, 3),
   (9786747587876545676545656567, 9, 2),
   (5786747523432345654545676567, 5, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1511 : span 710 720 :=
  batch (L := path1511) (by decide +kernel) (by rfl)

private def path1521 : List (ℕ × ℕ × ℕ) :=
  [(7564525365654565456767898987, 7, 2),
   (1324585301012345676767676767, 1, 2),
   (3124525365654565456765456767, 3, 2),
   (5768963521234343432345454567, 5, 2),
   (3542303587676565656789878987, 3, 2),
   (5764363523456765454545656787, 5, 2),
   (5320147965454543234545454567, 5, 3),
   (9786525367678765432321234567, 9, 2),
   (5764363145432323454567654567, 5, 2),
   (1342303521234545456789898987, 1, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1521 : span 720 730 :=
  batch (L := path1521) (by decide +kernel) (by rfl)

private def path1531 : List (ℕ × ℕ × ℕ) :=
  [(5342141365454545678765676567, 5, 2),
   (7546525745678767656565656787, 7, 2),
   (9786585745434343434323456787, 9, 2),
   (3102141365456565676545456787, 3, 2),
   (7986585365434343212323434567, 7, 11),
   (7568963523434567876789898787, 7, 2),
   (5786741365678765454343456767, 5, 3),
   (1320147523456767898767656567, 1, 2),
   (9786741365656543210101234567, 9, 2),
   (1342363143232101234567678767, 1, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1531 : span 730 740 :=
  batch (L := path1531) (by decide +kernel) (by rfl)

private def path1541 : List (ℕ × ℕ × ℕ) :=
  [(5786585745678787898767878987, 5, 2),
   (1342363143210123456789878787, 1, 2),
   (3568963145656789876543456567, 3, 2),
   (1342363587656543234345456767, 1, 7),
   (3124303587876787678765676787, 3, 7),
   (3124525367656789876787876787, 3, 2),
   (9786747967654565678767656567, 9, 2),
   (3124363587876565456765676787, 3, 2),
   (5764363587898987876787676767, 5, 2),
   (9768741365676787678767878767, 9, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1541 : span 740 750 :=
  batch (L := path1541) (by decide +kernel) (by rfl)

private def path1551 : List (ℕ × ℕ × ℕ) :=
  [(5346585367656545434565678787, 5, 2),
   (5346747587876767676567656787, 5, 2),
   (9764525743456765454345678767, 9, 2),
   (3546741301232343454323456567, 3, 2),
   (5346741365434565656767656767, 5, 2),
   (5320147967898767876565678767, 5, 2),
   (1346585301012345654567676767, 1, 2),
   (1324525365456787676567878767, 1, 2),
   (3124525367656565676787676787, 3, 2),
   (3546525301232121210121234567, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1551 : span 750 760 :=
  batch (L := path1551) (by decide +kernel) (by rfl)

private def path1561 : List (ℕ × ℕ × ℕ) :=
  [(3124585743234321232123456567, 3, 2),
   (3542147523454565654345656567, 3, 2),
   (5342369745656543434345434567, 5, 2),
   (1346741301012343456789876787, 1, 2),
   (9764363143232123456787898987, 9, 3),
   (3568969743456787878767876787, 3, 7),
   (1320147967654545454323456767, 1, 2),
   (1342303587898987876789876787, 1, 7),
   (5768747523232345454545676767, 5, 3),
   (7546747521212343434345676767, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1561 : span 760 770 :=
  batch (L := path1561) (by decide +kernel) (by rfl)

private def path1571 : List (ℕ × ℕ × ℕ) :=
  [(5342147587878787898767878767, 5, 2),
   (3102147965678765654567876767, 3, 2),
   (7564525367656565456565654567, 7, 2),
   (7986525743212345454345676787, 7, 2),
   (1342303523212343434543456567, 1, 3),
   (7542141365432323434345678767, 7, 3),
   (7986741367878787676567678987, 7, 3),
   (3102147965432343434323456767, 3, 2),
   (1346525301232323234567876767, 1, 2),
   (3568741301232343212345656767, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1571 : span 770 780 :=
  batch (L := path1571) (by decide +kernel) (by rfl)

private def path1581 : List (ℕ × ℕ × ℕ) :=
  [(1342147587654343454323456567, 1, 2),
   (7564369743232323234567876567, 7, 2),
   (7564363523232321232123456787, 7, 2),
   (5764363521212345676565678987, 5, 2),
   (1324525301212345654345456767, 1, 2),
   (3564525365432323454345656767, 3, 2),
   (5786747967678765432345454567, 5, 2),
   (3124585365456787878789876787, 3, 2),
   (1346525365434343456545678787, 1, 3),
   (9764303143432345678767876787, 9, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1581 : span 780 790 :=
  batch (L := path1581) (by decide +kernel) (by rfl)

private def path1591 : List (ℕ × ℕ × ℕ) :=
  [(5342303587678987898787676787, 5, 3),
   (3124303143454323456787656787, 3, 2),
   (9786741365654343232343434567, 9, 2),
   (5324363143432345434567898987, 5, 2),
   (7986585743234565656545678787, 7, 2),
   (1324303587676767656765456767, 1, 2),
   (1346525365454345676567676767, 1, 3),
   (3568741301234345656565454567, 3, 3),
   (5324585743212345656565456787, 5, 2),
   (7986741365432123454343434567, 7, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1591 : span 790 800 :=
  batch (L := path1591) (by decide +kernel) (by rfl)

private def path1601 : List (ℕ × ℕ × ℕ) :=
  [(1324525745456545678767678767, 1, 7),
   (9786585301234565454565456567, 9, 2),
   (7568747965676545656765678987, 7, 2),
   (3564369743434565434567676767, 3, 2),
   (7542303143456765454565678767, 7, 2),
   (5768741367654345656567656787, 5, 2),
   (3120147967878787678789876567, 3, 2),
   (5764585367678767878789876567, 5, 2),
   (3124585367878987654343434567, 3, 3),
   (3102303145434343456567876767, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1601 : span 800 810 :=
  batch (L := path1601) (by decide +kernel) (by rfl)

private def path1611 : List (ℕ × ℕ × ℕ) :=
  [(3124303143234545456567878987, 3, 3),
   (9768969745678765656767878987, 9, 2),
   (9764525365434543454543456567, 9, 2),
   (7564585301012343434567676567, 7, 2),
   (5786585301232321234567656787, 5, 2),
   (9786525301012123234567676767, 9, 2),
   (3546525745678767878767878987, 3, 2),
   (5346525365676545456767678787, 5, 3),
   (1324303587654545676567878987, 1, 2),
   (3124303143456767876787898987, 3, 2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1611 : span 810 820 :=
  batch (L := path1611) (by decide +kernel) (by rfl)

private theorem full : span 0 820 :=
  (chain (chain (chain (chain (chain (chain from801 from811) (chain from821 (chain from831 from841))) (chain (chain from851 from861) (chain from871 (chain from881 from891)))) (chain (chain (chain from901 from911) (chain from921 (chain from931 from941))) (chain (chain from951 from961) (chain from971 (chain from981 from991))))) (chain (chain (chain (chain from1001 from1011) (chain from1021 (chain from1031 from1041))) (chain (chain from1051 from1061) (chain from1071 (chain from1081 from1091)))) (chain (chain (chain from1101 from1111) (chain from1121 (chain from1131 from1141))) (chain (chain from1151 (chain from1161 from1171)) (chain from1181 (chain from1191 from1201)))))) (chain (chain (chain (chain (chain from1211 from1221) (chain from1231 (chain from1241 from1251))) (chain (chain from1261 from1271) (chain from1281 (chain from1291 from1301)))) (chain (chain (chain from1311 from1321) (chain from1331 (chain from1341 from1351))) (chain (chain from1361 from1371) (chain from1381 (chain from1391 from1401))))) (chain (chain (chain (chain from1411 from1421) (chain from1431 (chain from1441 from1451))) (chain (chain from1461 from1471) (chain from1481 (chain from1491 from1501)))) (chain (chain (chain from1511 from1521) (chain from1531 (chain from1541 from1551))) (chain (chain from1561 (chain from1571 from1581)) (chain from1591 (chain from1601 from1611)))))))

/-- A single prime works as the digit-difference value at every length. -/
theorem shared (n : ℕ) (lo : 801 ≤ n) (hi : n ≤ 1620) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ dd p = Q := by
  obtain ⟨p,hp,hl,hq⟩ := full (n-801) (by omega) (by omega)
  exact ⟨p,hp,hl.trans (by omega),hq⟩

theorem uniform :
    ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).length = 800 ∧
      ∀ n : ℕ, 801 ≤ n → n ≤ 1620 →
        ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ dd p = q := by
  have len := (shape B 770 (by decide)).1
  rw [show 770+2=772 by decide, show (Nat.digits 10 B).length = 28 by decide +kernel] at len
  exact ⟨Q, commonPrime, len, shared⟩

end SharedDifference

theorem OMA.solution : OMA.R_oeis_a087595_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨q,hq,_,all⟩ := SharedDifference.uniform
  obtain ⟨p,hp,hl,e⟩ := all n (by omega) (by omega)
  exact ⟨p,hp,hl,e.symm ▸ hq⟩
