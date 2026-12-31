import OMAReductions.R_mo_412623_R2
import Mathlib

/-!
For the decimal digit recurrence, a band is an interval restricted to multiples
of one integer. The union below contains every seed with at most six digits.
On each digit slice, division preserves a multiple of lcm(factor,d)/d, and
multiplication yields a multiple of factor*d. The checker certifies that each
possible image lies inside a single band of the same union.

Outside this invariant set, a least seed with an unbounded orbit would never
enter the set or return to a value at most the seed.
-/

namespace OMA.R_mo_412623_R2_H1_R1
open OMA.S_mo_412623

private structure Band where
  lo : ℕ
  hi : ℕ
  factor : ℕ

private def Band.has (b : Band) (n : ℕ) : Prop := b.lo ≤ n ∧ n ≤ b.hi ∧ b.factor ∣ n

private def checkDigit (S : List Band) (r : Band) (i : ℕ) : Bool :=
  let d := i + 1
  let a := max r.lo (10 ^ i)
  let b := min r.hi (10 ^ d - 1)
  decide (b < a) ||
    (S.any (fun t => decide
      (t.lo * d < a + d ∧ b < (t.hi + 1) * d ∧ t.factor * d ∣ Nat.lcm r.factor d)) &&
     (decide (d ∣ r.factor) || S.any (fun t => decide
      (t.lo ≤ a * d ∧ b * d ≤ t.hi ∧ t.factor ∣ r.factor * d))))

private def valid (S : List Band) : Bool :=
  S.all fun r => decide (0 < r.lo ∧ r.hi < 10 ^ 12) &&
    (List.range 12).all (checkDigit S r)

private def Covered (S : List Band) (n : ℕ) : Prop := ∃ r ∈ S, r.has n

private theorem bounds {S : List Band} (hs : valid S = true)
    {r : Band} (hr : r ∈ S) :
    (0 < r.lo ∧ r.hi < 10 ^ 12) ∧ (List.range 12).all (checkDigit S r) = true := by
  unfold valid at hs
  have h := List.all_eq_true.mp hs r hr
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

private theorem move {S : List Band} {r : Band} {i n : ℕ}
    (hr : r.has n) (he : (Nat.digits 10 n).length = i + 1)
    (hc : checkDigit S r i = true) : Covered S (step n) := by
  let d := i + 1
  let a := max r.lo (10 ^ i)
  let b := min r.hi (10 ^ d - 1)
  have hpow (k : ℕ) : k < (Nat.digits 10 n).length ↔ 10 ^ k ≤ n :=
    Nat.lt_digits_length_iff (by decide : 1 < 10) _
  have hl : a ≤ n := max_le hr.1 ((hpow i).mp (by omega))
  have hu : n ≤ b := by
    apply le_min hr.2.1
    have h : ¬ 10 ^ d ≤ n := by
      intro e
      have hlen := (hpow d).mpr e
      omega
    omega
  dsimp only [checkDigit] at hc
  rcases Bool.or_eq_true_iff.mp hc with bad | good
  · exact (Nat.not_lt.mpr (hl.trans hu) (of_decide_eq_true bad)).elim
  obtain ⟨hd, hm⟩ := Bool.and_eq_true_iff.mp good
  unfold step
  rw [he]
  change Covered S (if d ∣ n then n / d else n * d)
  split_ifs with hn
  · obtain ⟨t, ht, ok⟩ := List.any_eq_true.mp hd
    have ht' : t.lo * d < a + d ∧ b < (t.hi + 1) * d ∧ t.factor * d ∣ Nat.lcm r.factor d :=
      of_decide_eq_true ok
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · have hlt : t.lo * d < (n / d + 1) * d := by
        rw [Nat.add_mul, one_mul, Nat.div_mul_cancel hn]
        exact ht'.1.trans_le (Nat.add_le_add_right hl d)
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
    · have hlt : n / d * d < (t.hi + 1) * d := by
        rw [Nat.div_mul_cancel hn]
        exact hu.trans_lt ht'.2.1
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
    · apply Nat.dvd_of_mul_dvd_mul_right (show 0 < d by omega)
      rw [Nat.div_mul_cancel hn]
      exact ht'.2.2.trans (Nat.lcm_dvd hr.2.2 hn)
  · rcases Bool.or_eq_true_iff.mp hm with h | h
    · exact (hn ((of_decide_eq_true h : d ∣ r.factor).trans hr.2.2)).elim
    obtain ⟨t, ht, ok⟩ := List.any_eq_true.mp h
    have ht' : t.lo ≤ a * d ∧ b * d ≤ t.hi ∧ t.factor ∣ r.factor * d := of_decide_eq_true ok
    exact ⟨t, ht, ht'.1.trans (Nat.mul_le_mul_right d hl),
      (Nat.mul_le_mul_right d hu).trans ht'.2.1, ht'.2.2.trans (Nat.mul_dvd_mul_right hr.2.2 d)⟩

private theorem closed {S : List Band} (hs : valid S = true)
    {n : ℕ} (hn : Covered S n) : Covered S (step n) := by
  obtain ⟨r,hr,hn⟩ := hn
  obtain ⟨⟨hl,hu⟩,hc⟩ := bounds hs hr
  have hpos : 0 < (Nat.digits 10 n).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact hl.trans_le hn.1
  have hhi : ¬ 12 < (Nat.digits 10 n).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact Nat.not_le.mpr (hn.2.1.trans_lt hu)
  cases he : (Nat.digits 10 n).length with
  | zero => omega
  | succ i => exact move hn he (List.all_eq_true.mp hc i (List.mem_range.mpr (by omega)))

private def bands : List Band :=
  [⟨1, 999999, 1⟩,
   ⟨1322752, 1333332, 4⟩,
   ⟨600000, 5999994, 6⟩,
   ⟨6944445, 6999993, 7⟩,
   ⟨1388889, 3499996, 7⟩,
   ⟨11111112, 13999986, 14⟩,
   ⟨1388889, 4666662, 14⟩,
   ⟨11363637, 12499999, 21⟩,
   ⟨10416667, 11363636, 21⟩,
   ⟨1250000, 5249994, 21⟩,
   ⟨11111112, 27999972, 28⟩,
   ⟨9259260, 9333324, 28⟩,
   ⟨1309524, 1319998, 33⟩,
   ⟨7000000, 41999958, 42⟩,
   ⟨55555556, 55999944, 56⟩,
   ⟨1273149, 1388888, 77⟩,
   ⟨83333334, 83999916, 84⟩,
   ⟨88888896, 111999888, 112⟩,
   ⟨11111112, 37333296, 112⟩,
   ⟨100000000, 125999874, 126⟩,
   ⟨101010102, 111111111, 140⟩,
   ⟨10185186, 10266656, 154⟩,
   ⟨101851852, 111111111, 154⟩,
   ⟨100000000, 167999832, 168⟩,
   ⟨90909091, 99999999, 168⟩,
   ⟨83333334, 90909090, 168⟩,
   ⟨88888896, 223999776, 224⟩,
   ⟨74074075, 74666592, 224⟩,
   ⟨9166667, 9239990, 231⟩,
   ⟨100000000, 251999748, 252⟩,
   ⟨10185186, 11111111, 308⟩,
   ⟨80000000, 335999664, 336⟩,
   ⟨66666667, 67199932, 336⟩,
   ⟨91666667, 92399907, 462⟩,
   ⟨500000004, 503999496, 504⟩,
   ⟨666666672, 671999328, 672⟩,
   ⟨60606062, 61090848, 672⟩,
   ⟨66666667, 72727272, 672⟩,
   ⟨750000001, 755999244, 756⟩,
   ⟨916666667, 923999076, 924⟩,
   ⟨91666667, 99999999, 924⟩,
   ⟨900000000, 1007998992, 1008⟩,
   ⟨81481482, 82133250, 1232⟩,
   ⟨909090910, 1259998740, 1260⟩,
   ⟨916666667, 999999999, 1386⟩,
   ⟨900000000, 1511998488, 1512⟩,
   ⟨818181819, 899999999, 1512⟩,
   ⟨750000001, 818181817, 1512⟩,
   ⟨100000000, 302399697, 1512⟩,
   ⟨909090910, 1679998320, 1680⟩,
   ⟨73333334, 73919925, 1848⟩,
   ⟨916666667, 999999999, 1848⟩,
   ⟨900000000, 2015997984, 2016⟩,
   ⟨81481482, 88888888, 2464⟩,
   ⟨909090910, 2519997480, 2520⟩,
   ⟨900000000, 3023996976, 3024⟩,
   ⟨600000005, 604799395, 3024⟩,
   ⟨600000003, 604799391, 3024⟩,
   ⟨733333336, 739199256, 3696⟩,
   ⟨73333334, 79999999, 3696⟩,
   ⟨825000001, 831599168, 4158⟩,
   ⟨5000000040, 5039994960, 5040⟩,
   ⟨6000000048, 6047993952, 6048⟩,
   ⟨545454550, 549817632, 6048⟩,
   ⟨600000003, 654545448, 6048⟩,
   ⟨733333336, 799999992, 7392⟩,
   ⟨7500000003, 7559992440, 7560⟩,
   ⟨8250000003, 8315991684, 8316⟩,
   ⟨825000001, 899999999, 8316⟩,
   ⟨9166666667, 9239990760, 9240⟩,
   ⟨10000000000, 10079989920, 10080⟩,
   ⟨9166666667, 13859986140, 13860⟩,
   ⟨10000000000, 15119984880, 15120⟩,
   ⟨8181818190, 8999999991, 15120⟩,
   ⟨7500000003, 8181818173, 15120⟩,
   ⟨660000003, 665279330, 16632⟩,
   ⟨8250000003, 8999999991, 16632⟩,
   ⟨9166666667, 18479981520, 18480⟩,
   ⟨10000000000, 20159979840, 20160⟩,
   ⟨9166666667, 27719972280, 27720⟩,
   ⟨10000000000, 30239969760, 30240⟩,
   ⟨6000000022, 6047993912, 30240⟩,
   ⟨6600000024, 6652793304, 33264⟩,
   ⟨660000003, 719999992, 33264⟩,
   ⟨55000000440, 55439944560, 55440⟩,
   ⟨60000000480, 60479939520, 60480⟩,
   ⟨5454545499, 5498176320, 60480⟩,
   ⟨6000000022, 6545454480, 60480⟩,
   ⟨6600000024, 7199999928, 66528⟩,
   ⟨82500000030, 83159916840, 83160⟩,
   ⟨110000000000, 110879889120, 110880⟩,
   ⟨110000000000, 166319833680, 166320⟩,
   ⟨82500000030, 89999999910, 166320⟩,
   ⟨110000000000, 221759778240, 221760⟩,
   ⟨110000000000, 332639667360, 332640⟩,
   ⟨66000000240, 66527933040, 332640⟩,
   ⟨660000005280, 665279334720, 665280⟩,
   ⟨66000000240, 71999999280, 665280⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certificate : valid bands = true := by decide +kernel

/-- Every positive seed of up to six digits stays below a trillion. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n < 1000000 → ∀ t : ℕ, step^[t] n < 10 ^ 12

/-- Only strict orbit minima of at least seven digits remain to be considered. -/
def H2 : Prop := ∀ n : ℕ, 1000000 ≤ n →
    (∀ t : ℕ, n < step^[t+1] n) →
    ∃ B : ℕ, ∀ t : ℕ, step^[t] n ≤ B

theorem H1_holds : H1 := by
  intro n hp hu t
  have hn : Covered bands n :=
    ⟨⟨1,999999,1⟩, List.mem_cons_self, hp, Nat.le_of_lt_succ hu, one_dvd n⟩
  have h : Covered bands (step^[t] n) := by
    induction t with
    | zero => exact hn
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact closed certificate ih
  obtain ⟨r,hr,h⟩ := h
  exact h.2.1.trans_lt (bounds certificate hr).1.2

private def bounded (n : ℕ) : Prop := ∃ B : ℕ, ∀ t : ℕ, step^[t] n ≤ B

private theorem rewind (n t : ℕ) (h : bounded (step^[t] n)) : bounded n := by
  induction t generalizing n with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨b,hb⟩ := ih (step n) h
    refine ⟨max n b, ?_⟩
    rintro (_ | t)
    · exact le_max_left _ _
    · rw [Function.iterate_succ_apply]
      exact (hb t).trans (le_max_right _ _)

private theorem returns {n p : ℕ} (hp : 0 < p) (he : step^[p] n = n) : bounded n := by
  refine ⟨(Finset.range p).sup (fun t => step^[t] n), ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t < p
    · exact Finset.le_sup (f := fun i => step^[i] n) (Finset.mem_range.mpr h)
    · have hr : step^[t] n = step^[t - p] n := by
        calc
          step^[t] n = step^[t - p + p] n := by rw [Nat.sub_add_cancel (by omega : p ≤ t)]
          _ = step^[t - p] n := by rw [Function.iterate_add_apply, he]
      rw [hr]
      exact ih _ (by omega)

theorem main : H1 → H2 → OMA.R_mo_412623_R2.H1 := by
  intro hc hr n hn
  clear hn
  change bounded n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hzero : n = 0
    · subst n
      exact returns (p := 1) (by decide) (by simp [step])
    have hn := Nat.pos_of_ne_zero hzero
    by_contra h
    have big : 1000000 ≤ n := by
      by_contra! small
      exact h ⟨10 ^ 12, fun t => (hc n hn small t).le⟩
    apply h
    apply hr n big
    intro t
    rcases lt_trichotomy n (step^[t+1] n) with lt | eq | gt
    · exact lt
    · exact (h (returns (Nat.succ_pos t) eq.symm)).elim
    · exact (h (rewind n (t+1) (ih _ gt))).elim

end OMA.R_mo_412623_R2_H1_R1
