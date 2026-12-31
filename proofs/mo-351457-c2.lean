import OMAStatements.S_mo_351457_c2
open Finset Filter MeasureTheory ProbabilityTheory OMA.S_mo_351457_c2

namespace RemainderCount

private def D (n : ℕ) := ∑ k ∈ Icc 1 n, n / k

-- Lattice points under the hyperbola pair off across the diagonal.
private lemma diagonal (n : ℕ) : D n % 2 = n.sqrt % 2 := by
  let T := Icc 1 n
  let f := fun i j : ℕ => if i * j ≤ n ∧ i < j then 1 else 0
  have row (i : ℕ) (hi : i ∈ T) :
      n / i = ∑ j ∈ T, if i * j ≤ n then 1 else 0 := by
    have e : T.filter (fun j => i * j ≤ n) = Icc 1 (n / i) := by
      ext j
      have ip : 0 < i := (mem_Icc.mp hi).1
      simp only [T, mem_filter, mem_Icc, Nat.le_div_iff_mul_le ip, mul_comm j i]
      have h := Nat.div_le_self n i
      have h' := Nat.le_div_iff_mul_le ip (x := j) (y := n)
      rw [mul_comm j i] at h'
      omega
    rw [← sum_filter, e]
    simp [Nat.card_Icc]
  have diag : T.filter (fun i => i * i ≤ n) = Icc 1 n.sqrt := by
    ext i
    simp only [T, mem_filter, mem_Icc, ← Nat.le_sqrt]
    have := Nat.sqrt_le_self n
    omega
  have split (i j : ℕ) :
      (if i * j ≤ n then 1 else 0) =
        f i j + f j i + (if i = j then (if i * i ≤ n then 1 else 0) else 0) := by
    unfold f
    rw [mul_comm j i]
    rcases lt_trichotomy i j with h|h|h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · subst j; simp
    · simp [h, h.ne', not_lt_of_ge h.le]
  have hd : D n = (∑ i ∈ T, ∑ j ∈ T, f i j) + (∑ i ∈ T, ∑ j ∈ T, f i j) + n.sqrt := by
    unfold D
    rw [sum_congr (show Icc 1 n = T from rfl) row]
    have hs (i : ℕ) := sum_congr (show T = T from rfl) (fun j _ => split i j)
    rw [sum_congr (show T = T from rfl) (fun i _ => hs i)]
    simp_rw [sum_add_distrib]
    rw [sum_comm (s := T) (t := T) (f := fun i j => f j i)]
    have he : (∑ i ∈ T, ∑ j ∈ T, if i = j then (if i * i ≤ n then 1 else 0) else 0) =
        ∑ i ∈ T, if i * i ≤ n then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      simp [hi]
    rw [he, ← sum_filter, diag]
    simp [Nat.card_Icc]
  omega

private lemma evenPart (n : ℕ) :
    (∑ k ∈ Icc 1 n, if k % 2 = 0 then n / k else 0) = D (n / 2) := by
  rw [← sum_filter, eq_comm]
  unfold D
  refine sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · simp only [mem_filter, mem_Icc]; intros; omega
  · intros; omega
  · simp only [mem_filter, mem_Icc]
    intro k hk
    exact ⟨k / 2, by omega, by omega⟩
  · intros; exact Nat.div_div_eq_div_mul _ _ _

private lemma parity (n : ℕ) (hn : n % 2 = 0) (hg : Nat.gcd n (S n) = 1) :
    n.sqrt % 2 ≠ (n / 2).sqrt % 2 := by
  have odd := Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left (Nat.dvd_of_mod_eq_zero hn)
    (show n.Coprime (S n) from hg))
  obtain ⟨a, ha⟩ := odd
  have aux (T : Finset ℕ) :
      ((∑ k ∈ T, n % k) + (∑ k ∈ T, if k % 2 = 0 then n / k else 0)) % 2 =
        (∑ k ∈ T, n / k) % 2 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert k T hk ih =>
      simp only [sum_insert hk]
      have h := Nat.mod_add_div n k
      have hm := Nat.mul_mod k (n / k) 2
      split_ifs <;> rename_i he
      · rw [he] at hm; simp at hm; omega
      · rw [show k % 2 = 1 by omega] at hm; simp at hm; omega
  have h := aux (Icc 1 n)
  rw [evenPart] at h
  change (S n + D (n / 2)) % 2 = D n % 2 at h
  rw [← diagonal, ← diagonal]
  omega

-- Take d even integers from each square interval with d ≤ m < 8d.
private def sample (z : ℕ × ℕ) := 2 * (z.1 ^ 2 / 2 + 1 + z.2)
private def box (d : ℕ) := Ico d (8*d) ×ˢ range d
private def good (n : ℕ) := Nat.gcd n (S n) = 1
private instance (n : ℕ) : Decidable (good n) := inferInstanceAs (Decidable (Nat.gcd n (S n) = 1))

private lemma sampleRoot {d : ℕ} {z : ℕ × ℕ} (hz : z ∈ box d) :
    (sample z).sqrt = z.1 := by
  simp only [box, mem_product, mem_Ico, mem_range] at hz
  symm
  apply Nat.eq_sqrt'.mpr
  unfold sample
  rw [show (z.1 + 1)^2 = z.1^2 + 2*z.1 + 1 by ring]
  omega

private lemma separated {d : ℕ} {z w : ℕ × ℕ} (hz : z ∈ box d) (_hw : w ∈ box d)
    (ht : z.2 = w.2) (hl : z.1 + 2 ≤ w.1) :
    (sample z / 2).sqrt < (sample w / 2).sqrt := by
  let u := (sample z / 2).sqrt
  have hu : u ≤ z.1 := (Nat.sqrt_le_sqrt (Nat.div_le_self _ 2)).trans_eq (sampleRoot hz)
  have hs : u^2 ≤ sample z / 2 := Nat.sqrt_le' _
  have he : z.1^2 + 4*z.1 + 4 ≤ w.1^2 := by
    convert Nat.pow_le_pow_left hl 2 using 1
    ring
  change u + 1 ≤ _
  apply Nat.le_sqrt'.mpr
  rw [show (u+1)^2 = u^2 + 2*u + 1 by ring]
  unfold sample at hs ⊢
  omega

-- At fixed offset, two good samples with the same smaller root have
-- first coordinates of the same parity, hence they coincide.
private lemma few (d : ℕ) :
    ((box d).filter fun z => good (sample z)).card ≤ 6*d*d := by
  let f := fun z : ℕ × ℕ => ((sample z / 2).sqrt, z.2)
  have h : ((box d).filter fun z => good (sample z)).card ≤
      (range (6*d) ×ˢ range d).card := by
    apply card_le_card_of_injOn f
    · intro z hz
      have hb := (mem_filter.mp hz).1
      have hr := sampleRoot hb
      simp only [box, mem_product, mem_Ico, mem_range] at hb
      have hl : sample z < (8*d)^2 := Nat.sqrt_lt'.mp (by omega)
      simp only [f, mem_coe, mem_product, mem_range]
      refine ⟨Nat.sqrt_lt'.mpr ?_, hb.2⟩
      have : (8*d)^2 ≤ 2*(6*d)^2 := by nlinarith
      omega
    · intro z hz w hw he
      obtain ⟨bz, gz⟩ := mem_filter.mp hz
      obtain ⟨bw, gw⟩ := mem_filter.mp hw
      have pz := parity (sample z) (by unfold sample; omega) gz
      have pw := parity (sample w) (by unfold sample; omega) gw
      rw [sampleRoot bz] at pz
      rw [sampleRoot bw] at pw
      obtain ⟨hr, ht⟩ := Prod.mk.inj he
      have h₁ := separated bz bw ht
      have h₂ := separated bw bz ht.symm
      exact Prod.ext (by omega) ht
  simpa using h

private lemma bound : ∀ᶠ x : ℕ in atTop,
    256 * ((Icc 1 x).filter (fun n => Nat.gcd n (S n) = 1)).card ≤ 255 * x := by
  filter_upwards [eventually_ge_atTop 64] with x hx
  let d := x.sqrt / 8
  have h8 : 8 ≤ x.sqrt := Nat.le_sqrt'.mpr hx
  have hlow : 8*d ≤ x.sqrt := by unfold d; omega
  have hhigh : x.sqrt < 16*d := by unfold d; omega
  have hsize : x < 256*(d*d) := by
    have := Nat.sqrt_lt'.mp hhigh
    nlinarith
  have bad : ((box d).filter fun z => ¬good (sample z)).card ≤
      ((Icc 1 x).filter fun n => ¬Nat.gcd n (S n) = 1).card := by
    apply card_le_card_of_injOn sample
    · intro z hz
      obtain ⟨hb, hg⟩ := mem_filter.mp hz
      have hr := sampleRoot hb
      simp only [box, mem_product, mem_Ico, mem_range] at hb
      have hl : sample z < (8*d)^2 := Nat.sqrt_lt'.mp (by omega)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold sample; omega,
        hl.le.trans (Nat.le_sqrt'.mp hlow)⟩, hg⟩
    · intro z hz w hw he
      have hr := sampleRoot (mem_filter.mp hz).1
      rw [he, sampleRoot (mem_filter.mp hw).1] at hr
      unfold sample at he
      rw [hr] at he
      exact Prod.ext hr.symm (by omega)
  have hb := card_filter_add_card_filter_not (s := box d) (fun z => good (sample z))
  have hc : (box d).card = 7*(d*d) := by
    rw [box, card_product, Nat.card_Ico, card_range, show 8*d-d = 7*d by omega, mul_assoc]
  rw [hc] at hb
  have ha := card_filter_add_card_filter_not (s := Icc 1 x) (fun n => Nat.gcd n (S n) = 1)
  rw [Nat.card_Icc] at ha
  have := few d
  rw [mul_assoc] at this
  omega

end RemainderCount

theorem OMA.solution : type_of% @OMA.S_mo_351457_c2.main := by
  constructor
  · exact RemainderCount.bound
  · intro Ω _ μ _ R hr hu hm hi
    apply measure_limsup_eq_one hm hi
    by_contra h
    apply not_summable_one_div_on_primes
    have he : (fun p => (μ (exceptional R p)).toReal) =
        Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p) := by
      funext p
      by_cases hp : p.Prime
      · have e : exceptional R p = {ω | R p ω = 0} := by
          ext ω
          change (p.Prime ∧ 1 < Nat.gcd p (R p ω)) ↔ R p ω = 0
          constructor
          · intro hω
            have hd := hp.dvd_iff_not_coprime.mpr (show ¬p.Coprime (R p ω) from
              ne_of_gt hω.2)
            exact Nat.eq_zero_of_dvd_of_lt hd (hr p hp ω)
          · intro hω
            exact ⟨hp, by rw [hω, Nat.gcd_zero_right]; exact hp.one_lt⟩
        rw [e, hu p hp 0 hp.pos, ENNReal.toReal_ofReal (by positivity)]
        simp [hp]
      · simp [exceptional, hp]
    rw [← he]
    exact ENNReal.summable_toReal h
