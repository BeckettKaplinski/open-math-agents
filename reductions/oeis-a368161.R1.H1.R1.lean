import OMAReductions.R_oeis_a368161_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A368161 by J. Stauduhar and Tim Peters.
-- Small witness sums from the entry. The enumeration is by increasing
-- value, so different representations of one power must count only once.

namespace OMA.R_oeis_a368161_R1_H1_R1
open OMA.S_oeis_a368161
open Finset

lemma unbounded : (Set.ofPred PPow).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro x
  exact ⟨(x+1)^2,⟨x+1,2,by omega,by decide,rfl⟩,by nlinarith⟩

lemma after (i x : ℕ) (hx : PPow x) (lt : Nat.nth PPow i < x) :
    Nat.nth PPow (i+1) ≤ x := by
  classical
  have hk := Nat.nth_count hx
  rw [← hk] at lt ⊢
  exact (Nat.nth_le_nth unbounded).mpr ((Nat.nth_lt_nth unbounded).mp lt)

lemma consecutive (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    (mem : ∀ k, k < n → PPow (f k))
    (gap : ∀ k, k+1 < n → f k < f (k+1) ∧
      ∀ v, PPow v → f k < v → f (k+1) ≤ v) :
    ∃ i, ∀ k < n, Nat.nth PPow (i+k) = f k := by
  classical
  refine ⟨Nat.count PPow (f 0),?_⟩
  intro k hk
  induction k with
  | zero => exact Nat.nth_count (mem 0 hn)
  | succ k ih =>
    have a := ih (by omega)
    obtain ⟨lt,only⟩ := gap k hk
    apply le_antisymm
    · exact after _ _ (mem _ hk) (a.trans_lt lt)
    · exact only _ (Nat.nth_mem_of_infinite unbounded _)
        (a.symm.trans_lt (Nat.nth_strictMono unbounded (Nat.lt_succ_self _)))

/-- A short list can certify gaps even when the values have sixteen
digits. For each exponent use a cut on the base, with the higher
exponents excluded by an upper bound on the last term. -/
lemma certificate (n : ℕ) (f b e : ℕ → ℕ) (cut : ℕ → ℕ → ℕ) (z : ℕ)
    (hn : 0 < n)
    (terms : ∀ i : Fin n, 1 < f i.val ∧ f i.val < 2^55 ∧
      1 ≤ b i.val ∧ 2 ≤ e i.val ∧ f i.val = b i.val ^ e i.val)
    (gaps : ∀ i : Fin (n-1), f i.val < f (i.val+1) ∧
      ∀ t : Fin 55, 2 ≤ t.val →
        cut i.val t.val ^ t.val ≤ f i.val ∧ f (i.val+1) ≤ (cut i.val t.val+1)^t.val)
    (sz : 1 ≤ z) (total : ∑ j ∈ range n, f j = z^2) :
    ∃ i : ℕ, PPow (∑ k ∈ range n, Nat.nth PPow (i+k)) := by
  have mem (k : ℕ) (hk : k < n) : PPow (f k) := by
    exact ⟨b k,e k,(terms ⟨k,hk⟩).2.2⟩
  have gap (k : ℕ) (hk : k+1 < n) :
      f k < f (k+1) ∧ ∀ v, PPow v → f k < v → f (k+1) ≤ v := by
    obtain ⟨lt,h⟩ := gaps ⟨k,by omega⟩
    refine ⟨lt,?_⟩
    rintro _ ⟨a,r,ha,hr,rfl⟩ low
    have two : 2 ≤ a := by
      by_contra! h
      have eq : a = 1 := by omega
      rw [eq,one_pow] at low
      exact (terms ⟨k,by omega⟩).1.not_ge low.le
    by_cases small : r < 55
    · have q : cut k r ^ r ≤ f k ∧ f (k+1) ≤ (cut k r+1)^r := h ⟨r,small⟩ hr
      have hcut : cut k r < a := by
        by_contra! h'
        exact low.not_ge ((Nat.pow_le_pow_left h' r).trans q.1)
      exact q.2.trans (Nat.pow_le_pow_left hcut r)
    have lim : f (k+1) < 2^55 := (terms ⟨k+1,hk⟩).2.1
    exact lim.le.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 55 ≤ r)).trans
      (Nat.pow_le_pow_left two r))
  obtain ⟨i,h⟩ := consecutive n hn f mem gap
  refine ⟨i,z,2,sz,by decide,?_⟩
  exact (sum_congr rfl (fun k hk => h k (mem_range.mp hk))).trans total

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma solve2 : ∃ i : ℕ, PPow (∑ k ∈ range 2, Nat.nth PPow (i+k)) := by
  apply certificate 2
    (fun k => [9,16].getD k 0)
    (fun k => [3,2].getD k 0)
    (fun k => [2,4].getD k 0)
    (fun k t => ([
      [0,0,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]].getD k []).getD t 0)
    5 <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma solve4 : ∃ i : ℕ, PPow (∑ k ∈ range 4, Nat.nth PPow (i+k)) := by
  apply certificate 4
    (fun k => [16,25,27,32].getD k 0)
    (fun k => [2,5,3,2].getD k 0)
    (fun k => [4,2,3,5].getD k 0)
    (fun k t => ([
      [0,0,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]].getD k []).getD t 0)
    10 <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma solve6 : ∃ i : ℕ, PPow (∑ k ∈ range 6, Nat.nth PPow (i+k)) := by
  apply certificate 6
    (fun k => [27,32,36,49,64,81].getD k 0)
    (fun k => [3,2,6,7,2,3].getD k 0)
    (fun k => [3,5,2,2,6,4].getD k 0)
    (fun k t => ([
      [0,0,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,7,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,8,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]].getD k []).getD t 0)
    17 <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma solve8 : ∃ i : ℕ, PPow (∑ k ∈ range 8, Nat.nth PPow (i+k)) := by
  apply certificate 8
    (fun k => [299324601,299359204,299393809,299418309,299428416,299463025,299497636,299532249].getD k 0)
    (fun k => [17301,17302,17303,669,17304,17305,17306,17307].getD k 0)
    (fun k => [2,2,2,3,2,2,2,2].getD k 0)
    (fun k t => ([
      [0,0,17301,668,131,49,25,16,11,8,7,5,5,4,4,3,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,17302,668,131,49,25,16,11,8,7,5,5,4,4,3,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,17303,668,131,49,25,16,11,8,7,5,5,4,4,3,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,17303,669,131,49,25,16,11,8,7,5,5,4,4,3,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,17304,669,131,49,25,16,11,8,7,5,5,4,4,3,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,17305,669,131,49,25,16,11,8,7,5,5,4,4,3,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,17306,669,131,49,25,16,11,8,7,5,5,4,4,3,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]].getD k []).getD t 0)
    48943 <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma solve10 : ∃ i : ℕ, PPow (∑ k ∈ range 10, Nat.nth PPow (i+k)) := by
  apply certificate 10
    (fun k => [1538623375584100,1538623454034681,1538623532485264,1538623610935849,1538623689386436,1538623767837025,1538623846287616,1538623924738209,1538623954900000,1538624003188804].getD k 0)
    (fun k => [39225290,39225291,39225292,39225293,39225294,39225295,39225296,39225297,1090,39225298].getD k 0)
    (fun k => [2,2,2,2,2,2,2,2,5,2].getD k 0)
    (fun k t => ([
      [0,0,39225290,115445,6263,1089,339,147,79,48,33,24,18,14,12,10,8,7,6,6,5,5,4,4,4,4,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1],
      [0,0,39225291,115445,6263,1089,339,147,79,48,33,24,18,14,12,10,8,7,6,6,5,5,4,4,4,4,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1],
      [0,0,39225292,115445,6263,1089,339,147,79,48,33,24,18,14,12,10,8,7,6,6,5,5,4,4,4,4,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1],
      [0,0,39225293,115445,6263,1089,339,147,79,48,33,24,18,14,12,10,8,7,6,6,5,5,4,4,4,4,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1],
      [0,0,39225294,115445,6263,1089,339,147,79,48,33,24,18,14,12,10,8,7,6,6,5,5,4,4,4,4,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1],
      [0,0,39225295,115445,6263,1089,339,147,79,48,33,24,18,14,12,10,8,7,6,6,5,5,4,4,4,4,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1],
      [0,0,39225296,115445,6263,1089,339,147,79,48,33,24,18,14,12,10,8,7,6,6,5,5,4,4,4,4,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1],
      [0,0,39225297,115445,6263,1089,339,147,79,48,33,24,18,14,12,10,8,7,6,6,5,5,4,4,4,4,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1],
      [0,0,39225297,115445,6263,1090,339,147,79,48,33,24,18,14,12,10,8,7,6,6,5,5,4,4,4,4,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]].getD k []).getD t 0)
    124041272 <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma solve12 : ∃ i : ℕ, PPow (∑ k ∈ range 12, Nat.nth PPow (i+k)) := by
  apply certificate 12
    (fun k => [17956,18225,18496,18769,19044,19321,19600,19683,19881,20164,20449,20736].getD k 0)
    (fun k => [134,135,136,137,138,139,140,3,141,142,143,12].getD k 0)
    (fun k => [2,2,2,2,2,2,2,9,2,2,2,4].getD k 0)
    (fun k t => ([
      [0,0,134,26,11,7,5,4,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,135,26,11,7,5,4,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,136,26,11,7,5,4,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,137,26,11,7,5,4,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,138,26,11,7,5,4,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,139,26,11,7,5,4,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,140,26,11,7,5,4,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,140,27,11,7,5,4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,141,27,11,7,5,4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,142,27,11,7,5,4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
      [0,0,143,27,11,7,5,4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]].getD k []).getD t 0)
    482 <;> decide +kernel

lemma square_sum (a n : ℕ) :
    12 * (∑ k ∈ range n, (a+1+k)^2) + n = n * (3*(2*a+n+1)^2+n^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linear_combination ih

/-- If p divides n exactly once and 3 times a square is never 1 mod p,
a run of n squares alone cannot work, whatever the target exponent. -/
lemma obstruction (a n p : ℕ) (hp : p.Prime) (h12 : ¬ p ∣ 12)
    (hn : p ∣ n) (ho : ¬ p^2 ∣ n) (hs : ∀ x : ℕ, 3*x^2 % p ≠ 1) :
    ¬ PPow (∑ k ∈ range n, (a+1+k)^2) := by
  let S := ∑ k ∈ range n, (a+1+k)^2
  let T := 3*(2*a+n+1)^2 + n^2
  have eq : 12*S+n = n*T := square_sum a n
  have f : p ∣ 12*S+n := eq.symm ▸ (show p ∣ n*T from dvd_mul_of_dvd_left hn T)
  have d : p ∣ S := (hp.dvd_mul.mp ((Nat.dvd_add_left hn).mp f)).resolve_left h12
  intro pp
  have sq : p^2 ∣ S := by
    obtain ⟨b,e,_,he,h⟩ := pp
    change S = b ^ e at h
    rw [h] at d ⊢
    exact dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow d) 2) (pow_dvd_pow b he)
  have Tpos : 1 ≤ T := by change 0 < T; unfold T; positivity
  have div : p^2 ∣ n*(T-1) := by
    have aux : n*(T-1) = 12*S := by
      rw [Nat.mul_sub,Nat.mul_one,← eq,Nat.add_sub_cancel]
    rw [aux]
    exact dvd_mul_of_dvd_right sq _
  have dd : p ∣ T-1 := by
    obtain ⟨v,hv⟩ := hn
    have nv : ¬ p ∣ v := by
      intro hv'
      apply ho
      rw [hv,pow_two]
      exact mul_dvd_mul_left p hv'
    rw [hv,Nat.mul_assoc,pow_two] at div
    exact (hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos div)).resolve_left nv
  have one : T%p = 1 := by
    calc
      T%p = (T-1+1)%p := by rw [Nat.sub_add_cancel Tpos]
      _ = 1 := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dd,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hp.one_lt]
  have d2 : p ∣ n^2 := dvd_trans hn (dvd_pow_self _ (by decide : 2 ≠ 0))
  unfold T at one
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd d2,add_zero,Nat.mod_mod] at one
  exact hs _ one

lemma consecutive_squares (n i : ℕ) (hn : 0 < n)
    (allSq : ∀ k < n, IsSquare (Nat.nth PPow (i+k))) :
    ∃ a : ℕ, ∀ k < n, Nat.nth PPow (i+k) = (a+1+k)^2 := by
  obtain ⟨s,hs⟩ := allSq 0 hn
  have pos : 0 < s := by
    obtain ⟨b,e,hb,_,h⟩ := Nat.nth_mem_of_infinite unbounded (i+0)
    have positive : 0 < s*s := by rw [← hs,h]; positivity
    by_contra! h0
    rw [show s=0 by omega] at positive
    simp at positive
  obtain ⟨a,ha⟩ : ∃ a, s=a+1 := ⟨s-1,by omega⟩
  refine ⟨a,?_⟩
  intro k hk
  induction k with
  | zero => simpa only [ha,pow_two,Nat.add_zero] using hs
  | succ k ih =>
    have last := ih (by omega)
    obtain ⟨v,hv⟩ := allSq (k+1) hk
    rw [← pow_two] at hv
    have lt : (a+1+k)^2 < v^2 := by
      rw [← last,← hv]
      exact Nat.nth_strictMono unbounded (by omega)
    have closer := after (i+k) ((a+1+(k+1))^2)
      ⟨a+1+(k+1),2,by omega,by decide,rfl⟩ (by rw [last];gcongr;omega)
    apply le_antisymm closer
    rw [Nat.add_assoc i k 1,hv]
    have hlt : a+1+k < v := by
      by_contra! hu
      exact lt.not_ge (Nat.pow_le_pow_left hu 2)
    exact Nat.pow_le_pow_left (by omega) _

lemma must_mix (n i p : ℕ) (hn : 0 < n)
    (hp : p.Prime) (h12 : ¬ p ∣ 12) (hd : p ∣ n) (ho : ¬ p^2 ∣ n)
    (hs : ∀ x : ℕ, 3*x^2 % p ≠ 1)
    (good : PPow (∑ k ∈ range n, Nat.nth PPow (i+k))) :
    ∃ j < n, ¬ IsSquare (Nat.nth PPow (i+j)) := by
  by_contra! h
  obtain ⟨a,ha⟩ := consecutive_squares n i hn h
  apply obstruction a n p hp h12 hd ho hs
  rwa [← sum_congr (rfl : range n = range n) (fun k hk => ha k (mem_range.mp hk))]


lemma fourteen (i : ℕ) (h : PPow (∑ k ∈ range 14, Nat.nth PPow (i+k))) :
    ∃ j < 14, ¬ IsSquare (Nat.nth PPow (i+j)) := by
  apply must_mix 14 i 7 (by decide) (by decide) (by decide) (by decide) (by decide) _ h
  intro x
  have table : ∀ a : Fin 7, 3*a.val^2 % 7 ≠ 1 := by decide
  have z := table ⟨x%7,Nat.mod_lt x (by decide)⟩
  change 3*(x%7)^2%7 ≠ 1 at z
  rw [Nat.mul_mod,← Nat.pow_mod,← Nat.mul_mod] at z
  exact z

lemma twenty (i : ℕ) (h : PPow (∑ k ∈ range 20, Nat.nth PPow (i+k))) :
    ∃ j < 20, ¬ IsSquare (Nat.nth PPow (i+j)) := by
  apply must_mix 20 i 5 (by decide) (by decide) (by decide) (by decide) (by decide) _ h
  intro x
  have table : ∀ a : Fin 5, 3*a.val^2 % 5 ≠ 1 := by decide
  have z := table ⟨x%5,Nat.mod_lt x (by decide)⟩
  change 3*(x%5)^2%5 ≠ 1 at z
  rw [Nat.mul_mod,← Nat.pow_mod,← Nat.mul_mod] at z
  exact z

open scoped Classical

/-- For lengths with a prime obstruction the variables are a base, an
odd prime exponent and an offset less than n. The event is required to
be the first nonsquare, making its location unique for a given run. -/
def H1 : Prop :=
  ∀ n : ℕ, n%2 = 0 → 14 ≤ n →
    (∃ p : ℕ, p.Prime ∧ ¬ p ∣ 12 ∧ p ∣ n ∧ ¬ p^2 ∣ n ∧
      ∀ x : ℕ, 3*x^2 % p ≠ 1) →
    ∃ b e j : ℕ, 2 ≤ b ∧ e.Prime ∧ 3 ≤ e ∧ ¬ IsSquare (b^e) ∧ j < n ∧
      j ≤ Nat.count PPow (b^e) ∧
      (∀ t < j, IsSquare (Nat.nth PPow (Nat.count PPow (b^e)-j+t))) ∧
      PPow (∑ t ∈ range n, Nat.nth PPow (Nat.count PPow (b^e)-j+t))

/-- For the remaining lengths use an interval with distinct values,
without enumerating the sequence or prescribing a target exponent. -/
def H2 : Prop :=
  ∀ n : ℕ, n%2 = 0 → 14 ≤ n →
    (∀ p : ℕ, p.Prime → ¬ p ∣ 12 → p ∣ n → ¬ p^2 ∣ n →
      ∃ x : ℕ, 3*x^2 % p = 1) →
    ∃ L U : ℕ, Nat.count PPow U = Nat.count PPow L+n ∧
      PPow (∑ x ∈ (Ico L U).filter PPow, x)

lemma interval (L U n : ℕ) (size : Nat.count PPow U = Nat.count PPow L+n) :
    (∑ k ∈ range n, Nat.nth PPow (Nat.count PPow L+k)) =
      ∑ x ∈ (Ico L U).filter PPow, x := by
  apply sum_bij (fun k _ => Nat.nth PPow (Nat.count PPow L+k))
  · intro k hk
    rw [mem_filter,mem_Ico,← Nat.count_le_iff_le_nth unbounded,
      ← Nat.lt_nth_iff_count_lt unbounded,size]
    exact ⟨⟨Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp hk) _⟩,
      Nat.nth_mem_of_infinite unbounded _⟩
  · intro i hi j hj h
    exact Nat.add_left_cancel ((Nat.nth_strictMono unbounded).injective h)
  · intro x hx
    obtain ⟨g,h⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := mem_Ico.mp g
    have c := Nat.nth_count h
    have l : Nat.count PPow L ≤ Nat.count PPow x :=
      (Nat.count_le_iff_le_nth unbounded).mpr (by rwa [c])
    have r : Nat.count PPow x < Nat.count PPow U :=
      (Nat.lt_nth_iff_count_lt unbounded).mpr (by rwa [c])
    refine ⟨Nat.count PPow x - Nat.count PPow L,mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le l,c]
  · exact fun _ _ => rfl

lemma prime_event {x : ℕ} (pow : PPow x) (non : ¬ IsSquare x) :
    ∃ b e : ℕ, 2 ≤ b ∧ e.Prime ∧ 3 ≤ e ∧ x = b^e := by
  obtain ⟨a,r,ha,hr,h⟩ := pow
  obtain ⟨e,he,s,hs⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
  have eq : x = (a^s)^e := by rw [h,hs,Nat.mul_comm e s,pow_mul]
  have eb : e ≠ 2 := by
    intro z
    rw [z,pow_two] at eq
    exact non ⟨a^s,eq⟩
  have b : 2 ≤ a^s := by
    have pos : 0 < a^s := by positivity
    by_contra! h'
    rw [show a^s=1 by omega,one_pow] at eq
    exact non ⟨1,eq⟩
  exact ⟨a^s,e,b,he,by have := he.two_le; omega,eq⟩

/-- The event criterion loses no solutions. -/
lemma necessary (even : OMA.R_oeis_a368161_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n hn big block
    obtain ⟨p,hp,h12,hd,ho,hs⟩ := block
    obtain ⟨i,good⟩ := even n hn (by omega)
    have hit := must_mix _ _ _ (by omega : 0 < n) hp h12 hd ho hs good
    let j := Nat.find hit
    have spec : j < n ∧ ¬ IsSquare (Nat.nth PPow (i+j)) := Nat.find_spec hit
    obtain ⟨b,e,hb,he,h3,hx⟩ :=
      prime_event (Nat.nth_mem_of_infinite unbounded (i+j)) spec.2
    refine ⟨b,e,j,hb,he,h3,?_⟩
    rw [← hx,Nat.count_nth_of_infinite unbounded,Nat.add_sub_cancel]
    refine ⟨spec.2,spec.1,by omega,?_,good⟩
    intro t ht
    by_contra bad
    exact Nat.find_min hit ht ⟨by omega,bad⟩
  · intro n hn big _
    obtain ⟨i,good⟩ := even n hn (by omega)
    have size : Nat.count PPow (Nat.nth PPow (i+n)) =
        Nat.count PPow (Nat.nth PPow i)+n := by rw [Nat.count_nth_of_infinite unbounded,
          Nat.count_nth_of_infinite unbounded]
    refine ⟨_,_,size,?_⟩
    rwa [← interval _ _ _ size,Nat.count_nth_of_infinite unbounded]

theorem main : H1 → H2 → OMA.R_oeis_a368161_R1.H1 := by
  intro blocked other n even hn
  by_cases big : 14 ≤ n
  · by_cases bad : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 12 ∧ p ∣ n ∧ ¬ p^2 ∣ n ∧
        ∀ x : ℕ, 3*x^2 % p ≠ 1
    · obtain ⟨b,e,j,_,_,_,_,_,_,_,good⟩ := blocked n even big bad
      exact ⟨Nat.count PPow (b^e)-j,good⟩
    push Not at bad
    obtain ⟨L,U,size,good⟩ := other n even big bad
    exact ⟨Nat.count PPow L,by rwa [interval L U n size]⟩
  rcases show n=2 ∨ n=4 ∨ n=6 ∨ n=8 ∨ n=10 ∨ n=12 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact solve2
  · exact solve4
  · exact solve6
  · exact solve8
  · exact solve10
  · exact solve12

end OMA.R_oeis_a368161_R1_H1_R1
