import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1
-- Credit: @connoranderson

/-! # All fourth primes from 41 upward

An upper bound on the divisor sum first forces the fifth prime below 160.
The central interval of subset sums of proper divisors lifts from 5175.
The exact sum 4497 for its proper divisors covers the first large prime.
The only possible excesses t are 2, 7, 11, 22.

For u the first five prime powers and n = u*r, σ(u) divides 2ur+t.
A geometric-series bound eliminates many prefixes. Short progressions
of possibilities for r are checked by the multiplicity of their least
prime factor. For longer progressions, the sixth prime is below 160,
so absorb its power into u and check a short progression for the
remaining three factors. All coefficients are verified in the kernel.

The lemma family also handles the earlier cutoff of 39 since the
first prime at least 39 is 41.
-/

open Finset Nat
namespace WeirdPrefix

def hits (S : Finset ℕ) (t : ℕ) := ∃ T ⊆ S, ∑ i ∈ T, i = t

def rich (S : Finset ℕ) :=
  ∀ t : ℕ, 23 ≤ t → t+23 ≤ ∑ i ∈ S, i → hits S t

lemma flip {S : Finset ℕ} {t : ℕ} (h : hits S t) : hits S ((∑ i ∈ S, i) - t) := by
  obtain ⟨T,hT,he⟩ := h
  refine ⟨S \ T, sdiff_subset, ?_⟩
  have h := sum_sdiff (f := fun i => i) hT
  omega

lemma half {S : Finset ℕ}
    (h : ∀ t, 23 ≤ t → 2*t ≤ ∑ i ∈ S, i → hits S t) : rich S := by
  intro t lo hi
  by_cases hc : 2*t ≤ ∑ i ∈ S, i
  · exact h t lo hc
  have hn := flip (h ((∑ i ∈ S, i)-t) (by omega) (by omega))
  rwa [show (∑ i ∈ S, i) - ((∑ i ∈ S, i) - t) = t by omega] at hn

lemma grow {S : Finset ℕ} {a : ℕ} (h : rich S) (ha : a ∉ S)
    (hd : a+45 ≤ ∑ i ∈ S, i) : rich (insert a S) := by
  intro t lo hi
  rw [sum_insert ha] at hi
  by_cases ht : t+23 ≤ ∑ i ∈ S, i
  · obtain ⟨T,hT,he⟩ := h t lo ht
    exact ⟨T, hT.trans (subset_insert _ _), he⟩
  obtain ⟨T,hT,he⟩ := h (t-a) (by omega) (by omega)
  refine ⟨insert a T, insert_subset_insert a hT, ?_⟩
  rw [sum_insert (fun hm => ha (hT hm))]
  omega

def makes : List ℕ → ℕ → Bool
  | [], t => t == 0
  | a :: l, t => makes l t || (decide (a ≤ t) && makes l (t-a))

lemma realize {l : List ℕ} (hl : l.Nodup) {t : ℕ} (ht : makes l t = true) :
    hits l.toFinset t := by
  induction l generalizing t with
  | nil =>
    simp [makes] at ht
    exact ⟨∅, empty_subset _, by simp [ht]⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons]
    simp only [makes, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with h | ⟨hle,h⟩
    · obtain ⟨T,hT,he⟩ := ih hl.2 h
      exact ⟨T, hT.trans (subset_insert _ _), he⟩
    obtain ⟨T,hT,he⟩ := ih hl.2 h
    refine ⟨insert a T, insert_subset_insert a hT, ?_⟩
    rw [sum_insert (fun hm => hl.1 (List.mem_toFinset.mp (hT hm)))]
    omega

lemma seed : rich (Nat.properDivisors 5175) := by
  let L : List ℕ := [1725,1035,575,345,225,207,115,75,69,45,25,23,15,9,5,3,1]
  have h : L.toFinset = Nat.properDivisors 5175 := by
    have hl : ∀ i ∈ L, i ∣ 5175 ∧ i < 5175 := by decide +kernel
    apply Nat.eq_properDivisors_of_subset_of_sum_eq_sum
    · intro i hi
      exact Nat.mem_properDivisors.mpr (hl _ (List.mem_toFinset.mp hi))
    · decide +kernel
  rw [← h]
  dsimp only [L]
  simp only [List.toFinset_cons, List.toFinset_nil]
  iterate 9
    refine grow ?_ (by decide +kernel) (by decide +kernel)
  apply half
  intro t lo hi
  let W : List ℕ := [45,25,23,15,9,5,3,1]
  change 2*t ≤ ∑ i ∈ W.toFinset, i at hi
  rw [show (∑ i ∈ W.toFinset, i) = 126 by decide +kernel] at hi
  have chk : ∀ i : Fin 64, 23 ≤ i.val → makes [45,25,23,15,9,5,3,1] i.val = true := by
    decide +kernel
  exact realize (l := W) (by decide +kernel) (chk ⟨t, by omega⟩ lo)

def reps (n p : ℕ) := ∀ i : ℕ, i < p →
  ∃ T ⊆ n.divisors, (∀ v ∈ T, ¬p ∣ v) ∧ (∑ v ∈ T, v) ≤ p + 150 ∧
    (∑ v ∈ T, v) % p = i

lemma third {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    n ≤ 3 * ∑ i ∈ n.properDivisors, i := by
  obtain ⟨a, rfl⟩ := h3
  have ha : a ∈ (3*a).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, by omega⟩
  exact Nat.mul_le_mul_left 3 (single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) ha)

lemma scaleSum {p : ℕ} (hp : 0 < p) (S : Finset ℕ) :
    (∑ i ∈ S.image (p*·), i) = p * ∑ i ∈ S, i := by
  rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he), Finset.mul_sum]

lemma up {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (∑ i ∈ (n*p).properDivisors, i) ≤
      p * (∑ i ∈ n.properDivisors, i) + ((∑ i ∈ n.properDivisors, i) + n) := by
  let S := n.properDivisors.image (p*·)
  have hs : (n*p).properDivisors ⊆ S ∪ n.divisors := by
    intro d hd
    obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [mem_union]
    by_cases h : p ∣ d
    · left
      obtain ⟨b, rfl⟩ := h
      rw [Nat.mul_comm n] at hd hlt
      exact mem_image.mpr ⟨b, Nat.mem_properDivisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd, Nat.lt_of_mul_lt_mul_left hlt⟩, rfl⟩
    · exact .inr (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd, hn.ne'⟩)
  have h1 := sum_le_sum_of_subset (f := fun x => x) hs
  have h2 := (show (∑ x ∈ S ∪ n.divisors, x) + (∑ x ∈ S ∩ n.divisors, x) =
    (∑ x ∈ S, x) + ∑ x ∈ n.divisors, x from sum_union_inter)
  have h3 : (∑ i ∈ S, i) = p * ∑ i ∈ n.properDivisors, i := scaleSum hp.pos _
  rw [h3, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h2
  omega

lemma extend {n p : ℕ} (h : rich n.properDivisors) (h3 : 3 ∣ n) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 72*p+750 ≤ n ∨ 5175 ≤ n ∧ 5175 ∣ n ∧ p < 160) (hr : reps n p) :
    rich (n*p).properDivisors := by
  have hn : 0 < n := by omega
  have hall : n.divisors ⊆ (n*p).properDivisors :=
    Nat.divisors_subset_properDivisors (by positivity) (dvd_mul_right n p)
      (Nat.ne_of_lt (by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) hn))
  apply half
  intro t lo hi
  by_cases ht : t+23 ≤ ∑ i ∈ n.properDivisors, i
  · obtain ⟨T,hs,he⟩ := h t lo ht
    exact ⟨T, hs.trans (Nat.properDivisors_subset_divisors.trans hall), he⟩
  obtain ⟨T,hT,hfree,hsmall,hmod⟩ := hr (t%p) (Nat.mod_lt _ hp.pos)
  let v := ∑ i ∈ T, i
  have hv : v ≤ p+150 := hsmall
  have hm : v%p = t%p := hmod
  let m := ∑ i ∈ n.properDivisors, i
  have hh : n ≤ 3*m := third hn h3
  have hm0 : 24*p+250 ≤ m := by
    rcases hl with hl|⟨hmn,hd,hsmall'⟩
    · omega
    have hsub : (5175:ℕ).properDivisors ⊆ n.properDivisors := by
      intro i hi
      obtain ⟨h1,h2⟩ := Nat.mem_properDivisors.mp hi
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans h1 hd, lt_of_lt_of_le h2 hmn⟩
    have hlower : 4497 ≤ m :=
      (by decide +kernel : 4497 ≤ ∑ i ∈ (5175:ℕ).properDivisors, i).trans
        (sum_le_sum_of_subset (f := fun i => i) hsub)
    omega
  have ht0 : v+23*p ≤ t := by omega
  have hmul : t + 23*p ≤ p*m := by
    have hu : (∑ i ∈ (n*p).properDivisors, i) ≤ p*m + (m+n) := up hp hn
    by_cases hp6 : 6 ≤ p
    · nlinarith only [hi, hu, hh, Nat.mul_le_mul_right m hp6, hm0]
    · have hpe : p = 5 := by omega
      subst p
      omega
  have hd : p ∣ t-v := by
    have h1 := Nat.mod_add_div t p
    have h2 := Nat.mod_add_div v p
    rw [show t-v = p*(t/p) - p*(v/p) by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨u, hu⟩ := hd
  have heq : p*u + v = t := by omega
  have hlow : 23 ≤ u := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_comm p 23]; omega : p*23 ≤ p*u) hp.pos
  have hhigh : u+23 ≤ m := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_add, Nat.mul_comm p 23]; omega : p*(u+23) ≤ p*m) hp.pos
  obtain ⟨U,hU,hue⟩ := h u hlow hhigh
  have hs : U.image (p*·) ⊆ (n*p).properDivisors := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hdj,hlt⟩ := Nat.mem_properDivisors.mp (hU hj)
    rw [Nat.mul_comm n]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left p hdj, Nat.mul_lt_mul_of_pos_left hlt hp.pos⟩
  have dis : Disjoint (U.image (p*·)) T := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hfree _ hi' (dvd_mul_right _ _)
  refine ⟨U.image (p*·) ∪ T, union_subset hs (hT.trans hall), ?_⟩
  rw [sum_union dis, scaleSum hp.pos, hue]
  exact heq

lemma transport {n m p : ℕ} (h : reps n p) (hd : n ∣ m) (hm : 0 < m) : reps m p := by
  intro i hi
  obtain ⟨T,hs,he⟩ := h i hi
  refine ⟨T, ?_, he⟩
  intro j hj
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp (hs hj)).1 hd, hm.ne'⟩

lemma powers {n p : ℕ} (h : rich n.properDivisors) (h3 : 3 ∣ n) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 72*p+750 ≤ n ∨ 5175 ≤ n ∧ 5175 ∣ n ∧ p < 160) (hr : reps n p) (e : ℕ) :
    rich (n*p^e).properDivisors := by
  induction e with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    have h0 : 0 < n := by omega
    have h1 := hp.pos
    have h2 : 0 < n*p^k := by positivity
    have h3' := dvd_mul_right n (p^k)
    apply extend ih (dvd_trans h3 h3') hp hp5 _ (transport hr h3' h2)
    have hl' := Nat.le_of_dvd h2 h3'
    rcases hl with hl|⟨hn,hd,hp'⟩
    · exact .inl (hl.trans hl')
    exact .inr ⟨hn.trans hl', dvd_trans hd h3', hp'⟩

lemma fresh {n p : ℕ} (h : rich n.properDivisors) (h3 : 3 ∣ n) (hp : p.Prime)
    (hp23 : 23 ≤ p) (hl : 72*p+750 ≤ n ∨ 5175 ≤ n ∧ 5175 ∣ n ∧ p < 160) (hc : p.Coprime n) (e : ℕ) :
    rich (n*p^e).properDivisors := by
  apply powers h h3 hp (by omega) hl _ e
  intro i hi
  let v := if i < 23 then i+p else i
  have hv : 23 ≤ v ∧ v ≤ p+22 ∧ v % p = i := by
    dsimp [v]
    split
    · exact ⟨by omega, by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]⟩
    · exact ⟨by omega, by omega, Nat.mod_eq_of_lt hi⟩
  have hn := third (by omega : 0 < n) h3
  obtain ⟨T,hT,he⟩ := h v hv.1 (by omega)
  refine ⟨T, hT.trans Nat.properDivisors_subset_divisors, ?_, by omega, by rw [he]; exact hv.2.2⟩
  intro j hj hd
  exact hp.coprime_iff_not_dvd.mp hc (dvd_trans hd (Nat.mem_properDivisors.mp (hT hj)).1)

lemma reps5 : reps 9 5 := by
  intro i hi
  interval_cases i
  · refine ⟨∅, ?_⟩
    decide +kernel
  · refine ⟨{1}, ?_⟩
    decide +kernel
  · refine ⟨{3,9}, ?_⟩
    decide +kernel
  · refine ⟨{3}, ?_⟩
    decide +kernel
  · refine ⟨{1,3}, ?_⟩
    decide +kernel

lemma reps23 : reps 225 23 := by
  intro i hi
  interval_cases i
  · refine ⟨∅, ?_⟩
    decide +kernel
  · refine ⟨{1}, ?_⟩
    decide +kernel
  · refine ⟨{1,9,15}, ?_⟩
    decide +kernel
  · refine ⟨{3}, ?_⟩
    decide +kernel
  · refine ⟨{1,3}, ?_⟩
    decide +kernel
  · refine ⟨{5}, ?_⟩
    decide +kernel
  · refine ⟨{1,5}, ?_⟩
    decide +kernel
  · refine ⟨{1,5,9,15}, ?_⟩
    decide +kernel
  · refine ⟨{3,5}, ?_⟩
    decide +kernel
  · refine ⟨{1,3,5}, ?_⟩
    decide +kernel
  · refine ⟨{1,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,3,5,25}, ?_⟩
    decide +kernel
  · refine ⟨{3,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,3,9}, ?_⟩
    decide +kernel
  · refine ⟨{5,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,5,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,15}, ?_⟩
    decide +kernel
  · refine ⟨{3,5,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,3,5,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,3,15}, ?_⟩
    decide +kernel
  · refine ⟨{5,15}, ?_⟩
    decide +kernel
  · refine ⟨{1,5,15}, ?_⟩
    decide +kernel
  · refine ⟨{5,15,25}, ?_⟩
    decide +kernel

structure Ready (n l : ℕ) : Prop where
  sums : rich n.properDivisors
  core : 5175 ∣ n
  pos : 0 < n
  free : ∀ q : ℕ, q.Prime → l < q → q.Coprime n

lemma sep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) : q.Coprime p :=
  (Nat.coprime_primes hq hp).mpr (by omega)

lemma Ready.step {n l p : ℕ} (h : Ready n l) (hp : p.Prime) (hlt : l < p)
    (hs : 23 ≤ p) (hl : 72*p+750 ≤ n ∨ 5175 ≤ n ∧ 5175 ∣ n ∧ p < 160) (e : ℕ) : Ready (n*p^e) p := by
  have h0 := h.pos
  have h1 := hp.pos
  refine ⟨fresh h.sums (dvd_trans (by decide : 3 ∣ 5175) h.core) hp hs hl
    (h.free p hp hlt) e, dvd_mul_of_dvd_left h.core _, by positivity, ?_⟩
  intro q hq hlt'
  exact (h.free q hq (lt_trans hlt hlt')).mul_right ((sep hp hq hlt').pow_right e)

lemma init {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) : Ready (9*5^a*23^b) 23 := by
  have h1 := powers seed (by decide) (by decide : Nat.Prime 5) (by decide) (by decide)
    (transport reps5 (by decide) (by decide)) (a-2)
  have h2 : 5175 ∣ 5175*5^(a-2) := dvd_mul_right _ _
  have h3 : 0 < 5175*5^(a-2) := by positivity
  have h4 := powers h1 (dvd_trans (by decide : 3 ∣ 5175) h2) (by decide : Nat.Prime 23)
    (by decide) (Or.inl (le_trans (by decide : 72*23+750 ≤ 5175) (Nat.le_of_dvd h3 h2)))
    (transport reps23 (dvd_trans (by decide : 225 ∣ 5175) h2) h3) (b-1)
  have he : 5175*5^(a-2)*23^(b-1) = 9*5^a*23^b := by
    conv => rhs; rw [← Nat.add_sub_of_le ha, ← Nat.add_sub_of_le hb, pow_add, pow_add]
    ring
  rw [he] at h4
  have hd := dvd_mul_of_dvd_left h2 (23^(b-1))
  rw [he] at hd
  refine ⟨h4, hd, by positivity, ?_⟩
  intro q hq hlt
  exact (((sep (by decide : Nat.Prime 3) hq (by omega)).pow_right 2).mul_right
    ((sep (by decide : Nat.Prime 5) hq (by omega)).pow_right a)).mul_right
    ((sep (by decide : Nat.Prime 23) hq hlt).pow_right b)

lemma limit {b t n p k : ℕ} (hn : b ≤ n) (hu : n*p^k < 10^21)
    (hc : 10^21 ≤ b*t^k) (hl : 72*t+750 ≤ b) : 72*p+750 ≤ n := by
  by_cases ht : t ≤ p
  · exact False.elim ((Nat.not_le.mpr hu) (hc.trans
      (Nat.mul_le_mul hn (Nat.pow_le_pow_left ht k))))
  omega

lemma powlower {a b k : ℕ} (h : a ≤ b) (h1 : 0 < k) : a ≤ b^k :=
  h.trans (Nat.le_self_pow (by omega) b)

lemma holes {n : ℕ} (hr : rich n.properDivisors) (hd : 5175 ∣ n) (hn : 0 < n)
    (hw : n.Weird) : ∃ t : ℕ, (t=2 ∨ t=7 ∨ t=11 ∨ t=22) ∧
      (∑ i ∈ n.divisors, i) = 2*n+t := by
  let m := ∑ i ∈ n.properDivisors, i
  have hl := Nat.le_of_dvd hn hd
  have ha : n < m := hw.1
  let t := m-n
  have hno : ¬hits n.properDivisors t := by
    intro h
    obtain ⟨T,hT,he⟩ := flip h
    exact hw.2 ⟨hn,T,hT,by
      change (∑ i ∈ T, i) = m-t at he
      omega⟩
  have ht : t < 23 := by
    by_contra! ht
    exact hno (hr t ht (show t+23 ≤ m by omega))
  refine ⟨t, ?_, ?_⟩
  · by_contra! hh
    have chk : ∀ i : Fin 23, i.val ≠ 2 → i.val ≠ 7 → i.val ≠ 11 → i.val ≠ 22 →
        makes [15,9,5,3,1] i.val = true := by decide +kernel
    obtain ⟨T,hT,he⟩ := realize (l := [15,9,5,3,1]) (by decide)
      (chk ⟨t,ht⟩ (by simpa using hh.1) (by simpa using hh.2.1)
        (by simpa using hh.2.2.1) (by simpa using hh.2.2.2))
    refine hno ⟨T, ?_, he⟩
    intro i hi
    have hc : ∀ j ∈ ([15,9,5,3,1] : List ℕ), j ∣ 5175 ∧ j < 5175 := by decide
    obtain ⟨hd',he'⟩ := hc i (List.mem_toFinset.mp (hT hi))
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd' hd, by omega⟩
  · rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change m+n = 2*n+t
    omega

def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo p k + p^(k+1)

lemma sigpow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ i ∈ (p^k).divisors, i) = geo p k := by
  rw [Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction k with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ, ih, geo]

def start (q p a b c d : ℕ) := 9*5^a*23^b*q^c*p^d

def sig (q p a b c d : ℕ) := 13*geo 5 a*geo 23 b*geo q c*geo p d

noncomputable section

def picks0 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 404327925 then (532927,549362,790) else
  if u = 573581475 then (1062329,1102484,790) else
  if u = 629999325 then (417479,433886,790) else
  if u = 686417175 then (853693,888317,790) else
  if u = 7805064375 then (4683553495,4773292924,2) else
  if u = 8572775625 then (186081057,189920791,2) else
  if u = 8603484075 then (4565125861,4649315081,2) else
  if u = 9340486875 then (8340119731,8522517112,2) else
  if u = 10108198125 then (1064279,1088672,790) else
  if u = 11305827675 then (1425054201,1455959609,2) else
  if u = 12161379375 then (10477147467,10765538767,2) else
  if u = 12204942525 then (2412298307,2473372922,2) else
  if u = 12411331875 then (5446317411,5584098406,2) else
  if u = 13179043125 then (7196540573,7382987272,2) else
  if u = 13250458125 then (3393025563,3490640269,2) else
  if u = 13405428675 then (3606130847,3702779198,2) else
  (0,0,0)

def picks1 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 13946754375 then (2337463231,2399291729,10) else
  if u = 14339536875 then (13016385,13404614,790) else
  if u = 14376672675 then (3210949561,3288650051,2) else
  if u = 14553781875 then (10412801467,10727864896,2) else
  if u = 14605914825 then (2888929893,2969946236,2) else
  if u = 15749983125 then (20608383,21253751,790) else
  if u = 15806400975 then (4534925,4666891,790) else
  if u = 16038499725 then (184324396,189593363,122) else
  if u = 16249888125 then (9509137621,9773257471,2) else
  if u = 17160429375 then (14646389,15123332,790) else
  if u = 17606773125 then (9016797281,9307323022,2) else
  if u = 17616057075 then (5659235177,5829426047,2) else
  if u = 17785310625 then (3004206437,3089733296,10) else
  if u = 17816019075 then (10679906189,10959716543,2) else
  if u = 18695851875 then (8241451555,8512054939,2) else
  if u = 19193614425 then (15281509067,15760121054,2) else
  (0,0,0)

def picks2 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 19338586875 then (3676070831,3800004373,2) else
  if u = 19407859425 then (8911712899,9192365618,2) else
  if u = 19784930625 then (2739163155,2830600223,10) else
  if u = 20394814725 then (13361260860,13776978737,2) else
  if u = 20534788125 then (15164084197,15684643051,2) else
  if u = 20608345575 then (18793759711,19397153366,2) else
  if u = 20771171775 then (44959557,46415314,790) else
  if u = 20917572525 then (14810085701,14987023718,2) else
  if u = 21070400625 then (13428846705,13898380336,2) else
  if u = 21730989375 then (3564998279,3689331707,10) else
  if u = 21808831725 then (3656983721,3776393872,10) else
  if u = 22373724375 then (12565907855,13013004307,2) else
  if u = 22400862075 then (16307263065,16838963933,2) else
  if u = 22790787975 then (15966358319,16176663251,2) else
  if u = 22802214375 then (37364237,38710391,790) else
  if u = 23677048125 then (1691587657,1752702224,10) else
  (0,0,0)

def picks3 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 24212660625 then (32593243,33787592,790) else
  if u = 24406909425 then (763876510,789737381,2) else
  if u = 24664003425 then (30221739,30651271,790) else
  if u = 25032504825 then (13161089353,13353731984,2) else
  if u = 25273887525 then (2974711099,3073258166,2) else
  if u = 25503843825 then (8238842412,8525385377,2) else
  if u = 25800216075 then (23095253211,23769356276,2) else
  if u = 26412956775 then (53734805,55611061,790) else
  if u = 27081401175 then (19005437351,19678134224,2) else
  if u = 27089970975 then (43907093,44595544,790) else
  if u = 27759843675 then (3744806333,3874461569,2) else
  if u = 28658958525 then (3572297790,3700697893,10) else
  if u = 29515938525 then (6971847,7089733,790) else
  if u = 30245799825 then (3382963092,3504326033,2) else
  if u = 30283649775 then (11533312239,11724427388,2) else
  if u = 32156865225 then (25027511961,25457367731,2) else
  (0,0,0)

def picks4 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 32431098825 then (14217205904,14747836403,2) else
  if u = 32731755975 then (51304853,53200003,790) else
  if u = 33262369425 then (8234314945,8382871517,2) else
  if u = 34030080675 then (4365638631,4442971522,10) else
  if u = 34437146175 then (2913925647,3024480236,2) else
  if u = 35258418675 then (3710505213,3826690631,2) else
  if u = 35319835575 then (31934025415,32529488129,2) else
  if u = 35511227775 then (34298168727,35035160933,2) else
  if u = 36241089075 then (13915707523,14183907119,2) else
  if u = 36600306525 then (23584128070,24436380737,2) else
  if u = 37377301725 then (4412580569,4497240763,10) else
  if u = 38429958825 then (36938451,37770943,790) else
  if u = 38482805925 then (15465138957,15772576403,2) else
  if u = 39649727025 then (6338773713,6459381458,2) else
  if u = 40189624425 then (15391899361,15997568504,2) else
  if u = 40200336675 then (12509356283,12980151608,2) else
  (0,0,0)

def picks5 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 40540272075 then (24397394837,25182017633,2) else
  if u = 40724522775 then (7516318763,7669798081,10) else
  if u = 41871447675 then (65528529,67086451,790) else
  if u = 43396157925 then (7298608609,7442498788,10) else
  if u = 43549700175 then (24954186415,25465771847,2) else
  if u = 43800366825 then (29946978414,31111651331,2) else
  if u = 45989950725 then (5471503,5609689,790) else
  if u = 47142588825 then (21565009065,22002647312,2) else
  if u = 47186151975 then (4976738391,5100732104,2) else
  if u = 47400396975 then (9042477,9403801,790) else
  if u = 47449673325 then (9320115045,9522696704,2) else
  if u = 47664632475 then (1834014911,1872877207,10) else
  if u = 49015804275 then (19385545195,19783927778,2) else
  if u = 50017756725 then (5621692285,5836866272,2) else
  if u = 50104883025 then (38839873521,39831231698,2) else
  if u = 51134687325 then (23624023893,24174483539,2) else
  (0,0,0)

def picks6 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 51411777525 then (11505090581,11806005878,2) else
  if u = 51779564775 then (37697554007,38518219958,2) else
  if u = 51933107025 then (5617413045,5743386604,10) else
  if u = 52209483075 then (41828688567,43232174846,2) else
  if u = 53023614075 then (5886994639,6040452826,10) else
  if u = 53837030925 then (15059625237,15391339127,2) else
  if u = 54113406975 then (9023739411,9238890163,10) else
  if u = 54591887475 then (51277334555,52649787386,2) else
  if u = 54937536075 then (11334240383,11785088198,2) else
  if u = 56416540725 then (25349975741,25933183631,2) else
  if u = 56468673675 then (43280693163,44476940477,2) else
  if u = 57460628025 then (10732854157,10995290641,10) else
  if u = 57510618525 then (49187647668,51112307621,2) else
  if u = 57771997425 then (1259847441,1294252657,10) else
  if u = 58596840675 then (44795855367,46324854434,2) else
  if u = 58658257575 then (51345002311,52539468014,2) else
  (0,0,0)

def picks7 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 59857315425 then (22281147479,23195472386,2) else
  if u = 59961581325 then (42947902533,44161201724,2) else
  if u = 61779807225 then (4807288393,4938965264,2) else
  if u = 63049565925 then (50969952493,52252542377,2) else
  if u = 63167400675 then (46994453045,48903932039,2) else
  if u = 63454488975 then (5928594851,6099308833,10) else
  if u = 64777094775 then (106342645,110820241,790) else
  if u = 65352699675 then (557611427,576932936,2) else
  if u = 66949539075 then (40920853931,41975522624,2) else
  if u = 67312327275 then (16017151299,16475792873,2) else
  if u = 67617269325 then (11024447017,11334063019,10) else
  if u = 68824182825 then (22784099239,23738555798,2) else
  if u = 69007005225 then (13429620109,13776850267,10) else
  if u = 70849512225 then (4471582821,4589259658,10) else
  if u = 72539905275 then (28531195171,29393118293,2) else
  if u = 73275479775 then (11402452059,11704225819,10) else
  (0,0,0)

def picks8 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 73454731425 then (15094094305,15526817996,2) else
  if u = 73672547175 then (7600937243,7823862433,10) else
  if u = 73933211925 then (63512025149,65425153607,2) else
  if u = 74480964975 then (69200669,72173653,790) else
  if u = 74964444525 then (20721955621,21269806778,2) else
  if u = 76373462475 then (37856974915,38952067724,2) else
  if u = 76765530825 then (14686760441,15138457861,10) else
  if u = 77543954325 then (729795029,749506262,50) else
  if u = 77943164175 then (40398040239,41476519832,2) else
  if u = 79601420475 then (62377032947,64064249861,2) else
  if u = 80032767075 then (48032458891,49469266772,2) else
  if u = 80919027225 then (13612386093,14031886462,10) else
  if u = 82764390825 then (5313580505,5458678334,2) else
  if u = 83212877025 then (37945368261,39090266543,2) else
  if u = 84238396425 then (7669678749,7881304972,10) else
  if u = 87585617475 then (6513659959,6695071948,10) else
  (0,0,0)

def picks9 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 87904842525 then (49941719189,51510039923,2) else
  if u = 89442407475 then (80245874171,82820581649,2) else
  if u = 91397750175 then (2540345831,2620779287,2) else
  if u = 97893658575 then (9968031467,10294801504,10) else
  if u = 106344909675 then (94824478499,97988618486,2) else
  if u = 110570535225 then (43298555809,44754611234,2) else
  if u = 165155162175 then (107384484827,110280275527,2) else
  if u = 181399932225 then (46433044913,47754160318,2) else
  if u = 195126609375 then (183469436335,186927367924,2) else
  if u = 197644702275 then (130594195539,134472405526,2) else
  if u = 213889472325 then (19073431041,19660025954,10) else
  if u = 214319390625 then (105628493497,107774990791,2) else
  if u = 215087101875 then (97696235809,98733543281,2) else
  if u = 233512171875 then (61910005435,63244534612,2) else
  if u = 252704953125 then (179041231,183088547,790) else
  if u = 257334787575 then (80046949559,82880278516,2) else
  (0,0,0)

def picks10 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 262623782475 then (16081383559,16614498163,2) else
  if u = 278868552525 then (212931643909,220121392456,2) else
  if u = 280379693925 then (233084557249,241626835762,2) else
  if u = 282645691875 then (74362338233,75391372559,2) else
  if u = 295113322575 then (3258105555,3369900842,10) else
  if u = 303424600275 then (16692344823,17321878073,10) else
  if u = 304034484375 then (33294461115,34200406267,2) else
  if u = 305123563125 then (6224909402,6333478397,2) else
  if u = 307958024475 then (73917449155,76737276508,2) else
  if u = 310283296875 then (80921185967,82942842781,2) else
  if u = 329476078125 then (310430284293,318375021022,2) else
  if u = 331261453125 then (151120625391,155420487769,2) else
  if u = 333269642925 then (56952442681,59185828292,10) else
  if u = 335135716875 then (207954526487,211887521498,2) else
  if u = 348668859375 then (27698826039,28422756479,10) else
  if u = 358488421875 then (38100889,39225239,790) else
  (0,0,0)

def picks11 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 359416816875 then (15360843731,15611689976,2) else
  if u = 363114685575 then (53692705379,55865785769,10) else
  if u = 363844546875 then (153250301851,157838741146,2) else
  if u = 365147870625 then (340875188961,347742398336,2) else
  if u = 372559319325 then (295839582005,307710605056,2) else
  if u = 393749578125 then (215073687,221740751,790) else
  if u = 395160024375 then (907072109,926296516,790) else
  if u = 400962493125 then (869222215,887200538,122) else
  if u = 406247203125 then (201564224541,207099104971,2) else
  if u = 429010734375 then (649663725,670613207,790) else
  if u = 440169328125 then (101255323873,104485713022,2) else
  if u = 440401426875 then (3845321209,3930532097,2) else
  if u = 441978984225 then (598533983014,610482774851,1) else
  if u = 444632765625 then (56788407405,58387176296,10) else
  if u = 445400476875 then (291355465319,296691921818,2) else
  if u = 467396296875 then (191538044595,197766314314,2) else
  (0,0,0)

def picks12 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 479840360625 then (409038787827,418608908954,2) else
  if u = 483464671875 then (405998269647,419556999373,2) else
  if u = 485196485625 then (443232609081,453678789968,2) else
  if u = 494623265625 then (82520417849,85248867098,10) else
  if u = 509870368125 then (64849418388,66353417987,2) else
  if u = 513369703125 then (408024893261,421902088051,2) else
  if u = 515208639375 then (279159973951,285909211316,2) else
  if u = 519279294375 then (112411605,115159849,790) else
  if u = 526760015625 then (221645324679,229324583461,2) else
  if u = 543274734375 then (22387282231,23160947207,10) else
  if u = 545220793125 then (34547466329,35401456312,10) else
  if u = 559343109375 then (211861099703,219331741807,2) else
  if u = 560021551875 then (253137113513,259382565683,2) else
  if u = 562027599225 then (64405644895,65852879339,1) else
  if u = 570055359375 then (862122949,892909016,790) else
  if u = 577262561175 then (6294151447,6460919117,50) else
  (0,0,0)

def picks13 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 591926203125 then (75979682409,78700531724,10) else
  if u = 605316515625 then (723553811,749837342,790) else
  if u = 610172735625 then (383388763621,393323222756,2) else
  if u = 631847188125 then (126508246479,129695155766,2) else
  if u = 634042485225 then (18607701569,19128353645,50) else
  if u = 635257254375 then (69184256215,70985907788,2) else
  if u = 637596095625 then (438212986385,449970182552,2) else
  if u = 645005401875 then (8531338701,8712896296,142) else
  if u = 660323919375 then (1382349013,1419625786,790) else
  if u = 677035029375 then (96742919087,99397601924,2) else
  if u = 690822409275 then (16004768267,16472499422,50) else
  if u = 693996091875 then (663547787193,681247417169,2) else
  if u = 695281561875 then (127867512823,131285902888,10) else
  if u = 696482048025 then (256690223584,262971006827,1) else
  if u = 716473963125 then (44370558795,45612255118,10) else
  if u = 738559766025 then (406451532446,416909049071,1) else
  (0,0,0)

def picks14 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 743236734375 then (442308249079,459441078316,2) else
  if u = 747602333325 then (12066643,12432044,3950) else
  if u = 756144995625 then (466027441722,479037381233,2) else
  if u = 810777470625 then (639851401509,658633554428,2) else
  if u = 818293899375 then (637646397,656120773,790) else
  if u = 834790764375 then (166267972263,171141441407,2) else
  if u = 860928654375 then (536407230155,552481291961,2) else
  if u = 881460466875 then (322970496265,330524629031,2) else
  if u = 911079838125 then (69231950017,71344326952,10) else
  if u = 915007663125 then (1572882673,1617201202,142) else
  if u = 915246189225 then (1391291624780,1429876183553,1) else
  if u = 917942105475 then (28734290395,29673249299,50) else
  if u = 974722029525 then (36916320437,38145320012,50) else
  if u = 1004740610625 then (462835989817,477352887704,2) else
  if u = 1005008416875 then (13730929437,14138241868,142) else
  if u = 1008608447025 then (55915949741,57450928889,1) else
  (0,0,0)

def picks15 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 1013506801875 then (767563837433,786162353333,2) else
  if u = 1031501953575 then (16364049487,16917787562,50) else
  if u = 1066889514375 then (539334797511,556581927548,2) else
  if u = 1095009170625 then (14817871823,15275891176,142) else
  if u = 1129038418125 then (8894843383,9184148386,10) else
  if u = 1161705781575 then (1073650520255,1102397381717,2) else
  if u = 1163841804225 then (1762861234766,1816203983267,1) else
  if u = 1185009924375 then (28956227,29881931,56090) else
  if u = 1250443918125 then (940081531765,968565204272,2) else
  if u = 1305237076875 then (323793077995,332086379996,2) else
  if u = 1325411100225 then (2484978961873,2561331473771,1) else
  if u = 1373438401875 then (1055738837077,1089300203123,2) else
  if u = 1378358181225 then (2250760783069,2317321565909,1) else
  if u = 1437765463125 then (1094085566129,1128161806196,2) else
  if u = 1455012185625 then (8058671085,8335634638,142) else
  if u = 1464921016875 then (500278178891,513379424084,2) else
  (0,0,0)

def picks16 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 1496432885625 then (63137299882,65223235961,2) else
  if u = 1539327591225 then (30215966637,31071300712,10) else
  if u = 1545012939375 then (10706115061,11080653481,142) else
  if u = 1573813180575 then (321748785539,325799005273,2) else
  if u = 1579185016875 then (1498257265563,1547156481164,2) else
  if u = 1584841799025 then (1320417479334,1360582844537,1) else
  if u = 1619427369375 then (3211487845,3320997766,790) else
  if u = 1633817491875 then (821725272463,843666841286,2) else
  if u = 1635013693125 then (669470667,693258092,710) else
  if u = 1685414115225 then (487183570843,503386933769,1) else
  if u = 1720604570625 then (700433342292,724168967573,2) else
  if u = 1728614477025 then (1272478427833,1290360353107,2) else
  if u = 1810099706175 then (1616295465319,1673193233411,2) else
  if u = 1811298764025 then (3048131354998,3148272842501,1) else
  if u = 1851615388125 then (808617378169,834927836852,2) else
  if u = 1862024124375 then (191025245,197701438,790) else
  (0,0,0)

def picks17 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 1972198187325 then (1744815379353,1808423225777,2) else
  if u = 1988410820625 then (1278541876188,1325213380343,2) else
  if u = 1991018182275 then (266271365959,274149782242,10) else
  if u = 2033741491875 then (1751553795583,1811161155218,2) else
  if u = 2041026536025 then (144083234173,148666439519,1) else
  if u = 2078143768125 then (589868750292,609403092233,2) else
  if u = 2082638628225 then (161452003472,166893293543,1) else
  if u = 2088617492025 then (3275533395075,3391087852667,1) else
  if u = 2111405304375 then (553706486303,574260167066,2) else
  if u = 2134296668475 then (4608125841,4781023627,790) else
  if u = 2150763539175 then (1192153939311,1209652955038,2) else
  if u = 2183697280575 then (277856521931,287651010094,10) else
  if u = 2195782126875 then (133562814085,137297385341,2) else
  if u = 2215867595625 then (155860553789,161359700876,2) else
  if u = 2282551351875 then (222289283561,229982894297,2) else
  if u = 2286282785625 then (434390798428,450617687249,2) else
  (0,0,0)

def picks18 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 2290727655225 then (3838153313080,3962462862251,1) else
  if u = 2303276699025 then (2223840934144,2302547717039,1) else
  if u = 2317741093125 then (39715871984,41051667707,2) else
  if u = 2362314051225 then (1742618141569,1770754800967,2) else
  if u = 2397993699375 then (5419385093,5616358756,790) else
  if u = 2401528741875 then (1437578508739,1478272635884,2) else
  if u = 2427702339375 then (730050509527,757772346338,2) else
  if u = 2452220537175 then (1102771521031,1125818784184,2) else
  if u = 2472956596575 then (190346665227,193299391609,2) else
  if u = 2486958935625 then (2375545951602,2460739808729,2) else
  if u = 2523410579925 then (6137864543,6326137246,790) else
  if u = 2545715626875 then (1313322632175,1359458253038,2) else
  if u = 2554834608225 then (2432585084070,2512628976929,1) else
  if u = 2573864563275 then (388294329223,395041294219,2) else
  if u = 2613277073475 then (319239629871,331371460387,10) else
  if u = 2620592111925 then (344462571861,358217792726,2) else
  (0,0,0)

def picks19 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 2648316843225 then (3100854704942,3213239509277,1) else
  if u = 2682110421225 then (5156377792378,5337353187191,1) else
  if u = 2691366519375 then (85446821,88602124,790) else
  if u = 2716198229025 then (2207503562321,2244989799706,2) else
  if u = 2824467653925 then (509039002757,527638971229,10) else
  if u = 2828066969925 then (105479627,109600580,3950) else
  if u = 2854291986225 then (1793323141446,1860420760577,1) else
  if u = 2944372010625 then (252075401667,261844738238,2) else
  if u = 2959439861475 then (396871668451,404099493742,2) else
  if u = 3010242350025 then (4905148187440,5080152382889,1) else
  if u = 3102284144475 then (193980739695,201359517106,10) else
  if u = 3184778467575 then (1550902974435,1577086846633,2) else
  if u = 3281876444025 then (1222712336406,1269502850711,1) else
  if u = 3351189700575 then (2505125146739,2562760313179,2) else
  if u = 3410614836225 then (34436977542,35733246449,1) else
  if u = 3498035366025 then (158953520721,161870935597,2) else
  (0,0,0)

def picks20 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 3574407281175 then (1397797300051,1422193116607,2) else
  if u = 3579721985475 then (4151181913,4307402362,790) else
  if u = 3651296240925 then (3005334599311,3078198662053,2) else
  if u = 3657917125575 then (1602328657,1667002934,3950) else
  if u = 3811292264475 then (1792801837699,1827916126204,2) else
  if u = 3853211441175 then (1060550107235,1085841704047,2) else
  if u = 3925988325225 then (2756002579065,2808159290788,2) else
  if u = 3931825787325 then (8287256871,8611567723,790) else
  if u = 3986514680175 then (2360894381327,2403302132128,2) else
  if u = 4010440133475 then (3493112085427,3582977489002,2) else
  if u = 4128879054375 then (1601896900543,1632456187102,2) else
  if u = 4133434617225 then (812150341696,844990573289,1) else
  if u = 4198275152325 then (1520766666031,1558917600679,2) else
  if u = 4226539781025 then (7168390037846,7452753895907,1) else
  if u = 4277569369275 then (1048487195979,1069622429266,2) else
  if u = 4283929589175 then (1724330253,1793978026,790) else
  (0,0,0)

def picks21 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 4378630878225 then (3574904150465,3644382560302,2) else
  if u = 4534998305625 then (3678330885897,3753924307468,2) else
  if u = 4551243075675 then (2900457201113,2953704580163,2) else
  if u = 4611220249275 then (1366831958371,1403147881636,2) else
  if u = 4671128864475 then (95734182023,98905472503,10) else
  if u = 4752639803025 then (780004063932,812211361127,1) else
  if u = 4770747076275 then (3128790519627,3193458634564,2) else
  if u = 4878165234375 then (1080383111415,1100732055424,2) else
  if u = 4941117556875 then (3877303429283,3961774545376,2) else
  if u = 4962329240175 then (3698055850299,3791355928639,2) else
  if u = 5064319858275 then (4783170414679,4893215558527,2) else
  if u = 5347236808125 then (814407189737,833004851864,10) else
  if u = 5357708389575 then (5074767529627,5172259848493,2) else
  if u = 5357984765625 then (2933865586593,2993448459541,2) else
  if u = 5377177546875 then (3306399999029,3340479775781,2) else
  if u = 5406716933325 then (3308300503649,3395871851098,2) else
  (0,0,0)

def picks22 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 5569425298575 then (10478702083,10749096931,2) else
  if u = 5592658740525 then (940339986009,972079181881,10) else
  if u = 5683893545475 then (2564891273731,2625371994058,2) else
  if u = 5837804296875 then (640430606707,654227659612,2) else
  if u = 5859730130175 then (4620086896463,4710430355932,2) else
  if u = 5884696100025 then (1600923349929,1634039182612,2) else
  if u = 5938525156275 then (1926622925335,1980481592557,2) else
  if u = 5980782840075 then (5810313733949,5935836076607,2) else
  if u = 6035474589525 then (5784440707757,5924360651071,2) else
  if u = 6068179802925 then (5382068679089,5527630083142,2) else
  if u = 6211546129575 then (2657638572643,2727582167899,2) else
  if u = 6317623828125 then (330194119,337654172,790) else
  if u = 6339211868475 then (5097408485307,5220219489682,2) else
  if u = 6411683810475 then (2444958207411,2498553295684,2) else
  if u = 6433369689375 then (4513437593231,4637292882316,2) else
  if u = 6436097028225 then (4543938496281,4639494155713,2) else
  (0,0,0)

def picks23 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 6456414595725 then (4129321484713,4233520403756,2) else
  if u = 6494928705225 then (11765978478585,12277101861437,1) else
  if u = 6565594561875 then (3699454015627,3792731682988,2) else
  if u = 6626485133325 then (631474870157,656797861141,10) else
  if u = 6665049947475 then (399821174835,411228562678,2) else
  if u = 6731328066525 then (3591156759077,3679865252209,2) else
  if u = 6767803991925 then (2724502593703,2799589784443,2) else
  if u = 6931209367575 then (1882890974431,1920846607474,2) else
  if u = 6971713813125 then (4280818970925,4391365399306,2) else
  if u = 7009492348125 then (6423064647157,6607309150912,2) else
  if u = 7012463926275 then (65774147755,67238600818,146) else
  if u = 7066142296875 then (1490537622261,1510699612559,2) else
  if u = 7091471769075 then (3371433038423,3461507239754,2) else
  if u = 7123444264575 then (1119593610547,1147857276698,10) else
  if u = 7184267705925 then (2560197719657,2636782857874,2) else
  if u = 7433489630475 then (5432771712003,5590573673512,2) else
  (0,0,0)

def picks24 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 7585615006875 then (154147909359,158732529593,10) else
  if u = 7600862109375 then (1375521735075,1412932437517,2) else
  if u = 7605259845075 then (2232583200227,2286421012148,2) else
  if u = 7612967666025 then (6431321596169,6570455565466,2) else
  if u = 7628089078125 then (1513753079205,1539681390272,2) else
  if u = 7698950611875 then (1405784586527,1448201043883,2) else
  if u = 7726528942425 then (6261169211871,6436227658478,2) else
  if u = 7757082421875 then (4448341303551,4559418342781,2) else
  if u = 8063197820325 then (310147488345,319604233246,2) else
  if u = 8281536328125 then (5203756987837,5351754659644,2) else
  if u = 8294725964475 then (3545898767431,3626994013837,2) else
  if u = 8331741073125 then (1399426604897,1443132372662,10) else
  if u = 8348057258175 then (3727691447707,3830489277769,2) else
  if u = 8361586115775 then (626705208859,644889379252,10) else
  if u = 8378392921875 then (6837722759667,6964902697748,2) else
  if u = 8484366354525 then (97403245057,100179326624,122) else
  (0,0,0)

def picks25 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 8519634652275 then (4731478613795,4851416682742,2) else
  if u = 8962210546875 then (12808188801,13185993989,790) else
  if u = 8985420421875 then (3365164878765,3419068150601,2) else
  if u = 8992835441325 then (4197502464667,4327655207809,2) else
  if u = 9046622362725 then (3800620550557,3899280115279,2) else
  if u = 9077867139375 then (201725051995,208276911659,10) else
  if u = 9095644475325 then (4874595960385,5015083500358,2) else
  if u = 9096113671875 then (6420364671503,6612514381771,2) else
  if u = 9128696765625 then (3743805377317,3818054115836,2) else
  if u = 9130277179575 then (3776153121271,3881594380156,2) else
  if u = 9313982983125 then (5074973474799,5238061935931,2) else
  if u = 9317931518475 then (644322142911,660877570783,2) else
  if u = 9318894192675 then (1195052234487,1230890202806,2) else
  if u = 9424674090675 then (524162801785,537851584889,2) else
  if u = 9573610073175 then (1499278049127,1539012093893,10) else
  if u = 9843739453125 then (22388909871,23082659501,790) else
  (0,0,0)

def picks26 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 9879000609375 then (18710404445,19101081391,790) else
  if u = 9894298416525 then (417790664469,428780389471,2) else
  if u = 9947913941925 then (11774728689,12118160866,146) else
  if u = 9990298030275 then (4310368568035,4441009433422,2) else
  if u = 10024062328125 then (21834969984,22279741163,122) else
  if u = 10153422030825 then (9397117640292,9690637337117,2) else
  if u = 10230112456875 then (4025271190043,4160636187154,2) else
  if u = 10266757635825 then (2977949001723,3071480274314,2) else
  if u = 10470665314575 then (1086094859139,1115254202402,10) else
  if u = 10725268359375 then (13916558517,14365144457,790) else
  if u = 10788856989525 then (8833958758869,9108068412776,2) else
  if u = 10799791340175 then (4794532671771,4931328165967,2) else
  if u = 10926397280475 then (42468262923,43770151144,146) else
  if u = 10987949868975 then (1389314393667,1434181698343,10) else
  if u = 11010035671875 then (2224220362921,2272809828347,2) else
  if u = 11021759158275 then (9315946671335,9560971377931,2) else
  (0,0,0)

def picks27 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 11049474605625 then (18485402861881,18709586513651,1) else
  if u = 11135011921875 then (1183297425587,1204600488068,2) else
  if u = 11703517456725 then (32890506107,33775657141,206) else
  if u = 11766936833325 then (1417929696579,1460150329669,2) else
  if u = 11850056037675 then (465533943179,480673315484,2) else
  if u = 11996009015625 then (8896034182808,9101374390829,2) else
  if u = 12085993343925 then (9885924905313,10204961473354,2) else
  if u = 12385275755175 then (1504557162827,1545866091674,10) else
  if u = 12746759203125 then (2405115335180,2460139214237,2) else
  if u = 12911255085825 then (9171297974184,9481012416263,2) else
  if u = 12924340456275 then (10274961147491,10596216066646,2) else
  if u = 12981982359375 then (9810164773,10046916724,790) else
  if u = 13218460991325 then (6384173203377,6592421749546,2) else
  if u = 13369886500725 then (5981669618315,6179325096518,2) else
  if u = 13648314303675 then (12978446458535,13356164935598,2) else
  if u = 13972454133975 then (2145012879875,2219728098832,10) else
  (0,0,0)

def picks28 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 14000538796875 then (11855470549301,12144239310683,2) else
  if u = 14050689980625 then (7279577743873,7385972608589,1) else
  if u = 14431564029375 then (234833078143,239203238501,50) else
  if u = 14462456730075 then (1722927116501,1754675580253,10) else
  if u = 14684957304075 then (4324379359025,4473733937987,2) else
  if u = 15254318390625 then (5258707167370,5393314658381,2) else
  if u = 15635518805925 then (11936627787807,12333292812247,2) else
  if u = 15796179703125 then (11674412594451,11964829645766,2) else
  if u = 15851062130625 then (538771455961,549591626984,50) else
  if u = 15907842054675 then (11095352815,11293863199,50) else
  if u = 16000028107425 then (1801427719006,1865900400359,2) else
  if u = 16125135046875 then (14676138177653,14983860302351,2) else
  if u = 16508097984375 then (1250244197,1283564161,790) else
  if u = 17270560231875 then (221523501699,226245831938,50) else
  if u = 17315098910775 then (2916804331499,3024300052381,10) else
  if u = 17349902296875 then (388395363273,398633013419,2) else
  (0,0,0)

def picks29 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 17412051200625 then (17086277689895,17369874069227,1) else
  if u = 18463994150625 then (29785721185677,30317357494871,1) else
  if u = 18651703479075 then (9831201823011,10138210174388,2) else
  if u = 18690058333125 then (96753975,98918053,19750) else
  if u = 18903624890625 then (5089955599952,5230442961233,2) else
  if u = 19361562151725 then (17133812210217,17751515368676,2) else
  if u = 20457347484375 then (758748941,780492148,790) else
  if u = 20516508384525 then (452632649723,464085682186,10) else
  if u = 20904475371075 then (19391970243,19801817932,50) else
  if u = 21265978101075 then (18010774369027,18687084965684,2) else
  if u = 22534525602675 then (1252198698841,1285740383869,10) else
  if u = 22875191578125 then (20608027294123,21182182750862,2) else
  if u = 22881154730625 then (1756312383184,1791153036803,1) else
  if u = 23170394050425 then (11716027937724,12170679434813,2) else
  if u = 24552542820825 then (4516436644931,4643027004418,10) else
  if u = 24822290130525 then (16955733555368,17404981862131,2) else
  (0,0,0)

def picks30 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 24974573334075 then (12733093400847,13009113053258,2) else
  if u = 25125210421875 then (7854617648691,8085131415308,2) else
  if u = 25215211175625 then (92935054109,94752695569,71) else
  if u = 26582467776075 then (848374527095,868434326659,50) else
  if u = 27263826864675 then (14005275188573,14397145137529,2) else
  if u = 27375229265625 then (14869995443630,15324916612631,2) else
  if u = 29042644539375 then (25970537515415,26461035850967,2) else
  if u = 29096045105625 then (22173937185600,22669397493917,1) else
  if u = 29705363598825 then (8793615694027,9050602022878,2) else
  if u = 32941819269675 then (310138320755,318091817662,50) else
  if u = 33135277505625 then (861786279064,881441133841,71) else
  if u = 35429045892525 then (11525902553021,11855259726296,2) else
  if u = 38483189780625 then (5061488626949,5164780581067,10) else
  if u = 38913870078675 then (24789059259057,25534297831139,2) else
  if u = 40384073544075 then (36028561528285,36900154574003,2) else
  if u = 45414591135525 then (34417005905959,35278895299051,2) else
  (0,0,0)

def picks31 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 57289034562525 then (44789079072295,46182321654986,2) else
  if u = 59679257476725 then (682412760513,701731143004,122) else
  if u = 62017562400075 then (30399970640575,31196288943098,2) else
  if u = 93898983064725 then (11288991999217,11421318762326,10) else
  if u = 113781076891875 then (90301517443991,91252823690738,2) else
  if u = 121452109118775 then (14143303776579,14326907404466,10) else
  if u = 133398218212425 then (14377599759517,14585311831694,10) else
  if u = 134429438671875 then (104769679342253,105848262307031,2) else
  if u = 149519571001875 then (100571509477039,101954864767082,2) else
  if u = 153928045375425 then (376670079307,381962369678,790) else
  if u = 169068508854975 then (335907572789,341119852172,790) else
  if u = 184208972334525 then (253618225639,257865303314,790) else
  if u = 189239332812975 then (32730817101755,33427857548813,10) else
  if u = 239841373026825 then (331950396275,339377274719,790) else
  if u = 261319704939675 then (35231775697,36063622568,790) else
  if u = 284938860732975 then (52849532405563,53719577191019,10) else
  (0,0,0)

def picks32 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 287023282474725 then (103646785071,106247420987,790) else
  if u = 312965633919825 then (12188841087221,12407423211716,10) else
  if u = 340992407106675 then (22608083815351,23041364067647,10) else
  if u = 341152183172025 then (33735127590253,34311305360153,10) else
  if u = 374708135615175 then (56520835337555,57569333320607,10) else
  if u = 404311388499675 then (1327697727743,1351102836026,10) else
  if u = 408264088058325 then (17488096147185,17834067705374,10) else
  if u = 443974503932775 then (22887969439667,23455722366752,10) else
  if u = 444079721794725 then (12992209627585,13240364992529,10) else
  if u = 483733414732725 then (59616768868129,61169542485434,10) else
  if u = 483848055089775 then (372065769083,379631205683,10) else
  if u = 531313750608075 then (91413181593711,93929793389696,10) else
  if u = 531562704012225 then (47956830443973,49176256665794,10) else
  if u = 542487897830925 then (86626328282777,88636439828747,10) else
  if u = 579165334222275 then (6003313414487,6163412890058,10) else
  if u = 629973558825075 then (69424039452359,71227743171818,10) else
  (0,0,0)

def picks33 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 636132416276925 then (120842991075497,124245153207677,10) else
  if u = 642921388269975 then (107435444101507,109987742959004,10) else
  if u = 682689721565025 then (115013772692261,117816138116528,10) else
  if u = 686389101406425 then (65350724632133,67129739585981,10) else
  if u = 769575855062475 then (112186647103183,115564895766929,10) else
  (0,0,0)

def coeff (u : ℕ) : ℕ × ℕ × ℕ :=
  if u ≤ 13405428675 then picks0 u else
  if u ≤ 19193614425 then picks1 u else
  if u ≤ 23677048125 then picks2 u else
  if u ≤ 32156865225 then picks3 u else
  if u ≤ 40200336675 then picks4 u else
  if u ≤ 51134687325 then picks5 u else
  if u ≤ 58658257575 then picks6 u else
  if u ≤ 73275479775 then picks7 u else
  if u ≤ 87585617475 then picks8 u else
  if u ≤ 257334787575 then picks9 u else
  if u ≤ 358488421875 then picks10 u else
  if u ≤ 467396296875 then picks11 u else
  if u ≤ 577262561175 then picks12 u else
  if u ≤ 738559766025 then picks13 u else
  if u ≤ 1008608447025 then picks14 u else
  if u ≤ 1464921016875 then picks15 u else
  if u ≤ 1862024124375 then picks16 u else
  if u ≤ 2286282785625 then picks17 u else
  if u ≤ 2620592111925 then picks18 u else
  if u ≤ 3498035366025 then picks19 u else
  if u ≤ 4283929589175 then picks20 u else
  if u ≤ 5406716933325 then picks21 u else
  if u ≤ 6436097028225 then picks22 u else
  if u ≤ 7433489630475 then picks23 u else
  if u ≤ 8484366354525 then picks24 u else
  if u ≤ 9843739453125 then picks25 u else
  if u ≤ 11021759158275 then picks26 u else
  if u ≤ 13972454133975 then picks27 u else
  if u ≤ 17349902296875 then picks28 u else
  if u ≤ 24822290130525 then picks29 u else
  if u ≤ 45414591135525 then picks30 u else
  if u ≤ 284938860732975 then picks31 u else
  if u ≤ 629973558825075 then picks32 u else
  if u ≤ 769575855062475 then picks33 u else
  (0,0,0)

set_option synthInstance.maxSize 32768 in
def checkRow (k p u s A g t j : ℕ) : Bool :=
  let r := (s*j-A*t)/g
  decide (g*r+A*t = s*j → s ∣ 2*u*r+t → (p+2)^k ≤ r → u*r < 10^21 →
    Nat.Coprime 1518 r →
    ∀ x : Fin 420, p+2 ≤ x.val → x.val ∣ r → x.val^k ≤ r →
      (x.val^2 ∣ r ∨ s*(x.val+1) ∣ 2*u*r+t) → False)

def cert (k p u s : ℕ) : Bool :=
  let A := (coeff u).1
  let B := (coeff u).2.1
  let g := (coeff u).2.2
  decide ((22 < g ∧ g ∣ 2*u ∧ g ∣ s) ∨
    (2*u*A = s*B+g ∧ 0 < g ∧ g*((10^21-1)/u)+A*22 < s*32 ∧ s*420^k ≤ 2*u*419^k ∧
    ∀ j : Fin 32, checkRow k p u s A g 2 j.val = true ∧ checkRow k p u s A g 7 j.val = true ∧
      checkRow k p u s A g 11 j.val = true ∧ checkRow k p u s A g 22 j.val = true))

set_option synthInstance.maxSize 32768 in
def verify (p u s : ℕ) : Bool :=
  decide (s*(p+2)^4 ≤ 2*u*(p+1)^4) || (cert 4 p u s || decide (s*160^4 ≤ 2*u*159^4 ∧
    ∀ x : Fin 160, p+2 ≤ x.val → x.val.Prime →
      ∀ e : Fin 8, 1 ≤ e.val →
        let v := u*x.val^e.val
        let b := s*geo x.val e.val
        v*(x.val+2)^3 < 10^21 → ¬3 ∣ b → cert 3 x.val v b = true))

def row (q p : ℕ) :=
  q+2 ≤ p → 9*5^2*23^2*q*p*(p+2)^4 < 10^21 → p.Prime →
    ∀ a : Fin 13, 2 ≤ a.val → ¬3 ∣ geo 5 a.val →
    ∀ b : Fin 7, 2 ≤ b.val → ¬3 ∣ geo 23 b.val →
    ∀ c : Fin 6, 1 ≤ c.val → ¬3 ∣ geo q c.val →
    start q p a.val b.val c.val 1 * (p+2)^4 < 10^21 →
    ∀ d : Fin 6, 1 ≤ d.val →
    let u := start q p a.val b.val c.val d.val
    let s := sig q p a.val b.val c.val d.val
    u * (p+2)^4 < 10^21 → ¬3 ∣ s → verify p u s = true

def tab (q lo len : ℕ) := ∀ j : Fin len, row q (lo+j.val)

end

lemma useBlock {q lo len p : ℕ} (t : tab q lo len)
    (h1 : lo ≤ p) (h2 : p < lo+len) : row q p := by
  have h := t ⟨p-lo, by omega⟩
  dsimp only at h
  rw [Nat.add_sub_of_le h1] at h
  exact h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block41_0 : tab 41 0 56 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block41_56 : tab 41 56 13 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block41_69 : tab 41 69 23 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block41_92 : tab 41 92 27 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block41_119 : tab 41 119 41 := by
  unfold tab row
  decide +kernel

lemma table41 {p : ℕ} (h : p < 160) : row 41 p := by
  by_cases h56 : p < 56
  · exact useBlock block41_0 (by omega) (by omega)
  by_cases h69 : p < 69
  · exact useBlock block41_56 (by omega) (by omega)
  by_cases h92 : p < 92
  · exact useBlock block41_69 (by omega) (by omega)
  by_cases h119 : p < 119
  · exact useBlock block41_92 (by omega) (by omega)
  exact useBlock block41_119 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_0 : tab 43 0 60 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_60 : tab 43 60 5 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_65 : tab 43 65 5 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_70 : tab 43 70 10 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_80 : tab 43 80 15 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_95 : tab 43 95 6 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_101 : tab 43 101 7 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_108 : tab 43 108 9 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_117 : tab 43 117 43 := by
  unfold tab row
  decide +kernel

lemma table43 {p : ℕ} (h : p < 160) : row 43 p := by
  by_cases h60 : p < 60
  · exact useBlock block43_0 (by omega) (by omega)
  by_cases h65 : p < 65
  · exact useBlock block43_60 (by omega) (by omega)
  by_cases h70 : p < 70
  · exact useBlock block43_65 (by omega) (by omega)
  by_cases h80 : p < 80
  · exact useBlock block43_70 (by omega) (by omega)
  by_cases h95 : p < 95
  · exact useBlock block43_80 (by omega) (by omega)
  by_cases h101 : p < 101
  · exact useBlock block43_95 (by omega) (by omega)
  by_cases h108 : p < 108
  · exact useBlock block43_101 (by omega) (by omega)
  by_cases h117 : p < 117
  · exact useBlock block43_108 (by omega) (by omega)
  exact useBlock block43_117 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block47_0 : tab 47 0 77 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block47_77 : tab 47 77 83 := by
  unfold tab row
  decide +kernel

lemma table47 {p : ℕ} (h : p < 160) : row 47 p := by
  by_cases h77 : p < 77
  · exact useBlock block47_0 (by omega) (by omega)
  exact useBlock block47_77 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block53_0 : tab 53 0 73 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block53_73 : tab 53 73 87 := by
  unfold tab row
  decide +kernel

lemma table53 {p : ℕ} (h : p < 160) : row 53 p := by
  by_cases h73 : p < 73
  · exact useBlock block53_0 (by omega) (by omega)
  exact useBlock block53_73 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block59_0 : tab 59 0 81 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block59_81 : tab 59 81 79 := by
  unfold tab row
  decide +kernel

lemma table59 {p : ℕ} (h : p < 160) : row 59 p := by
  by_cases h81 : p < 81
  · exact useBlock block59_0 (by omega) (by omega)
  exact useBlock block59_81 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block61_0 : tab 61 0 72 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block61_72 : tab 61 72 3 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block61_75 : tab 61 75 7 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block61_82 : tab 61 82 10 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block61_92 : tab 61 92 68 := by
  unfold tab row
  decide +kernel

lemma table61 {p : ℕ} (h : p < 160) : row 61 p := by
  by_cases h72 : p < 72
  · exact useBlock block61_0 (by omega) (by omega)
  by_cases h75 : p < 75
  · exact useBlock block61_72 (by omega) (by omega)
  by_cases h82 : p < 82
  · exact useBlock block61_75 (by omega) (by omega)
  by_cases h92 : p < 92
  · exact useBlock block61_82 (by omega) (by omega)
  exact useBlock block61_92 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block67_0 : tab 67 0 74 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block67_74 : tab 67 74 13 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block67_87 : tab 67 87 73 := by
  unfold tab row
  decide +kernel

lemma table67 {p : ℕ} (h : p < 160) : row 67 p := by
  by_cases h74 : p < 74
  · exact useBlock block67_0 (by omega) (by omega)
  by_cases h87 : p < 87
  · exact useBlock block67_74 (by omega) (by omega)
  exact useBlock block67_87 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block71_0 : tab 71 0 160 := by
  unfold tab row
  decide +kernel

lemma table71 {p : ℕ} (h : p < 160) : row 71 p := by
  exact useBlock block71_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block73_0 : tab 73 0 94 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block73_94 : tab 73 94 66 := by
  unfold tab row
  decide +kernel

lemma table73 {p : ℕ} (h : p < 160) : row 73 p := by
  by_cases h94 : p < 94
  · exact useBlock block73_0 (by omega) (by omega)
  exact useBlock block73_94 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block79_0 : tab 79 0 160 := by
  unfold tab row
  decide +kernel

lemma table79 {p : ℕ} (h : p < 160) : row 79 p := by
  exact useBlock block79_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block83_0 : tab 83 0 160 := by
  unfold tab row
  decide +kernel

lemma table83 {p : ℕ} (h : p < 160) : row 83 p := by
  exact useBlock block83_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block89_0 : tab 89 0 160 := by
  unfold tab row
  decide +kernel

lemma table89 {p : ℕ} (h : p < 160) : row 89 p := by
  exact useBlock block89_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block97_0 : tab 97 0 160 := by
  unfold tab row
  decide +kernel

lemma table97 {p : ℕ} (h : p < 160) : row 97 p := by
  exact useBlock block97_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block101_0 : tab 101 0 160 := by
  unfold tab row
  decide +kernel

lemma table101 {p : ℕ} (h : p < 160) : row 101 p := by
  exact useBlock block101_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block103_0 : tab 103 0 160 := by
  unfold tab row
  decide +kernel

lemma table103 {p : ℕ} (h : p < 160) : row 103 p := by
  exact useBlock block103_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block107_0 : tab 107 0 160 := by
  unfold tab row
  decide +kernel

lemma table107 {p : ℕ} (h : p < 160) : row 107 p := by
  exact useBlock block107_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block109_0 : tab 109 0 160 := by
  unfold tab row
  decide +kernel

lemma table109 {p : ℕ} (h : p < 160) : row 109 p := by
  exact useBlock block109_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block113_0 : tab 113 0 160 := by
  unfold tab row
  decide +kernel

lemma table113 {p : ℕ} (h : p < 160) : row 113 p := by
  exact useBlock block113_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block127_0 : tab 127 0 160 := by
  unfold tab row
  decide +kernel

lemma table127 {p : ℕ} (h : p < 160) : row 127 p := by
  exact useBlock block127_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block131_0 : tab 131 0 160 := by
  unfold tab row
  decide +kernel

lemma table131 {p : ℕ} (h : p < 160) : row 131 p := by
  exact useBlock block131_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block137_0 : tab 137 0 160 := by
  unfold tab row
  decide +kernel

lemma table137 {p : ℕ} (h : p < 160) : row 137 p := by
  exact useBlock block137_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block139_0 : tab 139 0 160 := by
  unfold tab row
  decide +kernel

lemma table139 {p : ℕ} (h : p < 160) : row 139 p := by
  exact useBlock block139_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block149_0 : tab 149 0 160 := by
  unfold tab row
  decide +kernel

lemma table149 {p : ℕ} (h : p < 160) : row 149 p := by
  exact useBlock block149_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block151_0 : tab 151 0 160 := by
  unfold tab row
  decide +kernel

lemma table151 {p : ℕ} (h : p < 160) : row 151 p := by
  exact useBlock block151_0 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block157_0 : tab 157 0 160 := by
  unfold tab row
  decide +kernel

lemma table157 {p : ℕ} (h : p < 160) : row 157 p := by
  exact useBlock block157_0 (by omega) (by omega)

lemma everyRow {q p : ℕ} (h1 : 41 ≤ q) (hq : q.Prime) (hp : q+2 ≤ p)
    (h : p < 160) : row q p := by
  have hqf : ∀ i : Fin 160, 41 ≤ i.val → i.val.Prime →
      i.val = 41 ∨ i.val = 43 ∨ i.val = 47 ∨ i.val = 53 ∨ i.val = 59 ∨ i.val = 61 ∨ i.val = 67 ∨ i.val = 71 ∨ i.val = 73 ∨ i.val = 79 ∨ i.val = 83 ∨ i.val = 89 ∨ i.val = 97 ∨ i.val = 101 ∨ i.val = 103 ∨ i.val = 107 ∨ i.val = 109 ∨ i.val = 113 ∨ i.val = 127 ∨ i.val = 131 ∨ i.val = 137 ∨ i.val = 139 ∨ i.val = 149 ∨ i.val = 151 ∨ i.val = 157 := by decide +kernel
  have hi := hqf ⟨q,by omega⟩ h1 hq
  change q = 41 ∨ q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 ∨ q = 61 ∨ q = 67 ∨ q = 71 ∨ q = 73 ∨ q = 79 ∨ q = 83 ∨ q = 89 ∨ q = 97 ∨ q = 101 ∨ q = 103 ∨ q = 107 ∨ q = 109 ∨ q = 113 ∨ q = 127 ∨ q = 131 ∨ q = 137 ∨ q = 139 ∨ q = 149 ∨ q = 151 ∨ q = 157 at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact table41 h
  · exact table43 h
  · exact table47 h
  · exact table53 h
  · exact table59 h
  · exact table61 h
  · exact table67 h
  · exact table71 h
  · exact table73 h
  · exact table79 h
  · exact table83 h
  · exact table89 h
  · exact table97 h
  · exact table101 h
  · exact table103 h
  · exact table107 h
  · exact table109 h
  · exact table113 h
  · exact table127 h
  · exact table131 h
  · exact table137 h
  · exact table139 h
  · exact table149 h
  · exact table151 h
  · exact table157 h

set_option synthInstance.maxSize 32768 in
lemma certified {k p u s t r x : ℕ} (h : cert k p u s = true)
    (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22) (hs : s ∣ 2*u*r+t) (hc : Nat.Coprime 1518 r) (hmin : (p+2)^k ≤ r) 
    (hx : p+2 ≤ x) (hxle : s*420^k ≤ 2*u*419^k → x < 420) (hxdiv : x ∣ r) (hx4 : x^k ≤ r)
    (hfactor : x^2 ∣ r ∨ s*(x+1) ∣ 2*u*r+t)
    (hn : 0 < u) (hl : u*r < 10^21) : False := by
  let A := (coeff u).1
  let B := (coeff u).2.1
  let g := (coeff u).2.2
  unfold cert at h
  rcases of_decide_eq_true h with ⟨hb,hdu,hds⟩|⟨he,hg,hlt,hcap,hr⟩
  · have hgt := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdu r)).mpr (dvd_trans hds hs)
    have := Nat.le_of_dvd (show 0 < t by omega) hgt
    omega
  change 2*u*A = s*B+g at he
  change 0 < g at hg
  change g*((10^21-1)/u)+A*22 < s*32 at hlt
  have hd : s ∣ g*r+A*t := by
    have h1 : s ∣ s*(B*r)+(g*r+A*t) := by
      rw [show s*(B*r)+(g*r+A*t) = (2*u*r+t)*A by
        calc
          _ = (s*B+g)*r + A*t := by ring
          _ = _ := by rw [← he]; ring]
      exact dvd_mul_of_dvd_left hs A
    exact (Nat.dvd_add_iff_right (dvd_mul_right s (B*r))).mpr h1
  obtain ⟨j,hj⟩ := hd
  have hj' : j < 32 := by
    have h1 : r ≤ (10^21-1)/u := (Nat.le_div_iff_mul_le hn).mpr (by rw [Nat.mul_comm]; omega)
    have h2 := Nat.add_le_add (Nat.mul_le_mul_left g h1)
      (Nat.mul_le_mul_left A (show t ≤ 22 by omega))
    exact Nat.lt_of_mul_lt_mul_left (show s*j < s*32 by omega)
  have hd' : checkRow k p u s A g t j = true := by
    obtain ⟨h2,h7,h11,h22⟩ := hr ⟨j,hj'⟩
    rcases ht with rfl|rfl|rfl|rfl
    · exact h2
    · exact h7
    · exact h11
    · exact h22
  unfold checkRow at hd'
  dsimp only at hd'
  rw [show (s*j-A*t)/g = r by rw [← hj, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hg]] at hd'
  exact of_decide_eq_true hd' hj hs hmin hl hc ⟨x,hxle hcap⟩ hx hxdiv hx4
    hfactor

lemma sigstart {q p : ℕ} (hq : 41 ≤ q) (hq' : q.Prime) (hp : p.Prime) (hl : q+2 ≤ p) (a b c d : ℕ) :
    (∑ i ∈ (start q p a b c d).divisors, i) = sig q p a b c d := by
  have h5 : Nat.Coprime 9 (5^a) := (by decide : Nat.Coprime 9 5).pow_right a
  have h23 : Nat.Coprime (9*5^a) (23^b) :=
    ((by decide : Nat.Coprime 9 23).mul_left
      ((by decide : Nat.Coprime 5 23).pow_left a)).pow_right b
  have hsep : Nat.Coprime (9*5^a*23^b) (q^c) :=
    (((((sep (by decide : Nat.Prime 3) hq' (by omega)).symm.pow_left 2) : Nat.Coprime 9 q).mul_left
      (((sep (by decide : Nat.Prime 5) hq' (by omega)).symm : Nat.Coprime 5 q).pow_left a)).mul_left
        (((sep (by decide : Nat.Prime 23) hq' (by omega)).symm : Nat.Coprime 23 q).pow_left b)).pow_right c
  have hp' : Nat.Coprime (9*5^a*23^b*q^c) (p^d) := by
    apply Nat.Coprime.pow_right
    exact ((((sep (by decide : Nat.Prime 3) hp (by omega)).pow_right 2).mul_right
      ((sep (by decide : Nat.Prime 5) hp (by omega)).pow_right a)).mul_right
        ((sep (by decide : Nat.Prime 23) hp (by omega)).pow_right b) |>.mul_right
          ((sep (hq' : Nat.Prime q) hp (by omega)).pow_right c)).symm
  unfold start sig
  rw [hp'.sum_divisors_mul, hsep.sum_divisors_mul, h23.sum_divisors_mul, h5.sum_divisors_mul,
    sigpow hp, sigpow (hq' : Nat.Prime q), sigpow (by decide : Nat.Prime 23),
    sigpow (by decide : Nat.Prime 5), show (∑ i ∈ (9:ℕ).divisors, i) = 13 by decide]

lemma finite {q p a b c d : ℕ} (hq : 41 ≤ q) (hq' : q.Prime) (hp : q+2 ≤ p) (hpr : p.Prime)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h5 : p < 160) (hl : start q p a b c d * (p+2)^4 < 10^21) (hs : ¬3 ∣ sig q p a b c d) :
    verify p (start q p a b c d) (sig q p a b c d) = true ∧
      9*5^2*23^2*41*p ≤ start q p a b c d := by
  have hq0 : 41 ≤ q := by omega
  have h0 : 43 ≤ p := by omega
  have hl0 : start q p a b c d * 45^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 45 ≤ p+2) 4)) hl
  have hbnd : ∀ i j k l : ℕ, i ≤ a → j ≤ b → k ≤ c → l ≤ d →
      9*5^i*23^j*41^k*43^l*45^4 < 10^21 := by
    intro i j k l hi hj hk hll
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 5) hi))
      (Nat.pow_le_pow_right (by decide : 0 < 23) hj))
      ((Nat.pow_le_pow_left hq0 _).trans (Nat.pow_le_pow_right (by omega) hk)))
      ((Nat.pow_le_pow_left h0 _).trans (Nat.pow_le_pow_right (by omega) hll)))) hl0
  have h1 : a < 13 := by
    by_contra! hn
    exact (by decide : ¬9*5^13*23^1*41^1*43^1*45^4 < 10^21)
      (hbnd _ _ _ _ hn hb hc hd)
  have h2 : b < 7 := by
    by_contra! hn
    exact (by decide : ¬9*5^2*23^7*41^1*43^1*45^4 < 10^21)
      (hbnd _ _ _ _ ha hn hc hd)
  have h3 : c < 6 := by
    by_contra! hn
    exact (by decide : ¬9*5^2*23^1*41^6*43^1*45^4 < 10^21)
      (hbnd _ _ _ _ ha hb hn hd)
  have h4 : d < 6 := by
    by_contra! hn
    exact (by decide : ¬9*5^2*23^1*41^1*43^6*45^4 < 10^21)
      (hbnd _ _ _ _ ha hb hc hn)
  have na : ¬3 ∣ geo 5 a := fun h => hs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have nb : ¬3 ∣ geo 23 b := fun h => hs (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have nc : ¬3 ∣ geo q c := fun h => hs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hbl : 2 ≤ b := by
    by_contra! hn
    rw [show b = 1 by omega] at nb
    exact nb (by decide)
  have hpre : start q p a b c 1 * (p+2)^4 < 10^21 := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hpr.pos hd))) hl
  have hbase : 9*5^2*23^2*41*p ≤ start q p a b c d := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 5) ha))
      (Nat.pow_le_pow_right (by decide : 0 < 23) hbl))
      (powlower hq0 hc))
      (Nat.le_self_pow (by omega) p)
  refine ⟨?_, hbase⟩
  have hlb : 9*5^2*23^2*q*p*(p+2)^4 < 10^21 := by
    apply lt_of_le_of_lt _ hl
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide : 0 < 5) ha))
        (Nat.pow_le_pow_right (by decide : 0 < 23) hbl))
        (powlower (le_refl _) hc)) (powlower (le_refl _) hd))
  have tt := everyRow hq hq' hp h5
  exact tt hp hlb hpr ⟨a,h1⟩ ha na ⟨b,h2⟩ hbl nb ⟨c,h3⟩ hc nc hpre
    ⟨d,h4⟩ hd hl hs

lemma geo_le {a x : ℕ} (hx : (a+1) ≤ x) (e : ℕ) : a*geo x e ≤ (a+1)*x^e := by
  induction e with
  | zero => simp [geo]
  | succ e ih =>
    rw [geo]
    have h0 : (a+1)*x^e ≤ x^(e+1) := by
      rw [pow_succ, Nat.mul_comm (x^e)]
      exact Nat.mul_le_mul_right _ hx
    rw [Nat.mul_add, Nat.add_mul, one_mul]
    rw [Nat.add_comm (a * geo x e)]
    exact Nat.add_le_add (le_refl _) (le_trans ih h0)

lemma ratio {a s u x y z w e f g h t : ℕ}
    (ha : 0 < a) (hb : s*(a+1)^4 ≤ 2*u*a^4)
    (hx : x ≤ y) (hy : y ≤ z) (hz : z ≤ w)
    (ht : 0 < t)
    (hs : s*geo x e*geo y f*geo z g*geo w h =
       2*u*(x^e*y^f*z^g*w^h)+t) : x < (a+1) := by
  by_contra! hh
  have hu := Nat.mul_le_mul hb (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (geo_le hh e) (geo_le (by omega : (a+1) ≤ y) f))
      (geo_le (by omega : (a+1) ≤ z) g)) (geo_le (by omega : (a+1) ≤ w) h))
  have hf : s*geo x e*geo y f*geo z g*geo w h ≤ 2*u*(x^e*y^f*z^g*w^h) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (a+1)^4*a^4 by positivity)
    convert hu using 1 <;> ring
  omega

lemma ratio3 {s u y z w f g h t : ℕ}
    (hb : s*420^3 ≤ 2*u*419^3)
    (hy : y ≤ z) (hz : z ≤ w) (ht : 0 < t)
    (hs : s*geo y f*geo z g*geo w h = 2*u*(y^f*z^g*w^h)+t) : y < 420 := by
  by_contra! hh
  have hu := Nat.mul_le_mul hb (Nat.mul_le_mul (Nat.mul_le_mul
    (geo_le (a := 419) hh f) (geo_le (a := 419) (by omega : 420 ≤ z) g))
    (geo_le (a := 419) (by omega : 420 ≤ w) h))
  have hf : s*geo y f*geo z g*geo w h ≤ 2*u*(y^f*z^g*w^h) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 420^3*419^3)
    convert hu using 1 <;> ring
  omega

lemma no_three {t n v : ℕ} (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22)
    (h3 : 3 ∣ n) (hd : v ∣ 2*n+t) : ¬3 ∣ v := by
  intro h
  have h1 := dvd_mul_of_dvd_right h3 2
  have h2 := (Nat.dvd_add_iff_right h1).mpr (dvd_trans h hd)
  omega

lemma factor {x e a b c : ℕ} (he : 0 < e) (h : a * geo x e ∣ c)
    (hd : x^e ∣ b) : x^2 ∣ b ∨ a*(x+1) ∣ c := by
  by_cases hi : e = 1
  · right
    simpa [hi, geo, Nat.add_comm] using h
  exact .inl (dvd_trans (pow_dvd_pow x (by omega : 2 ≤ e)) hd)

lemma freeSmall {x : ℕ} (hx : x.Prime) (h : 43 < x) : Nat.Coprime 1518 x := by
  have h2 := (sep (by decide : Nat.Prime 2) hx (by omega)).symm
  have h3 := (sep (by decide : Nat.Prime 3) hx (by omega)).symm
  have h11 := (sep (by decide : Nat.Prime 11) hx (by omega)).symm
  have h23 := (sep (by decide : Nat.Prime 23) hx (by omega)).symm
  exact ((h2.mul_left h3).mul_left h11).mul_left h23

set_option maxHeartbeats 1600000 in
lemma tail {p u s x y z w e f g h t : ℕ}
    (hp : 43 ≤ p) (hu : 9*5^2*23^2*41*p ≤ u) (h3 : 3 ∣ u)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (hx' : p+2 ≤ x) (hy' : x+2 ≤ y) (hz' : y+2 ≤ z) (hw' : z+2 ≤ w)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22)
    (hc : verify p u s = true)
    (hl : u*(x^e*(y^f*z^g*w^h)) < 10^21)
    (hs : s*geo x e*geo y f*geo z g*geo w h = 2*u*(x^e*(y^f*z^g*w^h))+t) :
    False := by
  let m := y^f*z^g*w^h
  let r := x^e*m
  have hmin : 9*5^2*23^2*41*43 ≤ u := (Nat.mul_le_mul_left _ hp).trans hu
  have hu0 : 0 < u := lt_of_lt_of_le (by decide) hmin
  have hxy : x ≤ y := by omega
  have hyz : y ≤ z := by omega
  have hzw : z ≤ w := by omega
  have ht0 : 0 < t := by omega
  have hfree : Nat.Coprime 1518 m :=
    (((freeSmall hy (by omega)).pow_right f).mul_right
      ((freeSmall hz (by omega)).pow_right g)).mul_right
      ((freeSmall hw (by omega)).pow_right h)
  have hm : y^3 ≤ m := by
    rw [show y^3 = y*y*y by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (powlower (le_refl _) hf)
      (powlower hyz hg)) (powlower (hyz.trans hzw) hh)
  have hr : x^4 ≤ r := by
    rw [show x^4 = x*x^3 by ring]
    exact Nat.mul_le_mul (powlower (le_refl _) he) ((Nat.pow_le_pow_left hxy 3).trans hm)
  have hrhs : s*geo x e*geo y f*geo z g*geo w h =
      2*u*(x^e*y^f*z^g*w^h)+t := by
    simpa only [Nat.mul_assoc] using hs
  have hxdiv : s * geo x e ∣ 2*u*r+t := by
    change s * geo x e ∣ 2*u*(x^e*(y^f*z^g*w^h))+t
    rw [← hs]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  unfold verify at hc
  rcases Bool.or_eq_true_iff.mp hc with hlow|hc'
  · have hlt := ratio (a := p+1) (by omega) (of_decide_eq_true hlow) hxy hyz hzw ht0 hrhs
    omega
  rcases Bool.or_eq_true_iff.mp hc' with h4|hnext
  · have hd : x^e ∣ r := dvd_mul_right _ _
    exact certified h4 ht (dvd_trans (dvd_mul_right _ _) hxdiv)
      (((freeSmall hx (by omega)).pow_right e).mul_right hfree)
      ((Nat.pow_le_pow_left hx' 4).trans hr) hx'
      (fun hb => ratio (a := 419) (by decide) hb hxy hyz hzw ht0 hrhs)
      (dvd_trans (dvd_pow_self _ he.ne') hd) hr (factor he hxdiv hd) hu0 hl
  obtain ⟨hb,htab⟩ := of_decide_eq_true hnext
  have hx160 : x < 160 := ratio (a := 159) (by decide) hb hxy hyz hzw ht0 hrhs
  have hel : e < 8 := by
    by_contra! hn
    have h45 : 45 ≤ x := by omega
    have h8 : 45^8 ≤ x^e := (Nat.pow_le_pow_left h45 _).trans
      (Nat.pow_le_pow_right hx.pos hn)
    have h9 : 45^3 ≤ m := (Nat.pow_le_pow_left (h45.trans hxy) _).trans hm
    exact (by decide +kernel : ¬9*5^2*23^2*41*43*(45^8*45^3) < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul hmin (Nat.mul_le_mul h8 h9)) hl)
  let v := u*x^e
  let b := s*geo x e
  have hvm : v*m < 10^21 := by
    change u*x^e*m < 10^21
    rw [Nat.mul_assoc]
    exact hl
  have hsig : b*geo y f*geo z g*geo w h = 2*v*m+t := by
    unfold v b m
    simpa only [Nat.mul_assoc] using hs
  have hydiv : b*geo y f ∣ 2*v*m+t := by
    rw [← hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hm0 : (x+2)^3 ≤ m := (Nat.pow_le_pow_left hy' _).trans hm
  have hbs : ¬3 ∣ b := by
    apply no_three ht (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 (x^e)) m)
    rw [← Nat.mul_assoc]
    exact dvd_trans (dvd_mul_right _ _) hydiv
  have hb3 : cert 3 x v b = true :=
    htab ⟨x,hx160⟩ hx' hx ⟨e,hel⟩ he (lt_of_le_of_lt (Nat.mul_le_mul_left v hm0) hvm) hbs
  have hd : y^f ∣ m := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hv0 : 0 < v := Nat.mul_pos hu0 (pow_pos hx.pos _)
  exact certified hb3 ht (dvd_trans (dvd_mul_right _ _) hydiv) hfree hm0 hy'
    (fun h => ratio3 h hyz hzw ht0 hsig)
    (dvd_trans (dvd_pow_self _ hf.ne') hd) hm (factor hf hydiv hd) hv0 hvm

set_option maxHeartbeats 1200000 in
lemma p_bound {q p a b c d : ℕ} (hq : 41 ≤ q) (hp : 160 ≤ p) :
    sig q p a b c d * 160^4 ≤ 2*start q p a b c d * 159^4 := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (geo_le (a := 4)
    (show 5 ≤ 5 from le_rfl) a) (geo_le (a := 22) (show 23 ≤ 23 from le_rfl) b))
      (geo_le (a := 40) hq c)) (geo_le (a := 159) hp d)
  have hc : 13*5*23*41*160^5 ≤ 2*9*4*22*40*159^5 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4*22*40*159)
  unfold start sig
  have h1 := Nat.mul_le_mul_left (13*160^4) h
  have h2 := Nat.mul_le_mul_right (5^a*23^b*q^c*p^d) hc
  ring_nf at h1 h2 ⊢
  exact le_trans h1 h2

set_option maxHeartbeats 2200000 in
lemma main {q p a b c d x y z w e f g h : ℕ} (hq : 41 ≤ q) (hq' : q.Prime) (hp : q+2 ≤ p) (hp' : p.Prime)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (hx' : p+2 ≤ x) (hy' : x+2 ≤ y) (hz' : y+2 ≤ z) (hw' : z+2 ≤ w)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hl : start q p a b c d*x^e*y^f*z^g*w^h < 10^21)
    (hn : (start q p a b c d*x^e*y^f*z^g*w^h).Weird) : False := by
  let u := start q p a b c d
  have hi := init ha hb
  have hi0 := Nat.le_of_dvd hi.pos hi.core
  let s := sig q p a b c d
  let r := x^e*(y^f*z^g*w^h)
  have hfree : ∀ v : ℕ, v.Prime → p < v → v.Coprime u := by
    intro v hv hvp
    exact ((hi.free v hv (by omega)).mul_right
      ((sep hq' hv (by omega)).pow_right c)).mul_right
      ((sep hp' hv hvp).pow_right d)
  have hfree0 : ∀ v : ℕ, v.Prime → x < v → v.Coprime (u*x^e) := by
    intro v hv hvx
    exact (hfree v hv (by omega)).mul_right ((sep hx hv hvx).pow_right e)
  have hfree1 : ∀ v : ℕ, v.Prime → y < v → v.Coprime (u*x^e*y^f) := by
    intro v hv hvy
    exact (hfree0 v hv (by omega)).mul_right ((sep hy hv hvy).pow_right f)
  have hfree2 : ∀ v : ℕ, v.Prime → z < v → v.Coprime (u*x^e*y^f*z^g) := by
    intro v hv hvz
    exact (hfree1 v hv (by omega)).mul_right ((sep hz hv hvz).pow_right g)
  have heq : (∑ i ∈ (u*x^e*y^f*z^g*w^h).divisors, i) =
      s*geo x e*geo y f*geo z g*geo w h := by
    rw [((hfree2 w hw (by omega)).symm.pow_right h).sum_divisors_mul,
      ((hfree1 z hz (by omega)).symm.pow_right g).sum_divisors_mul,
      ((hfree0 y hy (by omega)).symm.pow_right f).sum_divisors_mul,
      ((hfree x hx (by omega)).symm.pow_right e).sum_divisors_mul,
      sigpow hw,sigpow hz,sigpow hy,sigpow hx]
    unfold u
    rw [sigstart hq hq' hp' hp]
  have hp160 : p < 160 := by
    by_contra! hp0
    let n := u*x^e*y^f*z^g*w^h
    have hab : n < ∑ i ∈ n.properDivisors, i := hn.1
    have hgt : 2*n < ∑ i ∈ n.divisors, i := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    let t := (∑ i ∈ n.divisors, i) - 2*n - 1
    have he : (∑ i ∈ n.divisors, i) = 2*n+(t+1) := by unfold t; omega
    have hm : s*geo x e*geo y f*geo z g*geo w h =
        2*u*(x^e*y^f*z^g*w^h)+(t+1) := by
      rw [← heq]
      change (∑ i ∈ n.divisors, i) = _
      rw [he]
      unfold n
      ring
    have hx160 := ratio (a := 159) (by decide) (p_bound (a:=a) (b:=b) (c:=c) (d:=d) hq hp0)
      (by omega : x ≤ y) (by omega : y ≤ z) (by omega : z ≤ w) (by omega : 0 < t+1) hm
    omega
  have h41 := hi.step hq' (by omega) (by omega) (.inr ⟨hi0,hi.core,by omega⟩) c
  have h41' := Nat.mul_le_mul hi0 (powlower (by omega : 41 ≤ q) hc)
  have lim : 9*5^a*23^b*q^c*p^5 < 10^21 := by
    rw [show p^5 = p*p*p*p*p by ring, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
      ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (powlower (le_refl p) hd))
      (powlower (by omega : p ≤ x) he)) (powlower (by omega : p ≤ y) hf))
      (powlower (by omega : p ≤ z) hg)) (powlower (by omega : p ≤ w) hh)) hl
  have hu : Ready u p := h41.step hp' (by omega) (by omega)
    (.inl (limit (t := 2000) h41' lim (by decide +kernel) (by decide +kernel))) d
  have low0 : 5175*41*43 ≤ u := Nat.mul_le_mul h41' (powlower (by omega : 43 ≤ p) hd)
  have low1 : 5175*41*43*45 ≤ u*x^e :=
    Nat.mul_le_mul low0 (powlower (by omega : 45 ≤ x) he)
  have low2 : 5175*41*43*45*45 ≤ u*x^e*y^f :=
    Nat.mul_le_mul low1 (powlower (by omega : 45 ≤ y) hf)
  have low3 : 5175*41*43*45*45*45 ≤ u*x^e*y^f*z^g :=
    Nat.mul_le_mul low2 (powlower (by omega : 45 ≤ z) hg)
  have lim0 : u*x^4 < 10^21 := by
    simp only [pow_succ, pow_zero, one_mul, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (u)) (powlower (by omega : x ≤ x) he)) (powlower (by omega : x ≤ y) hf)) (powlower (by omega : x ≤ z) hg)) (powlower (by omega : x ≤ w) hh)) hl
  have rd0 := hu.step hx (by omega) (by omega)
    (.inl (limit (t := 4000) low0 lim0 (by decide +kernel) (by decide +kernel))) e
  have lim1 : u*x^e*y^3 < 10^21 := by
    simp only [pow_succ, pow_zero, one_mul, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (u*x^e)) (powlower (by omega : y ≤ y) hf)) (powlower (by omega : y ≤ z) hg)) (powlower (by omega : y ≤ w) hh)) hl
  have rd1 := rd0.step hy (by omega) (by omega)
    (.inl (limit (t := 20000) low1 lim1 (by decide +kernel) (by decide +kernel))) f
  have lim2 : u*x^e*y^f*z^2 < 10^21 := by
    simp only [pow_succ, pow_zero, one_mul, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (u*x^e*y^f)) (powlower (by omega : z ≤ z) hg)) (powlower (by omega : z ≤ w) hh)) hl
  have rd2 := rd1.step hz (by omega) (by omega)
    (.inl (limit (t := 250000) low2 lim2 (by decide +kernel) (by decide +kernel))) g
  have lim3 : u*x^e*y^f*z^g*w^1 < 10^21 := by
    rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul (le_refl (u*x^e*y^f*z^g)) (powlower (by omega : w ≤ w) hh)) hl
  have rd3 := rd2.step hw (by omega) (by omega)
    (.inl (limit (t := 1300000000) low3 lim3 (by decide +kernel) (by decide +kernel))) h
  have hn0 : Ready (u*x^e*y^f*z^g*w^h) w := rd3
  obtain ⟨t,ht,hσ⟩ := holes hn0.sums hn0.core hn0.pos hn
  have hmul : s*geo x e*geo y f*geo z g*geo w h = 2*u*r+t := by
    rw [heq] at hσ
    simpa only [r,Nat.mul_assoc] using hσ
  have h3 : 3 ∣ u := dvd_trans (by decide : 3 ∣ 5175) hu.core
  have hs : ¬3 ∣ s := by
    apply no_three ht (dvd_mul_of_dvd_left h3 r)
    rw [← Nat.mul_assoc, ← hmul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have hcap : u*(p+2)^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx' _)) lim0
  obtain ⟨hc0,hb0⟩ := finite hq hq' hp hp' ha hb hc hd hp160 hcap hs
  have htotal : u*r < 10^21 := by simpa only [u,r,Nat.mul_assoc] using hl
  exact tail (by omega : 43 ≤ p) hb0 h3 hx hy hz hw hx' hy' hz' hw' he hf hg hh ht hc0 htotal hmul

lemma family (cut : ℕ) (hcut : 39 ≤ cut) :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,2,true),(5,2,false),(23,1,false)] cut 6 (10^21) := by
  intro closes xs ys h hpair n hlt hn hdef
  dsimp only [n] at hlt hn
  clear hdef hpair n
  obtain ⟨hs,ht,hlen⟩ := h
  cases hs with
  | @cons u v us vs h0 hs =>
    rcases v with ⟨v0,e0⟩
    cases hs with
    | @cons u v us vs h1 hs =>
      rcases v with ⟨v1,a⟩
      cases hs with
      | @cons u v us vs h2 hs =>
        rcases v with ⟨v2,b⟩
        cases hs
        dsimp only at h0 h1 h2
        obtain ⟨_,rfl,_,h0⟩ := h0
        obtain ⟨_,rfl,ha,_⟩ := h1
        obtain ⟨_,rfl,hb,_⟩ := h2
        have h0' := h0 rfl
        subst e0
        rcases ys with _ | ⟨⟨q,c⟩,ys⟩
        · simp at hlen
        rcases ys with _ | ⟨⟨p,d⟩,ys⟩
        · simp at hlen
        rcases ys with _ | ⟨⟨x,e⟩,ys⟩
        · simp at hlen
        rcases ys with _ | ⟨⟨y,f⟩,ys⟩
        · simp at hlen
        rcases ys with _ | ⟨⟨z,g⟩,ys⟩
        · simp at hlen
        rcases ys with _ | ⟨⟨w,h⟩,ys⟩
        · simp at hlen
        have hy0 : ys = [] := by simpa using hlen
        subst ys
        dsimp only [List.foldr] at ht
        obtain ⟨hq0,_,hq',_,hc,hp,_,hp',_,hd,hx',_,hx,_,he,hy',_,hy,_,hf,hz',_,hz,_,hg,hw',_,hw,_,hh,_⟩ := ht
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, Nat.mul_one, ← Nat.mul_assoc] at hlt hn
        have hq : 41 ≤ q := by
          have hlo : 39 ≤ q := hcut.trans hq0
          by_contra! hh0
          interval_cases q <;> revert hq' <;> decide
        exact main hq hq' hp hp' ha hb hc hd hx hy hz hw hx' hy' hz' hw' he hf hg hh hlt hn


end WeirdPrefix

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  exact WeirdPrefix.family 55 (by decide)
