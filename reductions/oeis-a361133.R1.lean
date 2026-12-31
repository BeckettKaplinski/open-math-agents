import OMAStatements.S_oeis_a361133
import Mathlib

/-!
# A361133. Odd prime selectors and the remaining powers of two

Sequence by David James Sycamore. Statement by Alienchisel.
The introduction argument follows Tomer Haver, Zenodo 23437809.
See also Brean0, notes 783086, 784267 and 785309. The seven-position
pattern and the conditional results for bounded partners were explored by
survexman (819454), brennanmceachran (2538804 and 2538805), and
RoaringRagnar (2554161). All Lean below is new except the credited
prime counting lemma.

Through evenTest the results are unconditional, including prime order
and the occurrence of every positive integer with an odd prime factor. See unconditional
for the precise dichotomy.
Only coverage and main assume the two remaining estimates.
-/

namespace OMA.R_oeis_a361133_R1

open Finset OMA.S_oeis_a361133
open scoped Classical

/-- At all sufficiently large primes q just before a gap containing an
even integer R supported on 2 and 3, the first multiple is at most 3q. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ j < n+3, a j ≠ v) ∧
      AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))) →
    ∃ B : ℕ, ∀ i q R : ℕ, B < q → q.Prime → (∀ j < i, ¬ q ∣ a j) → q ∣ a i →
      q < R → R < 2*q → 2 ∣ R → (∀ p : ℕ, p.Prime → p ∣ R → p ≤ 3) →
      (∀ p : ℕ, q < p → p < R → ¬ p.Prime) → a i ≤ 3*q

/-- For arbitrarily large primes q followed by such a gap, all the
odd numbers 3m with q < m < R have occurred before the first multiple of q. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ j < n+3, a j ≠ v) ∧
      AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))) →
    ∀ B : ℕ, ∃ i q R : ℕ, B < q ∧ q.Prime ∧ (∀ j < i, ¬ q ∣ a j) ∧ q ∣ a i ∧
      q < R ∧ R < 2*q ∧ 2 ∣ R ∧ (∀ p : ℕ, p.Prime → p ∣ R → p ≤ 3) ∧
      (∀ p : ℕ, q < p → p < R → ¬ p.Prime) ∧
      ∀ m : ℕ, q < m → m < R → ¬ 2 ∣ m → ∃ j < i, a j = 3*m

/- Existence by well-founded recursion and the two comparison rules. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem construction :
    let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
    let Seq (a : ℕ → ℕ) : Prop :=
      a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
    (∃ a : ℕ → ℕ, Seq a) ∧
    (∀ {x z : ℕ} (_hx : 0 < x) (_hz : 0 < z)
        (_h : ∃ p, InPrimeDifference x z p), ∃ r, IsGreatest {q : ℕ | InPrimeDifference x z q} r) ∧
    (∀ {p y v : ℕ} (_hp : p.Prime) (_hy : p ∣ y) (_hv : p ∣ v) (_h : 0 < v), 1 < Nat.gcd v y) := by
  intro New Seq

  have largest {x z : ℕ} (hx : 0 < x) (hz : 0 < z)
      (h : ∃ p, InPrimeDifference x z p) :
      ∃ r, IsGreatest {q : ℕ | InPrimeDifference x z q} r := by
    let S := (range (x+z+1)).filter (InPrimeDifference x z)
    have hh (p : ℕ) (h : InPrimeDifference x z p) : p ∈ S := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_,h⟩
      rcases h.2 with h|h
      · have := Nat.le_of_dvd hx h.1;omega
      · have := Nat.le_of_dvd hz h.1;omega
    obtain ⟨p,hp⟩ := h
    have he : S.Nonempty := ⟨p,hh _ hp⟩
    exact ⟨S.max' he,(mem_filter.mp (S.max'_mem he)).2,fun q hq => le_max' _ _ (hh q hq)⟩

  have common {p y v : ℕ} (hp : p.Prime) (hy : p ∣ y) (hv : p ∣ v) (h : 0 < v) :
      1 < Nat.gcd v y :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ h) (Nat.dvd_gcd hv hy))

  have supply {x y z : ℕ} (hx : 0 < x) (hy : 1 < y) (hz : 0 < z) :
      ∃ p : ℕ, p.Prime ∧ ∀ v : ℕ, 0 < v → p ∣ v → AllowedByDivisibility x y z v := by
    by_cases h : ∃ p, InPrimeDifference x z p
    · obtain ⟨r,hr⟩ := largest hx hz h
      exact ⟨r,hr.1.1,fun _ _ hd => Or.inl ⟨r,hr,hd⟩⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hy.ne'
    exact ⟨p,hp,fun _ hv h' => Or.inr ⟨not_exists.mp h,common hp hd h' hv⟩⟩

  have can_choose (a : ℕ → ℕ) (n : ℕ) (hx : 0 < a n)
      (hy : 1 < a (n+1)) (hz : 0 < a (n+2)) :
      {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v}.Nonempty := by
    obtain ⟨p,hp,hc⟩ := supply hx hy hz
    let B := (range (n+3)).sup a
    have hb : B < p*(B+1) := (Nat.lt_succ_self B).trans_le (Nat.le_mul_of_pos_left _ hp.pos)
    have hv : 0 < p*(B+1) := Nat.zero_lt_of_lt hb
    refine ⟨_,hv,?_,hc _ hv (dvd_mul_right _ _)⟩
    intro k hk
    exact ((show a k ≤ B from le_sup (f:=a) (mem_range.mpr hk)).trans_lt hb).ne

  have existence : ∃ a : ℕ → ℕ, Seq a := by
    let F (i : ℕ) (u : ∀ j : ℕ, j < i → ℕ) : ℕ :=
      if h : i < 3 then i+1 else
        sInf {v : ℕ | 0 < v ∧ (∀ k, ∀ hk : k < i, u k hk ≠ v) ∧
          AllowedByDivisibility (u (i-3) (by omega)) (u (i-2) (by omega)) (u (i-1) (by omega)) v}
    let a := WellFounded.fix (C:=fun _ => ℕ) Nat.lt_wfRel.wf F
    have ha (i : ℕ) : a i = F i (fun j _ => a j) :=
      WellFounded.fix_eq (C:=fun _ => ℕ) Nat.lt_wfRel.wf F i
    have hs (i : ℕ) (hi : i < 3) : a i = i+1 := by rw [ha];simp [F,hi]
    have hstep (n : ℕ) : a (n+3) = sInf {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} := by
      rw [ha]
      simp [F,New,show ¬ n+3<3 by omega]
    have hstrong (i : ℕ) : 0 < a i ∧ (0 < i → 1 < a i) := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        by_cases h : i < 3
        · rw [hs i h];omega
        obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
        have hne := can_choose a n (ih n (by omega)).1
          ((ih (n+1) (by omega)).2 (by omega)) (ih (n+2) (by omega)).1
        have hh : 0 < a (n+3) ∧ New a (n+3) (a (n+3)) ∧
            AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) (a (n+3)) := by
          rw [hstep]
          exact Nat.sInf_mem hne
        have hw := hh.2.1 0 (by omega)
        rw [hs 0 (by decide)] at hw
        exact ⟨hh.1,fun _ => by have := hh.1;omega⟩
    refine ⟨a,hs 0 (by decide),hs 1 (by decide),hs 2 (by decide),?_⟩
    intro n
    rw [hstep]
    have hne := can_choose a n (hstrong n).1
      ((hstrong (n+1)).2 (by omega)) (hstrong (n+2)).1
    exact ⟨Nat.sInf_mem hne,fun _ h => Nat.sInf_le h⟩

  exact ⟨@existence, @largest, @common⟩

/- Each selection from the fourth on is the least unused multiple of a previously seen prime. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem greedyRules :
    let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
    let Seq (a : ℕ → ℕ) : Prop :=
      a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
    let Top (x z p : ℕ) : Prop := IsGreatest {q : ℕ | InPrimeDifference x z q} p
    let Trigger (a : ℕ → ℕ) (i p : ℕ) : Prop :=
      p.Prime ∧ p ∣ a i ∧ ∀ v : ℕ, 0 < v → p ∣ v → New a i v → a i ≤ v
    let Fresh (a : ℕ → ℕ) (i q : ℕ) : Prop :=
      q.Prime ∧ ∀ j < i, ¬ q ∣ a j
    (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), 0 < a i) ∧
    (∀ {a : ℕ → ℕ} (_h : Seq a), Function.Injective a) ∧
    (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : i<3), a i = i+1) ∧
    (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), New a i (a i)) ∧
    (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : 3 ≤ i), ∃ p : ℕ, Trigger a i p ∧ ∃ j < i, p ∣ a j) ∧
    (∀ {a : ℕ → ℕ} {n p : ℕ} (_h : Seq a) (_ht : Top (a n) (a (n+2)) p), Trigger a (n+3) p) ∧
    (∀ {a : ℕ → ℕ} {n v p : ℕ} (_h : Seq a)
        (_he : ∀ p, ¬ InPrimeDifference (a n) (a (n+2)) p)
        (_hp : p.Prime) (_hd : p ∣ a (n+1)) (_hv : 0 < v) (_hd' : p ∣ v)
        (_hnew : New a (n+3) v), a (n+3) ≤ v) ∧
    (∀ {a : ℕ → ℕ} {i v p : ℕ} (_ht : Trigger a i p) (_hv : 0 < v) (_hd : p ∣ v) (_hl : v < a i), ∃ j < i, a j = v) ∧
    (∀ {a : ℕ → ℕ} {i v q : ℕ} (_hf : Fresh a i q) (_hd : q ∣ v), New a i v) ∧
    (∀ {a : ℕ → ℕ} {i p q : ℕ} (_ht : Trigger a i p) (_hf : Fresh a i q), a i ≤ p*q) ∧
    (∀ {a : ℕ → ℕ} {i v p : ℕ} (_h : Seq a) (_ht : Trigger a i p)
        (_hv : 0 < v) (_hd : p ∣ v) (_hl : v ≤ a i), ∃ j, a j = v) ∧
    (∀ {a : ℕ → ℕ} (_h : Seq a) (B : ℕ), ∃ H, ∀ i ≥ H, B < a i) := by
  intro New Seq Top Trigger Fresh

  obtain ⟨_, _, common⟩ :
      (∃ a : ℕ → ℕ, Seq a) ∧
      (∀ {x z : ℕ} (_hx : 0 < x) (_hz : 0 < z)
          (_h : ∃ p, InPrimeDifference x z p), ∃ r, IsGreatest {q : ℕ | InPrimeDifference x z q} r) ∧
      (∀ {p y v : ℕ} (_hp : p.Prime) (_hy : p ∣ y) (_hv : p ∣ v) (_h : 0 < v), 1 < Nat.gcd v y) := construction

  have seed {a : ℕ → ℕ} {i : ℕ} (h : Seq a) (hi : i<3) : a i = i+1 := by
    interval_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1

  have pos {a : ℕ → ℕ} (h : Seq a) (i : ℕ) : 0 < a i := by
    by_cases hi : i < 3
    · rw [seed h hi];omega
    obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
    exact (h.2.2.2 n).1.1

  have unused {a : ℕ → ℕ} (h : Seq a) (i : ℕ) : New a i (a i) := by
    by_cases hi : i < 3
    · intro k hk
      rw [seed h hi,seed h (show k < 3 by omega)]
      omega
    obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
    exact (h.2.2.2 n).1.2.1

  have inject {a : ℕ → ℕ} (h : Seq a) : Function.Injective a := by
    intro i j he
    rcases lt_trichotomy i j with hl|hl|hl
    · exact False.elim (unused h j i hl he)
    · exact hl
    · exact False.elim (unused h i j hl he.symm)

  have via {a : ℕ → ℕ} {i : ℕ} (h : Seq a) (hi : 3 ≤ i) :
      ∃ p : ℕ, Trigger a i p ∧ ∃ j < i, p ∣ a j := by
    obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
    have H := h.2.2.2 n
    rcases H.1.2.2 with ⟨r,hr,hd⟩|⟨he,hg⟩
    · refine ⟨r,⟨hr.1.1,hd,fun v hv hd' ho =>
        H.2 ⟨hv,ho,Or.inl ⟨r,hr,hd'⟩⟩⟩,?_⟩
      rcases hr.1.2 with hm|hm
      · exact ⟨n,by omega,hm.1⟩
      · exact ⟨n+2,by omega,hm.1⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hg.ne'
    obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
    refine ⟨p,⟨hp,ha,?_⟩,n+1,by omega,hb⟩
    intro v hv hd' hnew
    exact H.2 ⟨hv,hnew,Or.inr ⟨he,common hp hb hd' hv⟩⟩

  have forced {a : ℕ → ℕ} {n p : ℕ} (h : Seq a) (ht : Top (a n) (a (n+2)) p) : Trigger a (n+3) p := by
    have H := h.2.2.2 n
    refine ⟨ht.1.1,?_,fun v hv hd' ho => H.2 ⟨hv,ho,Or.inl ⟨p,ht,hd'⟩⟩⟩
    rcases H.1.2.2 with ⟨r,hr,hd⟩|⟨he,_⟩
    · rwa [show p = r from ht.unique hr]
    exact False.elim (he p ht.1)

  have alt {a : ℕ → ℕ} {n v p : ℕ} (h : Seq a)
      (he : ∀ p, ¬ InPrimeDifference (a n) (a (n+2)) p)
      (hp : p.Prime) (hd : p ∣ a (n+1)) (hv : 0 < v) (hd' : p ∣ v)
      (hnew : New a (n+3) v) : a (n+3) ≤ v :=
    (h.2.2.2 n).2 ⟨hv,hnew,Or.inr ⟨he,common hp hd hd' hv⟩⟩

  have exhaust {a : ℕ → ℕ} {i v p : ℕ} (ht : Trigger a i p) (hv : 0 < v) (hd : p ∣ v) (hl : v < a i) :
      ∃ j < i, a j = v := by
    by_contra! ho
    exact hl.not_ge (ht.2.2 v hv hd ho)

  have fresh_multiple {a : ℕ → ℕ} {i v q : ℕ} (hf : Fresh a i q) (hd : q ∣ v) : New a i v := by
    intro j hj h
    exact hf.2 j hj (h.symm ▸ hd)

  have via_fresh {a : ℕ → ℕ} {i p q : ℕ} (ht : Trigger a i p) (hf : Fresh a i q) : a i ≤ p*q :=
    ht.2.2 _ (Nat.mul_pos ht.1.pos hf.1.pos) (dvd_mul_right _ _) (fresh_multiple hf (dvd_mul_left _ _))

  have occur_of_large {a : ℕ → ℕ} {i v p : ℕ} (_h : Seq a) (ht : Trigger a i p)
      (hv : 0 < v) (hd : p ∣ v) (hl : v ≤ a i) : ∃ j, a j = v := by
    rcases hl.eq_or_lt with eq|lt
    · exact ⟨i,eq.symm⟩
    obtain ⟨j,_,hj⟩ := exhaust ht hv hd lt
    exact ⟨j,hj⟩

  have eventually_large {a : ℕ → ℕ} (h : Seq a) (B : ℕ) :
      ∃ H, ∀ i ≥ H, B < a i := by
    classical
    have hc (v : ℕ) : ∃ j, ∀ i ≥ j, a i ≠ v := by
      by_cases hu : ∃ i, a i = v
      · obtain ⟨k,rfl⟩ := hu
        exact ⟨k+1,fun i hi e => by have := inject h e;omega⟩
      exact ⟨0,fun i _ => not_exists.mp hu i⟩
    choose f hf using hc
    refine ⟨(range (B+1)).sup f,?_⟩
    intro i hi
    by_contra! he
    exact hf (a i) i ((le_sup (f:=f) (mem_range.mpr (Nat.lt_succ_of_le he))).trans hi) rfl

  exact ⟨@pos, @inject, @seed, @unused, @via, @forced, @alt, @exhaust, @fresh_multiple, @via_fresh, @occur_of_large, @eventually_large⟩

/- All primes enter, in order. There are arbitrarily late stretches of any fixed length without a new prime. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem firstMultiples :
    let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
    let Seq (a : ℕ → ℕ) : Prop :=
      a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
    let Trigger (a : ℕ → ℕ) (i p : ℕ) : Prop :=
      p.Prime ∧ p ∣ a i ∧ ∀ v : ℕ, 0 < v → p ∣ v → New a i v → a i ≤ v
    let Fresh (a : ℕ → ℕ) (i q : ℕ) : Prop :=
      q.Prime ∧ ∀ j < i, ¬ q ∣ a j
    let Starts (a : ℕ → ℕ) (i q : ℕ) : Prop := Fresh a i q ∧ q ∣ a i
    let Epoch (a : ℕ → ℕ) (i q L : ℕ) : Prop :=
      Starts a i q ∧ ∀ j < i+L, ∀ p : ℕ, p.Prime → p ∣ a j → p ≤ q
    (∀ {P : ℕ → Prop} (_h : ∃ i, P i), ∃ i, P i ∧ ∀ j < i, ¬ P j) ∧
    (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), 3 ≤ i) ∧
    (∀ {a : ℕ → ℕ} {i j p q : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hj : j < i)
        (_hp : p.Prime) (_hd : p ∣ a j), p < q) ∧
    (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), ∃ r, Trigger a i r ∧ r < q ∧ a i = r*q) ∧
    (∀ {a : ℕ → ℕ} {p : ℕ} (_h : Seq a) (_hp : p.Prime), ∃ i, Starts a i p) ∧
    (∀ {a : ℕ → ℕ} {i j p q : ℕ} (_h : Seq a) (_hp : Starts a i p) (_hq : Starts a j q) (_hlt : p < q), i < j) ∧
    (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), q ≤ i+1) ∧
    (∀ {a : ℕ → ℕ} (_h : Seq a) (L B : ℕ), ∃ i q, B ≤ i ∧ B ≤ q ∧ Epoch a i q L) := by
  intro New Seq Trigger Fresh Starts Epoch

  let Top (x z p : ℕ) : Prop := IsGreatest {q : ℕ | InPrimeDifference x z q} p

  obtain ⟨pos, _, seed, _, via, _, _, exhaust, _, via_fresh, _, eventually_large⟩ :
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), 0 < a i) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a), Function.Injective a) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : i<3), a i = i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), New a i (a i)) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : 3 ≤ i), ∃ p : ℕ, Trigger a i p ∧ ∃ j < i, p ∣ a j) ∧
      (∀ {a : ℕ → ℕ} {n p : ℕ} (_h : Seq a) (_ht : Top (a n) (a (n+2)) p), Trigger a (n+3) p) ∧
      (∀ {a : ℕ → ℕ} {n v p : ℕ} (_h : Seq a)
          (_he : ∀ p, ¬ InPrimeDifference (a n) (a (n+2)) p)
          (_hp : p.Prime) (_hd : p ∣ a (n+1)) (_hv : 0 < v) (_hd' : p ∣ v)
          (_hnew : New a (n+3) v), a (n+3) ≤ v) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_ht : Trigger a i p) (_hv : 0 < v) (_hd : p ∣ v) (_hl : v < a i), ∃ j < i, a j = v) ∧
      (∀ {a : ℕ → ℕ} {i v q : ℕ} (_hf : Fresh a i q) (_hd : q ∣ v), New a i v) ∧
      (∀ {a : ℕ → ℕ} {i p q : ℕ} (_ht : Trigger a i p) (_hf : Fresh a i q), a i ≤ p*q) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_h : Seq a) (_ht : Trigger a i p)
          (_hv : 0 < v) (_hd : p ∣ v) (_hl : v ≤ a i), ∃ j, a j = v) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (B : ℕ), ∃ H, ∀ i ≥ H, B < a i) := greedyRules

  have first_index {P : ℕ → Prop} (h : ∃ i, P i) :
      ∃ i, P i ∧ ∀ j < i, ¬ P j :=
    ⟨Nat.find h,Nat.find_spec h,fun _ hj => Nat.find_min h hj⟩

  have first_dvd {a : ℕ → ℕ} {j p : ℕ} (hp : p.Prime) (hd : p ∣ a j) :
      ∃ i ≤ j, Starts a i p := by
    obtain ⟨i,hi,he⟩ := first_index (P:=fun n => p ∣ a n) ⟨j,hd⟩
    exact ⟨i,le_of_not_gt (fun hl => he _ hl hd),⟨hp,he⟩,hi⟩

  have late {a : ℕ → ℕ} {i q : ℕ} (h : Seq a) (hs : Starts a i q) (hq : 3 < q) : 3 ≤ i := by
    by_contra! he
    have hv := Nat.le_of_dvd (pos h i) hs.2
    rw [seed h he] at hv
    omega

  have debut_aux {a : ℕ → ℕ} {i q : ℕ} (h : Seq a) (hs : Starts a i q) (hq : 3 < q) :
      ∃ r, Trigger a i r ∧ (∃ j < i, r ∣ a j) ∧ a i = r*q := by
    obtain ⟨r,ht,j,hj,hd⟩ := via h (late h hs hq)
    have he : r ≠ q := by
      rintro rfl
      exact hs.1.2 _ hj hd
    have hc := (Nat.coprime_primes ht.1 hs.1.1).mpr he
    exact ⟨r,ht,⟨j,hj,hd⟩,le_antisymm (via_fresh ht hs.1)
      (Nat.le_of_dvd (pos h i) (hc.mul_dvd_of_dvd_of_dvd ht.2.1 hs.2))⟩

  have before_bound {a : ℕ → ℕ} {i j p q : ℕ} (h : Seq a) (hf : Fresh a i q) (hj : j < i)
      (hp : p.Prime) (hd : p ∣ a j) : p < q := by
    have hne : p ≠ q := by rintro rfl;exact hf.2 _ hj hd
    by_contra! hle
    have hlt := lt_of_le_of_ne hle (Ne.symm hne)
    have hq := hf.1.two_le
    by_cases he : q = 2
    · subst q
      by_cases hj1 : 1 < i
      · exact hf.2 1 hj1 (h.2.1.symm ▸ dvd_refl 2)
      have h0 : j=0 := by omega
      rw [h0,h.1] at hd
      exact hp.not_dvd_one hd
    obtain ⟨k,hk,hs⟩ := first_dvd hp hd
    obtain ⟨r,ht,_,hv⟩ := debut_aux h hs (by omega)
    have hm : Fresh a k q := ⟨hf.1,fun n hn => hf.2 _ (by omega)⟩
    have := via_fresh ht hm
    rw [hv] at this
    exact hlt.not_ge (Nat.le_of_mul_le_mul_left this ht.1.pos)

  have debut {a : ℕ → ℕ} {i q : ℕ} (h : Seq a) (hs : Starts a i q) (hq : 3 < q) :
      ∃ r, Trigger a i r ∧ r < q ∧ a i = r*q := by
    obtain ⟨r,ht,⟨j,hj,hd⟩,hv⟩ := debut_aux h hs hq
    exact ⟨r,ht,before_bound h hs.1 hj ht.1 hd,hv⟩

  have starts_all {a : ℕ → ℕ} {p : ℕ} (h : Seq a) (hp : p.Prime) : ∃ i, Starts a i p := by
    by_contra hn
    have hf (i : ℕ) : Fresh a i p := by
      refine ⟨hp,?_⟩
      intro j _ hd
      obtain ⟨k,_,hk⟩ := first_dvd hp hd
      exact hn ⟨k,hk⟩
    obtain ⟨N,hN⟩ := eventually_large h (p*p)
    obtain ⟨r,ht,j,hj,hd⟩ := via h (show 3 ≤ N+3 by omega)
    have hl := before_bound h (hf _) hj ht.1 hd
    exact (hN (N+3) (by omega)).not_ge ((via_fresh ht (hf _)).trans (Nat.mul_le_mul_right p hl.le))

  have begins_later {a : ℕ → ℕ} {i j p q : ℕ} (h : Seq a) (hp : Starts a i p) (hq : Starts a j q) (hlt : p < q) :
      i < j := by
    by_contra! hl
    rcases hl.eq_or_lt with he|he
    · subst j
      by_cases hh : 3 < q
      · obtain ⟨r,ht,⟨k,hk,hr⟩,hv⟩ := debut_aux h hq hh
        have hd := hp.2
        rw [hv,hp.1.1.dvd_mul] at hd
        rcases hd with hd|hd
        · exact hp.1.2 k hk (dvd_trans hd hr)
        exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp.1.1 hq.1.1).mp hd)
      have h2 := hp.1.1.two_le
      have h3 : q = 3 := by omega
      have hu : p = 2 := by omega
      subst q p
      by_cases hi : 1 < i
      · exact hp.1.2 1 hi (by rw [h.2.1])
      have := Nat.le_of_dvd (pos h i) hq.2
      rw [seed h (show i < 3 by omega)] at this
      omega
    exact hlt.not_gt (before_bound h hp.1 he hq.1.1 hq.2)

  have cofactor_full {a : ℕ → ℕ} {i q : ℕ} (h : Seq a) (hs : Starts a i q) (hq : 3 < q) : q ≤ i+1 := by
    obtain ⟨r,ht,_,he⟩ := debut h hs hq
    have hsub : (Ico 1 q).image (fun k => r*k) ⊆ (range i).image a := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      obtain ⟨k1,kq⟩ := mem_Ico.mp hk
      obtain ⟨j,hj,hj'⟩ := exhaust ht (Nat.mul_pos ht.1.pos k1) (dvd_mul_right _ _)
        ((Nat.mul_lt_mul_of_pos_left kq ht.1.pos).trans_eq he.symm)
      exact mem_image.mpr ⟨j,mem_range.mpr hj,hj'⟩
    have hh := (card_le_card hsub).trans card_image_le
    rw [card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left ht.1.pos he),
        Nat.card_Ico,card_range] at hh
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/627f1791171ef0cbdc3d7bb45334ab3aac012cad/proofs/Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R4.H1.R1.H1.lean#L6-L30 (via LTS Wiki)

  have oma_pi_sublinear (K : ℕ) :
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → K * Nat.primeCounting X ≤ X := by
    have h1 := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (K : ℝ) * (Real.log 4 + 1) ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) < x := Filter.eventually_gt_atTop 1
    obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
    refine ⟨⌈x₀⌉₊, fun X hX => ?_⟩
    have hxX : x₀ ≤ (X : ℝ) := Nat.ceil_le.mp hX
    obtain ⟨hpi, hlog, hgt⟩ := hx₀ X hxX
    rw [Nat.floor_natCast] at hpi
    have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos hgt
    have hlogne : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogpos
    have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hreal : (K : ℝ) * (Nat.primeCounting X : ℝ) ≤ (X : ℝ) := by
      calc (K : ℝ) * (Nat.primeCounting X : ℝ)
          ≤ (K : ℝ) * ((Real.log 4 + 1) * X / Real.log X) :=
            mul_le_mul_of_nonneg_left hpi hK0
        _ = ((K : ℝ) * (Real.log 4 + 1)) * X / Real.log X := by ring
        _ ≤ Real.log X * X / Real.log X := by
            apply div_le_div_of_nonneg_right _ hlogpos.le
            exact mul_le_mul_of_nonneg_right hlog hX0
        _ = X := by field_simp
    exact_mod_cast hreal

  have prime_count_step {p q : ℕ} (hp : p < q) (hq : q.Prime) :
      Nat.primeCounting p < Nat.primeCounting q := by
    rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting]
    refine card_lt_card ⟨Nat.primesLE_mono hp.le,?_⟩
    exact fun h => hp.not_ge (Nat.mem_primesLE.mp (h (Nat.mem_primesLE.mpr ⟨le_rfl,hq⟩))).1

  have long_epochs {a : ℕ → ℕ} (h : Seq a) (L B : ℕ) :
      ∃ i q, B ≤ i ∧ B ≤ q ∧ Epoch a i q L := by
    by_contra! hb
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (B+4)
    obtain ⟨j,hj⟩ := starts_all h hpr
    have hjb := cofactor_full h hj (by omega)
    have H (k : ℕ) : ∃ i q, j ≤ i ∧ i ≤ j+k*L ∧ p ≤ q ∧ Starts a i q ∧ k ≤ Nat.primeCounting q := by
      induction k with
      | zero => exact ⟨j,p,le_rfl,by omega,le_rfl,hj,Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨i,q,hi,hk,hq,hs,ht⟩ := ih
        have H' : ¬ ∀ u < i+L, ∀ r : ℕ, r.Prime → r ∣ a u → r ≤ q :=
          fun H => hb i q (by omega) (by omega) ⟨hs,H⟩
        push Not at H'
        obtain ⟨u,hu,r,hr,hd,hl⟩ := H'
        obtain ⟨v,hv,hs'⟩ := first_dvd hr hd
        have hv' := begins_later h hs hs' hl
        refine ⟨v,r,by omega,?_,by omega,hs',ht.trans_lt (prime_count_step hl hr)⟩
        rw [Nat.succ_mul];omega
    obtain ⟨x,hx⟩ := oma_pi_sublinear (L+1)
    let k := j+x+3
    obtain ⟨i,q,_,hi,_,hs,hk⟩ := H k
    have hu := cofactor_full h hs (by omega)
    have hl : k ≤ q := by
      have hu' : Nat.primesLE q ⊆ Icc 1 q :=
        fun _ hv => mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hv).pos,(Nat.mem_primesLE.mp hv).1⟩
      have hm := card_le_card hu'
      rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc] at hm
      omega
    have hh := (Nat.mul_le_mul_left (L+1) hk).trans (hx q (by unfold k at hl;omega))
    rw [add_mul,one_mul,mul_comm L] at hh
    unfold k at hi hh
    omega

  exact ⟨@first_index, @late, @before_bound, @debut, @starts_all, @begins_later, @cofactor_full, @long_epochs⟩

/- Where each odd prime can be forced, independently of the initial partner. The equal-support case has only one location. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem cofactorPattern :
    let cf (r i : ℕ) : ℕ := if i = 0 then r else if i < r then i else i+1
    let Top (x z p : ℕ) : Prop := IsGreatest {q : ℕ | InPrimeDifference x z q} p
    (∀ {p r : ℕ} (_hp : p.Prime) (_hp3 : 3 ≤ p) (_hr : r.Prime) (_hne : r ≠ p), ∃ j : ℕ, j ≤ p^2 ∧ (Top (cf r (4*j)) (cf r (4*j+2)) p ∨
          Top (cf r (4*j+2)) (cf r (4*j+3)) p)) ∧
    (∀ {r : ℕ} (_hr : r.Prime) (j : ℕ), (∃ p, InPrimeDifference (cf r (4*j)) (cf r (4*j+2)) p) ∧
        ((∃ p, InPrimeDifference (cf r (4*j+2)) (cf r (4*j+3)) p) ∨ (j=0 ∧ r=3))) := by
  intro cf Top

  let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
  let Seq (a : ℕ → ℕ) : Prop :=
    a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
    ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
      AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))

  obtain ⟨_, _, common⟩ :
      (∃ a : ℕ → ℕ, Seq a) ∧
      (∀ {x z : ℕ} (_hx : 0 < x) (_hz : 0 < z)
          (_h : ∃ p, InPrimeDifference x z p), ∃ r, IsGreatest {q : ℕ | InPrimeDifference x z q} r) ∧
      (∀ {p y v : ℕ} (_hp : p.Prime) (_hy : p ∣ y) (_hv : p ∣ v) (_h : 0 < v), 1 < Nat.gcd v y) := construction

  have cf_top_prod {p a b c : ℕ} (hp : p.Prime)
      (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
      (hap : a < p) (hbp : b < p) (hcp : c < p) :
      Top (a*b) (p*c) p := by
    have small {q : ℕ} (hq : q.Prime) (hd : q ∣ a*b) : q < p := by
      rcases hq.dvd_mul.mp hd with h | h
      · exact (Nat.le_of_dvd ha h).trans_lt hap
      · exact (Nat.le_of_dvd hb h).trans_lt hbp
    refine ⟨⟨hp,Or.inr ⟨dvd_mul_right _ _,fun h => (small hp h).false⟩⟩,?_⟩
    intro q hq
    rcases hq.2 with h | h
    · exact (small hq.1 h.1).le
    rcases hq.1.dvd_mul.mp h.1 with hd | hd
    · exact Nat.le_of_dvd hp.pos hd
    · exact (Nat.le_of_dvd hc hd).trans hcp.le

  have cf_top_swap {p a b : ℕ} (h : Top a b p) : Top b a p := by
    refine ⟨⟨h.1.1,h.1.2.symm⟩,?_⟩
    intro q hq
    exact h.2 ⟨hq.1,hq.2.symm⟩

  have cf_force {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr : r.Prime) (hne : r ≠ p) :
      ∃ j : ℕ, j ≤ p^2 ∧ (Top (cf r (4*j)) (cf r (4*j+2)) p ∨
        Top (cf r (4*j+2)) (cf r (4*j+3)) p) := by
    by_cases h : p = 3
    · subst p
      have ht : Top 2 3 3 := by
        simpa using cf_top_prod (a := 2) (b := 1) (c := 1) hp
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      refine ⟨0,Nat.zero_le _,?_⟩
      by_cases h2 : r = 2
      · subst r
        exact Or.inl ht
      · have h3 : 3 < r := by have := hr.two_le; omega
        right
        simpa [cf,show 2 < r by omega,h3] using ht
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    have he : p = 2*k+5 := by omega
    clear ht
    subst p
    by_cases hr' : 2*(2*k+5)+2 < r
    · refine ⟨k+2,by nlinarith,Or.inl ?_⟩
      have h₁ : cf r (4*(k+2)) = 2*(2*k+4) := by
        unfold cf; rw [if_neg (by omega),if_pos (by omega)]
        ring
      have h₂ : cf r (4*(k+2)+2) = (2*k+5)*2 := by
        unfold cf; rw [if_neg (by omega),if_pos (by omega)]
        ring
      rw [h₁,h₂]
      exact cf_top_prod hp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · refine ⟨k*k+4*k+3,by nlinarith,Or.inr ?_⟩
      have h₁ : cf r (4*(k*k+4*k+3)+2) = (2*k+5)*(2*k+3) := by
        unfold cf; rw [if_neg (by omega),if_neg (by omega)]
        ring
      have h₂ : cf r (4*(k*k+4*k+3)+3) = (2*k+4)*(2*k+4) := by
        unfold cf; rw [if_neg (by omega),if_neg (by omega)]
        ring
      rw [h₁,h₂]
      exact cf_top_swap (cf_top_prod hp (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))

  /- Equal prime supports would force the gap to be prime, and its square to divide both terms. -/

  have cf_gap {a b : ℕ} (ha : 3 < a) (hab : a < b) (hb : b ≤ a+3) :
      ∃ p, InPrimeDifference a b p := by
    by_contra h
    let d := b-a
    have hd : 0 < d := by unfold d; omega
    have hd3 : d ≤ 3 := by unfold d; omega
    have common {p : ℕ} (hp : p.Prime) (hm : p ∣ a ∨ p ∣ b) : p ∣ d := by
      have hpa : p ∣ a := by
        by_contra hn
        exact h ⟨p,hp,Or.inr ⟨hm.resolve_left hn,hn⟩⟩
      have hpb : p ∣ b := by
        by_contra hn
        exact h ⟨p,hp,Or.inl ⟨hpa,hn⟩⟩
      exact Nat.dvd_sub hpb hpa
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    have hd2 := hp.two_le.trans (Nat.le_of_dvd hd (common hp (Or.inl hpa)))
    have hdp : d.Prime := by
      rcases (show d = 2 ∨ d = 3 by omega) with e | e
      · rw [e]; exact Nat.prime_two
      · rw [e]; exact Nat.prime_three
    have sq (n : ℕ) (hn : n = a ∨ n = b) : d*d ∣ n := by
      have hn3 : 3 < n := by omega
      have eq {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) : q = d := by
        apply (Nat.prime_dvd_prime_iff_eq hq hdp).mp
        apply common hq
        rcases hn with rfl | rfl
        · exact Or.inl hqn
        · exact Or.inr hqn
      obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      rw [eq hq hqn] at hqn
      obtain ⟨m,hm⟩ := hqn
      have hm1 : m ≠ 1 := by
        intro h1
        rw [h1,mul_one] at hm
        omega
      obtain ⟨s,hs,hsm⟩ := Nat.exists_prime_and_dvd hm1
      have hsn : s ∣ n := by rw [hm]; exact dvd_mul_of_dvd_right hsm _
      rw [eq hs hsn] at hsm
      rw [hm]
      exact Nat.mul_dvd_mul_left _ hsm
    have hs : d*d ≤ d := Nat.le_of_dvd hd
      (Nat.dvd_sub (sq b (Or.inr rfl)) (sq a (Or.inl rfl)))
    nlinarith

  have cf_diff {r : ℕ} (hr : r.Prime) (j : ℕ) :
      (∃ p, InPrimeDifference (cf r (4*j)) (cf r (4*j+2)) p) ∧
      ((∃ p, InPrimeDifference (cf r (4*j+2)) (cf r (4*j+3)) p) ∨ (j=0 ∧ r=3)) := by
    by_cases hj : j = 0
    · subst j
      by_cases h₂ : r = 2
      · subst r
        exact ⟨⟨2,Nat.prime_two,Or.inl ⟨by decide,by decide⟩⟩,
          Or.inl ⟨3,Nat.prime_three,Or.inl ⟨by decide,by decide⟩⟩⟩
      have h2 : 2 < r := by have := hr.two_le; omega
      have hn : ¬r ∣ 2 := fun hd => h2.not_ge (Nat.le_of_dvd (by decide) hd)
      have ha : InPrimeDifference (cf r (4*0)) (cf r (4*0+2)) r := by
        simpa [cf,h2] using (show InPrimeDifference r 2 r from ⟨hr,Or.inl ⟨dvd_refl _,hn⟩⟩)
      refine ⟨⟨r,ha⟩,?_⟩
      by_cases h₃ : r = 3
      · exact Or.inr ⟨rfl,h₃⟩
      have h3 : 3 < r := by omega
      left
      refine ⟨2,?_⟩
      simpa [cf,h2,h3] using (show InPrimeDifference 2 3 2 from
        ⟨Nat.prime_two,Or.inl ⟨by decide,by decide⟩⟩)
    have h₀ : 4*j ≠ 0 := by omega
    have h₂ : 4*j+2 ≠ 0 := by omega
    have h₃ : 4*j+3 ≠ 0 := by omega
    simp only [cf,if_neg h₀,if_neg h₂,if_neg h₃]
    constructor
    · split_ifs <;> apply cf_gap <;> omega
    · left
      split_ifs <;> apply cf_gap <;> omega

  exact ⟨@cf_force, @cf_diff⟩

/- The least available cofactor of q, the dominant comparisons and the first three terms of each sufficiently long epoch. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem divisionByQ :
    let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
    let Seq (a : ℕ → ℕ) : Prop :=
      a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
    let cf (r i : ℕ) : ℕ := if i = 0 then r else if i < r then i else i+1
    let Top (x z p : ℕ) : Prop := IsGreatest {q : ℕ | InPrimeDifference x z q} p
    let Trigger (a : ℕ → ℕ) (i p : ℕ) : Prop :=
      p.Prime ∧ p ∣ a i ∧ ∀ v : ℕ, 0 < v → p ∣ v → New a i v → a i ≤ v
    let Fresh (a : ℕ → ℕ) (i q : ℕ) : Prop :=
      q.Prime ∧ ∀ j < i, ¬ q ∣ a j
    let Starts (a : ℕ → ℕ) (i q : ℕ) : Prop := Fresh a i q ∧ q ∣ a i
    let Epoch (a : ℕ → ℕ) (i q L : ℕ) : Prop :=
      Starts a i q ∧ ∀ j < i+L, ∀ p : ℕ, p.Prime → p ∣ a j → p ≤ q
    let cut (r n : ℕ) : ℕ := if n < r then n else n+1
    let Front (a : ℕ → ℕ) (i q r n : ℕ) : Prop :=
      ∀ m : ℕ, 0 < m → (New a i (m*q) ↔ cut r n < m ∧ m ≠ r)
    let Block (a : ℕ → ℕ) (i q r j : ℕ) : Prop :=
      a i = cf r (4*j)*q ∧ a (i+1) = cf r (4*j+1)*q ∧
      a (i+2) = cf r (4*j+2)*q ∧ Front a (i+3) q r (4*j+2)
    (∀ (r n : ℕ), cf r (n+1) = cut r (n+1)) ∧
    (∀ {a : ℕ → ℕ} {i v : ℕ}, New a (i+1) v ↔ New a i v ∧ a i ≠ v) ∧
    (∀ {a : ℕ → ℕ} {i q r : ℕ} (_hs : Starts a i q) (_hr : r.Prime) (_hv : a i = r*q), Front a (i+1) q r 0) ∧
    (∀ {a : ℕ → ℕ} {i q r n : ℕ} (_hf : Front a i q r n) (_h : ¬ q ∣ a i), Front a (i+1) q r n) ∧
    (∀ {a : ℕ → ℕ} {i q r n : ℕ} (_hf : Front a i q r n) (_ht : Trigger a i q) (_h : Seq a), a i = cf r (n+1)*q ∧ Front a (i+1) q r (n+1)) ∧
    (∀ {p q x z : ℕ} (_ht : Top x z p) (_hq : q.Prime) (_hne : p ≠ q), Top (x*q) (z*q) p) ∧
    (∀ {a : ℕ → ℕ} {i j q L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hj : j+2 < i+L)
        (_hd : (q ∣ a j ∧ ¬ q ∣ a (j+2)) ∨ (q ∣ a (j+2) ∧ ¬ q ∣ a j)), Trigger a (j+3) q) ∧
    (∀ {a : ℕ → ℕ} {i q r L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hL : 3 ≤ L)
        (_hi : 3 ≤ i) (_hr : r.Prime) (_hv : a i = r*q), Block a i q r 0) := by
  intro New Seq cf Top Trigger Fresh Starts Epoch cut Front Block

  obtain ⟨pos, _, _, unused, _, forced, _, _, fresh_multiple, _, _, _⟩ :
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), 0 < a i) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a), Function.Injective a) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : i<3), a i = i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), New a i (a i)) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : 3 ≤ i), ∃ p : ℕ, Trigger a i p ∧ ∃ j < i, p ∣ a j) ∧
      (∀ {a : ℕ → ℕ} {n p : ℕ} (_h : Seq a) (_ht : Top (a n) (a (n+2)) p), Trigger a (n+3) p) ∧
      (∀ {a : ℕ → ℕ} {n v p : ℕ} (_h : Seq a)
          (_he : ∀ p, ¬ InPrimeDifference (a n) (a (n+2)) p)
          (_hp : p.Prime) (_hd : p ∣ a (n+1)) (_hv : 0 < v) (_hd' : p ∣ v)
          (_hnew : New a (n+3) v), a (n+3) ≤ v) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_ht : Trigger a i p) (_hv : 0 < v) (_hd : p ∣ v) (_hl : v < a i), ∃ j < i, a j = v) ∧
      (∀ {a : ℕ → ℕ} {i v q : ℕ} (_hf : Fresh a i q) (_hd : q ∣ v), New a i v) ∧
      (∀ {a : ℕ → ℕ} {i p q : ℕ} (_ht : Trigger a i p) (_hf : Fresh a i q), a i ≤ p*q) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_h : Seq a) (_ht : Trigger a i p)
          (_hv : 0 < v) (_hd : p ∣ v) (_hl : v ≤ a i), ∃ j, a j = v) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (B : ℕ), ∃ H, ∀ i ≥ H, B < a i) := greedyRules

  have cf_succ (r n : ℕ) : cf r (n+1) = cut r (n+1) := by
    simp [cf,cut]

  have next_new {a : ℕ → ℕ} {i v : ℕ} : New a (i+1) v ↔ New a i v ∧ a i ≠ v := by
    constructor
    · exact fun h => ⟨fun _ h' => h _ (by omega),h i (by omega)⟩
    rintro ⟨h,h'⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl|rfl
    · exact h k hl
    exact h'

  have front_begin {a : ℕ → ℕ} {i q r : ℕ} (hs : Starts a i q) (hr : r.Prime) (hv : a i = r*q) :
      Front a (i+1) q r 0 := by
    intro m hm
    simp only [next_new,hv,ne_eq,Nat.mul_left_inj hs.1.1.ne_zero]
    have hf : New a i (m*q) := fresh_multiple hs.1 (dvd_mul_left _ _)
    rw [show cut r 0 = 0 from if_pos hr.pos]
    exact ⟨fun hh => ⟨hm,Ne.symm hh.2⟩,fun hh => ⟨hf,Ne.symm hh.2⟩⟩

  have wait_step {a : ℕ → ℕ} {i q r n : ℕ} (hf : Front a i q r n) (h : ¬ q ∣ a i) :
      Front a (i+1) q r n := by
    intro m hm
    have he : a i ≠ m*q := fun e => h (e.symm ▸ dvd_mul_left _ _)
    simp only [next_new,hf _ hm,he,ne_eq,not_false_eq_true,and_true]

  have take_step {a : ℕ → ℕ} {i q r n : ℕ} (hf : Front a i q r n) (ht : Trigger a i q) (h : Seq a) :
      a i = cf r (n+1)*q ∧ Front a (i+1) q r (n+1) := by
    rw [cf_succ]
    have hp := ht.1.pos
    have hm : 0 < cut r (n+1) := by unfold cut;split <;> omega
    have hu : New a i (cut r (n+1)*q) := by
      rw [hf _ hm]
      unfold cut
      split_ifs <;> omega
    have he : a i = cut r (n+1)*q := by
      refine le_antisymm (ht.2.2 _ (Nat.mul_pos hm hp) (dvd_mul_left _ _) hu) ?_
      obtain ⟨m,hv⟩ := ht.2.1
      rw [mul_comm] at hv
      have hh := pos h i
      have ho := unused h i
      rw [hv] at hh ho ⊢
      obtain ⟨hl,hn⟩ := (hf m (Nat.pos_of_mul_pos_right hh)).mp ho
      apply Nat.mul_le_mul_right
      unfold cut at *
      split_ifs at * <;> omega
    refine ⟨he,?_⟩
    intro m hm
    simp only [next_new,hf _ hm,he,ne_eq,Nat.mul_left_inj hp.ne']
    unfold cut
    split_ifs <;> omega

  have top_cancel {p q x z : ℕ} (ht : Top x z p) (hq : q.Prime) (hne : p ≠ q) :
      Top (x*q) (z*q) p := by
    have hh := ht.1.1
    have hu : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hh hq).mp h)
    constructor
    · change InPrimeDifference _ _ _
      simpa only [InPrimeDifference,hh.dvd_mul,hu,or_false] using
        (show InPrimeDifference x z p from ht.1)
    intro t hs
    change InPrimeDifference _ _ _ at hs
    have hp := hs.1
    rw [InPrimeDifference,hp.dvd_mul,hp.dvd_mul] at hs
    apply ht.2
    exact ⟨hp,by tauto⟩

  have dominant {a : ℕ → ℕ} {i j q L : ℕ} (h : Seq a) (he : Epoch a i q L) (hj : j+2 < i+L)
      (hd : (q ∣ a j ∧ ¬ q ∣ a (j+2)) ∨ (q ∣ a (j+2) ∧ ¬ q ∣ a j)) :
      Trigger a (j+3) q := by
    refine forced h ⟨⟨he.1.1.1,hd⟩,?_⟩
    intro t ht
    rcases ht.2 with h'|h'
    · exact he.2 j (by omega) t ht.1 h'.1
    · exact he.2 _ hj t ht.1 h'.1

  have open_block {a : ℕ → ℕ} {i q r L : ℕ} (h : Seq a) (he : Epoch a i q L) (hL : 3 ≤ L)
      (hi : 3 ≤ i) (hr : r.Prime) (hv : a i = r*q) : Block a i q r 0 := by
    have hf := front_begin he.1 hr hv
    have ht : Trigger a (i+1) q := by
      have ht := dominant (j:=i-2) h he (by omega)
        (Or.inr ⟨by rw [Nat.sub_add_cancel (by omega : 2 ≤ i)];exact he.1.2,he.1.1.2 _ (by omega)⟩)
      rwa [show i-2+3=i+1 by omega] at ht
    obtain ⟨h1,hf⟩ := take_step hf ht h
    have ht' : Trigger a (i+2) q := by
      have ht' := dominant (j:=i-1) h he (by omega)
        (Or.inr ⟨by rw [show i-1+2=i+1 by omega];exact ht.2.1,he.1.1.2 _ (by omega)⟩)
      rwa [show i-1+3=i+2 by omega] at ht'
    obtain ⟨h2,hf⟩ := take_step hf ht' h
    exact ⟨by simpa [cf] using hv,h1,h2,hf⟩

  exact ⟨@cf_succ, @next_new, @front_begin, @wait_step, @take_step, @top_cancel, @dominant, @open_block⟩

/- Any fixed positive relative width gives arbitrarily many integers supported on 2 and 3 in every sufficiently large interval. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem manySmooth :
    (∀ (T A B C : ℕ) (_ha : 0 < A) (_hb : A < B) (_hc : 0 < C), ∃ H : ℕ, ∀ n ≥ H, ∃ S : Finset ℕ, T ≤ S.card ∧ ∀ x ∈ S,
          A*n < C*x ∧ C*x < B*n ∧ ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 3) := by
  have smooth_mul {a b : ℕ}
      (ha : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ 3)
      (hb : ∀ p : ℕ, p.Prime → p ∣ b → p ≤ 3) :
      ∀ p : ℕ, p.Prime → p ∣ a*b → p ≤ 3 := by
    intro p hp h
    exact (hp.dvd_mul.mp h).elim (ha p hp) (hb p hp)

  have smooth_pow {a : ℕ}
      (ha : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ 3) (n : ℕ) :
      ∀ p : ℕ, p.Prime → p ∣ a^n → p ≤ 3 := by
    intro p hp h
    exact ha p hp (hp.dvd_of_dvd_pow h)

  have smooth_two (k : ℕ) : ∀ p : ℕ, p.Prime → p ∣ 2^k → p ≤ 3 :=
    smooth_pow (fun _ _ h => (Nat.le_of_dvd (by decide : 0 < 2) h).trans (by decide)) k

  have dyadic_lift {x y : ℕ} (hx : 0 < x) (h : x ≤ y) :
      ∃ k : ℕ, y < x * 2^k ∧ x * 2^k ≤ 2*y := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt y (show 1 < (2 : ℕ) by decide)
    have he : ∃ k : ℕ, y < x * 2^k := ⟨m,hm.trans_le (Nat.le_mul_of_pos_left _ hx)⟩
    have hs := Nat.find_spec he
    refine ⟨Nat.find he,hs,?_⟩
    have hk : Nat.find he ≠ 0 := by
      intro h0
      rw [h0,pow_zero,mul_one] at hs
      exact h.not_gt hs
    obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hle : x * 2^k ≤ y := le_of_not_gt (Nat.find_min he (show k < Nat.find he by omega))
    rw [hk',pow_succ,← mul_assoc,mul_comm 2 y]
    exact Nat.mul_le_mul_right _ hle

  /- Scale distinct powers of three into the same dyadic interval, then use pigeonhole. -/

  have smooth_close (A B : ℕ) (hab : A < B) :
      ∃ u v : ℕ, 0 < u ∧ u < v ∧ A*v < B*u ∧
        (∀ p : ℕ, p.Prime → p ∣ u → p ≤ 3) ∧
        (∀ p : ℕ, p.Prime → p ∣ v → p ≤ 3) := by
    let N := 2*A+1
    let K := 3^N
    have hk : 0 < K := by unfold K; positivity
    have hex : ∀ i : ℕ, i ≤ N → ∃ k : ℕ, K < 3^i * 2^k ∧ 3^i * 2^k ≤ 2*K :=
      fun i hi => dyadic_lift (by positivity) (Nat.pow_le_pow_right (by decide) hi)
    choose! m hm hM using hex
    let f (i : ℕ) := 3^i * 2^(m i)
    have fs (i : ℕ) : ∀ p : ℕ, p.Prime → p ∣ f i → p ≤ 3 :=
      smooth_mul (smooth_pow (fun _ _ h => Nat.le_of_dvd (by decide : 0 < 3) h) i)
        (smooth_two _)
    have fn {i j : ℕ} (hij : i < j) : f i ≠ f j := by
      intro he
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hij.le
      have hl0 : l ≠ 0 := by omega
      subst j
      unfold f at he
      rw [pow_add,mul_assoc (3^i) (3^l)] at he
      have he' := Nat.eq_of_mul_eq_mul_left (show 0 < 3^i by positivity) he
      have hd : 3 ∣ 2^(m i) := by
        rw [he']
        exact dvd_mul_of_dvd_left (dvd_pow_self _ hl0) _
      exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
    let bucket (i : ℕ) := A * f i / K
    have hb : Set.MapsTo bucket (Finset.range (N+1)) (Finset.range N) := by
      intro i hi
      have hi' : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hk).mpr
      calc
        A * f i ≤ A * (2*K) := Nat.mul_le_mul_left _ (hM i hi')
        _ = (2*A)*K := by ring
        _ < N*K := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hk
    obtain ⟨i,hi,j,hj,hij,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (N+1)) (t := Finset.range N) (by simp) hb
    have ord : ∃ i j, i ≤ N ∧ f i < f j ∧ bucket i = bucket j := by
      rcases lt_or_gt_of_ne hij with hij | hij
      · rcases lt_or_gt_of_ne (fn hij) with h | h
        · exact ⟨i,j,Nat.le_of_lt_succ (Finset.mem_range.mp hi),h,he⟩
        · exact ⟨j,i,Nat.le_of_lt_succ (Finset.mem_range.mp hj),h,he.symm⟩
      · rcases lt_or_gt_of_ne (fn hij) with h | h
        · exact ⟨j,i,Nat.le_of_lt_succ (Finset.mem_range.mp hj),h,he.symm⟩
        · exact ⟨i,j,Nat.le_of_lt_succ (Finset.mem_range.mp hi),h,he⟩
    obtain ⟨i,j,hi,hij,he⟩ := ord
    have hki : K < f i := hm i hi
    refine ⟨f i,f j,hk.trans hki,hij,?_,fs i,fs j⟩
    calc
      A * f j < K * (bucket j + 1) := Nat.lt_mul_div_succ _ hk
      _ = bucket i * K + K := by rw [← he]; ring
      _ < A * f i + f i := Nat.add_lt_add_of_le_of_lt (Nat.div_mul_le_self _ _) hki
      _ = (A+1)*f i := by ring
      _ ≤ B * f i := Nat.mul_le_mul_right _ hab

  /- Walk between the powers by changing a factor u to v at each step. -/

  have smooth_walk {A B C n u v : ℕ} (hc : 0 < C)
      (hu : 0 < u) (hv : 0 < v) (hclose : A*v < B*u)
      (su : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 3)
      (sv : ∀ p : ℕ, p.Prime → p ∣ v → p ≤ 3)
      (m d : ℕ) (hd : 0 < d) (sd : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ 3)
      (lo : C*(d*u^m) ≤ A*n) (hi : A*n < C*(d*v^m)) :
      ∃ x : ℕ, A*n < C*x ∧ C*x < B*n ∧ ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 3 := by
    induction m generalizing d with
    | zero =>
      simp only [pow_zero,mul_one] at lo hi
      exact (lo.not_gt hi).elim
    | succ m ih =>
      rw [pow_succ',← mul_assoc d] at lo hi
      by_cases h : A*n < C*(d*u*v^m)
      · exact ih (d*u) (Nat.mul_pos hd hu) (smooth_mul sd su) lo h
      refine ⟨d*v*v^m,hi,?_,smooth_mul (smooth_mul sd sv) (smooth_pow sv m)⟩
      apply Nat.lt_of_mul_lt_mul_left (a := A)
      calc
        A * (C*(d*v*v^m)) = (A*v) * (C*d*v^m) := by ring
        _ < (B*u) * (C*d*v^m) := Nat.mul_lt_mul_of_pos_right hclose (by positivity)
        _ = B * (C*(d*u*v^m)) := by ring
        _ ≤ B * (A*n) := Nat.mul_le_mul_left _ (le_of_not_gt h)
        _ = A * (B*n) := by ring

  have smooth_one (A B C : ℕ) (ha : 0 < A) (hb : A < B) (hc : 0 < C) :
      ∃ H : ℕ, ∀ n ≥ H, ∃ x : ℕ, A*n < C*x ∧ C*x < B*n ∧
        ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 3 := by
    obtain ⟨u,v,hu,huv,hcl,su,sv⟩ := smooth_close A B hb
    have hv := hu.trans huv
    have hqu : 0 < (u : ℚ) := by exact_mod_cast hu
    have hq : 1 < (v : ℚ)/u := (one_lt_div hqu).mpr (by exact_mod_cast huv)
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2 : ℚ) hq
    rw [div_pow] at hm
    have hgap : 2*u^m ≤ v^m := by
      exact_mod_cast ((lt_div_iff₀ (pow_pos hqu m)).mp hm).le
    refine ⟨C*v^m,fun n hn => ?_⟩
    obtain ⟨k,hlo,hhi⟩ := dyadic_lift (show 0 < C*v^m by positivity)
      (hn.trans (Nat.le_mul_of_pos_left n ha))
    refine smooth_walk hc hu hv hcl su sv m (2^k) (by positivity) (smooth_two k) ?_ ?_
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      calc
        2 * (C*(2^k*u^m)) = (2*u^m)*(C*2^k) := by ring
        _ ≤ v^m*(C*2^k) := Nat.mul_le_mul_right _ hgap
        _ = C*v^m*2^k := by ring
        _ ≤ 2*(A*n) := hhi
    · rwa [mul_comm (2^k),← mul_assoc]

  have smooth_many_scale (T A B C : ℕ) (ha : 0 < A) (hb : A < B) (hc : 0 < C) :
      ∃ H : ℕ, ∀ n ≥ H, ∃ S : Finset ℕ, T ≤ S.card ∧ ∀ x ∈ S,
        A*n < C*x ∧ C*x < B*n ∧ ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 3 := by
    induction T generalizing A B C with
    | zero => exact ⟨0,fun _ _ => ⟨∅,by simp⟩⟩
    | succ T ih =>
      obtain ⟨H,hH⟩ := ih (2*A) (A+B) (2*C) (by omega) (by omega) (by omega)
      obtain ⟨K,hK⟩ := smooth_one (A+B) (2*B) (2*C) (by omega) (by omega) (by omega)
      refine ⟨max H K,fun n hn => ?_⟩
      obtain ⟨S,hs,hs'⟩ := hH n ((le_max_left _ _).trans hn)
      obtain ⟨x,hx,hx',sx⟩ := hK n ((le_max_right _ _).trans hn)
      have hxs : x ∉ S := fun h => hx.not_gt (hs' x h).2.1
      refine ⟨insert x S,by rw [Finset.card_insert_of_notMem hxs]; omega,?_⟩
      intro y hy
      have hlo : 2*A*n ≤ (A+B)*n := Nat.mul_le_mul_right _ (by omega)
      have hhi : (A+B)*n ≤ 2*B*n := Nat.mul_le_mul_right _ (by omega)
      rcases Finset.mem_insert.mp hy with rfl | hy
      · have h := hlo.trans_lt hx
        simp only [mul_assoc] at h hx'
        exact ⟨by omega,by omega,sx⟩
      · obtain ⟨h₁,h₂,s⟩ := hs' y hy
        have h := h₂.trans_le hhi
        simp only [mul_assoc] at h h₁
        exact ⟨by omega,by omega,s⟩

  exact @smooth_many_scale

/- A supply of small unused multiples. A prime above the current cofactor cannot jump directly from a small term to its product with q. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem unusedNumbers :
    let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
    let Seq (a : ℕ → ℕ) : Prop :=
      a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
    let Trigger (a : ℕ → ℕ) (i p : ℕ) : Prop :=
      p.Prime ∧ p ∣ a i ∧ ∀ v : ℕ, 0 < v → p ∣ v → New a i v → a i ≤ v
    let Fresh (a : ℕ → ℕ) (i q : ℕ) : Prop :=
      q.Prime ∧ ∀ j < i, ¬ q ∣ a j
    let Pool (q L M : ℕ) : Prop :=
      ∀ A C : ℕ, 0 < A → A ≤ 2*M+2 → 0 < C → C ≤ 2*M+2 →
        ∃ S : Finset ℕ, L+1 ≤ S.card ∧ ∀ x ∈ S, A*q < C*x ∧ C*x < (A+1)*q ∧
          ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 3
    let Short (q B v : ℕ) : Prop := 2*v < (2*B+1)*q
    (∀ (L M : ℕ), ∃ H, ∀ q ≥ H, Pool q L M) ∧
    (∀ {a : ℕ → ℕ} {i k q B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hb : 3 ≤ B)
        (_hk : k < i) (_hv : B*q < a k), ∃ p, Trigger a k p ∧ B < p) ∧
    (∀ {a : ℕ → ℕ} {i j p q L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
        (_hb : 3 ≤ B) (_hm : B ≤ M) (_hp : p.Prime) (_hl : p ≤ B), ∃ v, 0 < v ∧ p ∣ v ∧ New a j v ∧ Short q B v) ∧
    (∀ {a : ℕ → ℕ} {i j p q L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
        (_hb : 3 ≤ B) (_hm : B ≤ M) (_ht : Trigger a j p) (_hl : p ≤ B), Short q B (a j)) ∧
    (∀ {a : ℕ → ℕ} {i j k q t L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
        (_hb : 3 ≤ B) (_hm : B ≤ M) (_ht : Trigger a j t) (_hl : B < t)
        (_hw : i ≤ k) (_hd : t ∣ a k) (_hu : Short q B (a k)), a j < t*q) := by
  intro New Seq Trigger Fresh Pool Short

  let Top (x z p : ℕ) : Prop := IsGreatest {q : ℕ | InPrimeDifference x z q} p

  obtain ⟨pos, _, seed, unused, via, _, _, _, _, via_fresh, _, _⟩ :
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), 0 < a i) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a), Function.Injective a) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : i<3), a i = i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), New a i (a i)) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : 3 ≤ i), ∃ p : ℕ, Trigger a i p ∧ ∃ j < i, p ∣ a j) ∧
      (∀ {a : ℕ → ℕ} {n p : ℕ} (_h : Seq a) (_ht : Top (a n) (a (n+2)) p), Trigger a (n+3) p) ∧
      (∀ {a : ℕ → ℕ} {n v p : ℕ} (_h : Seq a)
          (_he : ∀ p, ¬ InPrimeDifference (a n) (a (n+2)) p)
          (_hp : p.Prime) (_hd : p ∣ a (n+1)) (_hv : 0 < v) (_hd' : p ∣ v)
          (_hnew : New a (n+3) v), a (n+3) ≤ v) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_ht : Trigger a i p) (_hv : 0 < v) (_hd : p ∣ v) (_hl : v < a i), ∃ j < i, a j = v) ∧
      (∀ {a : ℕ → ℕ} {i v q : ℕ} (_hf : Fresh a i q) (_hd : q ∣ v), New a i v) ∧
      (∀ {a : ℕ → ℕ} {i p q : ℕ} (_ht : Trigger a i p) (_hf : Fresh a i q), a i ≤ p*q) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_h : Seq a) (_ht : Trigger a i p)
          (_hv : 0 < v) (_hd : p ∣ v) (_hl : v ≤ a i), ∃ j, a j = v) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (B : ℕ), ∃ H, ∀ i ≥ H, B < a i) := greedyRules

  obtain smooth_many_scale :
      (∀ (T A B C : ℕ) (_ha : 0 < A) (_hb : A < B) (_hc : 0 < C), ∃ H : ℕ, ∀ n ≥ H, ∃ S : Finset ℕ, T ≤ S.card ∧ ∀ x ∈ S,
            A*n < C*x ∧ C*x < B*n ∧ ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 3) := manySmooth

  have pool_exists (L M : ℕ) : ∃ H, ∀ q ≥ H, Pool q L M := by
    have hm (A C : ℕ) := smooth_many_scale (L+1) (A+1) (A+2) (C+1) (by omega) (by omega) (by omega)
    choose f hf using hm
    let T := range (2*M+2)
    refine ⟨T.sup (fun x => T.sup (f x)),?_⟩
    intro q hq A C hA hA' hC hC'
    obtain ⟨A,rfl⟩ : ∃ x, A=x+1 := ⟨A-1,by omega⟩
    obtain ⟨C,rfl⟩ : ∃ x, C=x+1 := ⟨C-1,by omega⟩
    apply hf
    have ha : A ∈ T := mem_range.mpr (by omega)
    have hc : C ∈ T := mem_range.mpr (by omega)
    exact ((le_sup (f:=f A) hc).trans (le_sup (f:=fun x => T.sup (f x)) ha)).trans hq

  have uncrowded {a : ℕ → ℕ} {i j p L : ℕ} (hj : j < i+L) (hp : 0 < p) {S : Finset ℕ}
      (hc : L+1 ≤ S.card) (hu : ∀ x ∈ S, New a i (p*x)) :
      ∃ x ∈ S, New a j (p*x) := by
    by_cases hl : j ≤ i
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨x,hx,fun y hy => hu x hx y (hy.trans_le hl)⟩
    have hh : ((Ico i j).image a).card < (S.image (fun x => p*x)).card := by
      rw [card_image_of_injective S (fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he)]
      apply lt_of_le_of_lt card_image_le
      rw [Nat.card_Ico];omega
    obtain ⟨y,hy,ho⟩ := exists_mem_notMem_of_card_lt_card hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine ⟨x,hx,?_⟩
    intro k hk h
    rcases lt_or_ge k i with he|he
    · exact hu x hx k he h
    exact ho (mem_image.mpr ⟨k,mem_Ico.mpr ⟨he,hk⟩,h⟩)

  have high_before {a : ℕ → ℕ} {i k q B : ℕ} (h : Seq a) (hf : Fresh a i q) (hb : 3 ≤ B)
      (hk : k < i) (hv : B*q < a k) :
      ∃ p, Trigger a k p ∧ B < p := by
    have hl : 3 ≤ k := by
      by_contra! he
      rw [seed h he] at hv
      have := Nat.le_mul_of_pos_right B hf.1.pos
      omega
    obtain ⟨p,ht,_⟩ := via h hl
    refine ⟨p,ht,?_⟩
    by_contra! he
    have hg : Fresh a k q := ⟨hf.1,fun j hj => hf.2 _ (hj.trans hk)⟩
    exact hv.not_ge ((via_fresh ht hg).trans (Nat.mul_le_mul_right q he))

  have stock {a : ℕ → ℕ} {i j p q L M B : ℕ} (h : Seq a) (hf : Fresh a i q) (hs : Pool q L M) (hj : j < i+L)
      (hb : 3 ≤ B) (hm : B ≤ M) (hp : p.Prime) (hl : p ≤ B) :
      ∃ v, 0 < v ∧ p ∣ v ∧ New a j v ∧ Short q B v := by
    have ht := hp.two_le
    obtain ⟨S,hS,hr⟩ := hs (2*B) (2*p) (by omega) (by omega) (by omega) (by omega)
    have hu (x : ℕ) (hx : x ∈ S) : New a i (p*x) := by
      intro k hk he
      obtain ⟨hg,_,hs'⟩ := hr x hx
      rw [mul_assoc,mul_assoc] at hg
      have hh : B*q < a k := by rw [he];omega
      obtain ⟨r,ht',hbr⟩ := high_before h hf hb hk hh
      have hd := ht'.2.1
      rw [he,ht'.1.dvd_mul] at hd
      rcases hd with hd|hd
      · exact hbr.not_ge ((Nat.le_of_dvd hp.pos hd).trans hl)
      · have := hs' r ht'.1 hd;omega
    obtain ⟨x,hx,hx'⟩ := uncrowded hj hp.pos hS hu
    obtain ⟨hg,he,_⟩ := hr x hx
    rw [mul_assoc] at he
    rw [mul_assoc 2 p] at hg
    exact ⟨p*x,by omega,dvd_mul_right _ _,hx',he⟩

  have short_step {a : ℕ → ℕ} {i j p q L M B : ℕ} (h : Seq a) (hf : Fresh a i q) (hs : Pool q L M) (hj : j < i+L)
      (hb : 3 ≤ B) (hm : B ≤ M) (ht : Trigger a j p) (hl : p ≤ B) :
      Short q B (a j) := by
    obtain ⟨v,hv,hd,ho,hr⟩ := stock h hf hs hj hb hm ht.1 hl
    exact (Nat.mul_le_mul_left 2 (ht.2.2 _ hv hd ho)).trans_lt hr

  have shield {a : ℕ → ℕ} {i j k q t L M B : ℕ} (h : Seq a) (hf : Fresh a i q) (hs : Pool q L M) (hj : j < i+L)
      (hb : 3 ≤ B) (hm : B ≤ M) (ht : Trigger a j t) (hl : B < t)
      (hw : i ≤ k) (hd : t ∣ a k) (hu : Short q B (a k)) :
      a j < t*q := by
    obtain ⟨S,hS,hr⟩ := hs (2*B+1) (2*(B+1)) (by omega) (by omega) (by omega) (by omega)
    have hu' (x : ℕ) (hx : x ∈ S) : New a i (t*x) := by
      intro u hi he
      obtain ⟨hg,_,hs'⟩ := hr x hx
      have hy := hg.trans_le (Nat.mul_le_mul_right x (show 2*(B+1) ≤ 2*t by omega))
      rw [mul_assoc 2 t,←he] at hy
      have hq : B*q < a u := by rw [add_mul,one_mul,mul_assoc] at hy;omega
      obtain ⟨r,ht',hbr⟩ := high_before h hf hb hi hq
      have hgt := ht'.2.1
      rw [he,ht'.1.dvd_mul] at hgt
      rcases hgt with hgt|hgt
      · have heq := (Nat.prime_dvd_prime_iff_eq ht'.1 ht.1).mp hgt
        have hnew : New a u (a k) := fun b hv => unused h k b ((hv.trans hi).trans_le hw)
        have hh := ht'.2.2 (a k) (pos h k) (heq.symm ▸ hd) hnew
        unfold Short at hu
        omega
      · have := hs' r ht'.1 hgt;omega
    obtain ⟨x,hx,hx'⟩ := uncrowded hj ht.1.pos hS hu'
    obtain ⟨hg,he,_⟩ := hr x hx
    have hp : 0 < x := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hg)
    rw [show 2*B+1+1=2*(B+1) by omega] at he
    have hxq := Nat.lt_of_mul_lt_mul_left he
    exact (ht.2.2 _ (Nat.mul_pos ht.1.pos hp) (dvd_mul_right _ _) hx').trans_lt
      (Nat.mul_lt_mul_of_pos_left hxq ht.1.pos)

  exact ⟨@pool_exists, @high_before, @stock, @short_step, @shield⟩

/- The opening partner may be unbounded. Use an intervening dyadic multiple to cover this case. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem dyadicExchange :
    let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
    let Seq (a : ℕ → ℕ) : Prop :=
      a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
    let Trigger (a : ℕ → ℕ) (i p : ℕ) : Prop :=
      p.Prime ∧ p ∣ a i ∧ ∀ v : ℕ, 0 < v → p ∣ v → New a i v → a i ≤ v
    let Fresh (a : ℕ → ℕ) (i q : ℕ) : Prop :=
      q.Prime ∧ ∀ j < i, ¬ q ∣ a j
    let Starts (a : ℕ → ℕ) (i q : ℕ) : Prop := Fresh a i q ∧ q ∣ a i
    (∀ {a : ℕ → ℕ} {i j p : ℕ} (_h : Seq a) (_ht : Trigger a i p) (_hij : i < j) (_hd : p ∣ a j), a i < a j) ∧
    (∀ {a : ℕ → ℕ} {i q r t : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hr : Trigger a i r) (_h3 : 3 ≤ r) (_hrq : r < q)
        (_hv : a i = r*q) (_hx : Trigger a (i+3) r)
        (_hb : ∀ j, i ≤ j → j < i+6 → j ≠ i+3 → a j ≤ r*q)
        (_ht : Trigger a (i+6) t) (_hlt : r < t) (_hd : t ∣ a (i+3)), a (i+6) < t*q) := by
  intro New Seq Trigger Fresh Starts

  let Top (x z p : ℕ) : Prop := IsGreatest {q : ℕ | InPrimeDifference x z q} p
  let Pool (q L M : ℕ) : Prop :=
    ∀ A C : ℕ, 0 < A → A ≤ 2*M+2 → 0 < C → C ≤ 2*M+2 →
      ∃ S : Finset ℕ, L+1 ≤ S.card ∧ ∀ x ∈ S, A*q < C*x ∧ C*x < (A+1)*q ∧
        ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 3
  let Short (q B v : ℕ) : Prop := 2*v < (2*B+1)*q

  obtain ⟨pos, _, _, unused, _, _, _, exhaust, _, _, _, _⟩ :
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), 0 < a i) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a), Function.Injective a) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : i<3), a i = i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), New a i (a i)) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : 3 ≤ i), ∃ p : ℕ, Trigger a i p ∧ ∃ j < i, p ∣ a j) ∧
      (∀ {a : ℕ → ℕ} {n p : ℕ} (_h : Seq a) (_ht : Top (a n) (a (n+2)) p), Trigger a (n+3) p) ∧
      (∀ {a : ℕ → ℕ} {n v p : ℕ} (_h : Seq a)
          (_he : ∀ p, ¬ InPrimeDifference (a n) (a (n+2)) p)
          (_hp : p.Prime) (_hd : p ∣ a (n+1)) (_hv : 0 < v) (_hd' : p ∣ v)
          (_hnew : New a (n+3) v), a (n+3) ≤ v) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_ht : Trigger a i p) (_hv : 0 < v) (_hd : p ∣ v) (_hl : v < a i), ∃ j < i, a j = v) ∧
      (∀ {a : ℕ → ℕ} {i v q : ℕ} (_hf : Fresh a i q) (_hd : q ∣ v), New a i v) ∧
      (∀ {a : ℕ → ℕ} {i p q : ℕ} (_ht : Trigger a i p) (_hf : Fresh a i q), a i ≤ p*q) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_h : Seq a) (_ht : Trigger a i p)
          (_hv : 0 < v) (_hd : p ∣ v) (_hl : v ≤ a i), ∃ j, a j = v) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (B : ℕ), ∃ H, ∀ i ≥ H, B < a i) := greedyRules

  obtain ⟨_, high_before, _, _, _⟩ :
      (∀ (L M : ℕ), ∃ H, ∀ q ≥ H, Pool q L M) ∧
      (∀ {a : ℕ → ℕ} {i k q B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hb : 3 ≤ B)
          (_hk : k < i) (_hv : B*q < a k), ∃ p, Trigger a k p ∧ B < p) ∧
      (∀ {a : ℕ → ℕ} {i j p q L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
          (_hb : 3 ≤ B) (_hm : B ≤ M) (_hp : p.Prime) (_hl : p ≤ B), ∃ v, 0 < v ∧ p ∣ v ∧ New a j v ∧ Short q B v) ∧
      (∀ {a : ℕ → ℕ} {i j p q L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
          (_hb : 3 ≤ B) (_hm : B ≤ M) (_ht : Trigger a j p) (_hl : p ≤ B), Short q B (a j)) ∧
      (∀ {a : ℕ → ℕ} {i j k q t L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
          (_hb : 3 ≤ B) (_hm : B ≤ M) (_ht : Trigger a j t) (_hl : B < t)
          (_hw : i ≤ k) (_hd : t ∣ a k) (_hu : Short q B (a k)), a j < t*q) := unusedNumbers

  have least_dyadic {u : ℕ} (hu : 0 < u) : ∃ k : ℕ, u ≤ 2^k ∧ 2^k < 2*u := by
    have hx : ∃ k : ℕ, u ≤ 2^k := ⟨u,u.lt_two_pow_self.le⟩
    refine ⟨Nat.find hx,Nat.find_spec hx,?_⟩
    cases he : Nat.find hx with
    | zero => rw [pow_zero];omega
    | succ k =>
      have h := Nat.find_min hx (show k < Nat.find hx by omega)
      rw [pow_succ]
      omega

  have between {r t u : ℕ} (hr : r.Prime) (h3 : 3 ≤ r) (ht : t.Prime) (hlt : r < t) (hu : 0 < u) :
      ∃ m, r*u < m ∧ m < t*u ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ r := by
    obtain ⟨k,hk,hh⟩ := least_dyadic hu
    have h : ∃ y : ℕ, r*u < y*2^k :=
      ⟨r+1,(Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self r) hu).trans_le (Nat.mul_le_mul_left _ hk)⟩
    let y := Nat.find h
    have hy : r*u < y*2^k := Nat.find_spec h
    have hmax : y ≤ r+1 := Nat.find_min' h
      ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self r) hu).trans_le (Nat.mul_le_mul_left _ hk))
    have hy0 : 0 < y := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hy)
    have hup : y*2^k ≤ r*u+2^k := by
      have h0 : (y-1)*2^k ≤ r*u := le_of_not_gt (Nat.find_min h (show y-1 < y by omega))
      have h1 := Nat.add_le_add_right h0 (2^k)
      rw [←Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hy0] at h1
      exact h1
    have ht2 : r+2 ≤ t := by
      have := hr.eq_two_or_odd
      have := ht.eq_two_or_odd
      omega
    have hm := Nat.mul_le_mul_right u ht2
    rw [add_mul] at hm
    refine ⟨_,hy,by omega,?_⟩
    intro p hp hd
    rcases hp.dvd_mul.mp hd with h1|h1
    · have := Nat.le_of_dvd hy0 h1
      have := hr.eq_two_or_odd
      have := hp.eq_two_or_odd
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h1)
      omega

  have ascending {a : ℕ → ℕ} {i j p : ℕ} (h : Seq a) (ht : Trigger a i p) (hij : i < j) (hd : p ∣ a j) :
      a i < a j :=
    lt_of_le_of_ne (ht.2.2 _ (pos h j) hd (fun k hk => unused h j k (hk.trans hij)))
      (unused h j i hij)

  have jump {a : ℕ → ℕ} {i q r t : ℕ} (h : Seq a) (hs : Starts a i q) (hr : Trigger a i r) (h3 : 3 ≤ r) (hrq : r < q)
      (hv : a i = r*q) (hx : Trigger a (i+3) r)
      (hb : ∀ j, i ≤ j → j < i+6 → j ≠ i+3 → a j ≤ r*q)
      (ht : Trigger a (i+6) t) (hlt : r < t) (hd : t ∣ a (i+3)) :
      a (i+6) < t*q := by
    have hc := (Nat.coprime_primes hr.1 ht.1).mpr hlt.ne
    obtain ⟨u,hu⟩ := hc.mul_dvd_of_dvd_of_dvd hx.2.1 hd
    have hpos := pos h (i+3)
    rw [hu] at hpos
    obtain ⟨m,hlo,hhi,hsm⟩ := between hr.1 h3 ht.1 hlt (Nat.pos_of_mul_pos_left hpos)
    have hm : 0 < m := Nat.zero_lt_of_lt hlo
    have hl : r*m < a (i+3) := by rw [hu,mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hhi hr.1.pos
    have hh : a (i+3) < t*m := by
      rw [hu,mul_comm r t,mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hlo ht.1.pos
    have hu' : r*q < a (i+3) := hv ▸ ascending h hr (by omega : i < i+3) hx.2.1
    have hmq : m ≤ q := by
      by_contra! hh'
      obtain ⟨j,hj,he⟩ := exhaust hx (Nat.mul_pos hr.1.pos hm) (dvd_mul_right r m) hl
      have hb' : r*q < a j := by rw [he]; exact Nat.mul_lt_mul_of_pos_left hh' hr.1.pos
      rcases lt_or_ge j i with hje|hje
      · obtain ⟨s,ht',hgt⟩ := high_before h hs.1 h3 hje hb'
        have hs' := ht'.2.1
        rw [he,ht'.1.dvd_mul] at hs'
        rcases hs' with hd'|hd'
        · exact hgt.not_ge (Nat.le_of_dvd hr.1.pos hd')
        · exact hgt.not_ge (hsm _ ht'.1 hd')
      exact hb'.not_ge (hb j hje (by omega) (by omega))
    have hmq' : m < q := by
      refine lt_of_le_of_ne hmq ?_
      intro he
      have hf := hsm q hs.1.1 (by rw [he])
      exact hrq.not_ge hf
    have hnew : New a (i+6) (t*m) := by
      intro k hk he
      have hk' : a (i+3) < a k := hh.trans_eq he.symm
      rcases lt_or_ge k i with hki|hki
      · obtain ⟨s,ht',hgt⟩ := high_before h hs.1 h3 hki (hu'.trans hk')
        have hs' := ht'.2.1
        rw [he,ht'.1.dvd_mul] at hs'
        rcases hs' with hd'|hd'
        · have hst := (Nat.prime_dvd_prime_iff_eq ht'.1 ht.1).mp hd'
          subst s
          exact hk'.not_gt (ascending h ht' (by omega : k < i+3) hd)
        · exact hgt.not_ge (hsm _ ht'.1 hd')
      have hne : k ≠ i+3 := by rintro rfl;omega
      exact (hu'.trans hk').not_ge (hb k hki hk hne)
    exact (ht.2.2 _ (Nat.mul_pos ht.1.pos hm) (dvd_mul_right _ _) hnew).trans_lt
      (Nat.mul_lt_mul_of_pos_left hmq' ht.1.pos)

  exact ⟨@ascending, @jump⟩

/- For the first and second comparisons of a block, cancel q and choose the largest prime in the difference. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem outerComparisons :
    let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
    let Seq (a : ℕ → ℕ) : Prop :=
      a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
    let cf (r i : ℕ) : ℕ := if i = 0 then r else if i < r then i else i+1
    let Top (x z p : ℕ) : Prop := IsGreatest {q : ℕ | InPrimeDifference x z q} p
    let Trigger (a : ℕ → ℕ) (i p : ℕ) : Prop :=
      p.Prime ∧ p ∣ a i ∧ ∀ v : ℕ, 0 < v → p ∣ v → New a i v → a i ≤ v
    let Fresh (a : ℕ → ℕ) (i q : ℕ) : Prop :=
      q.Prime ∧ ∀ j < i, ¬ q ∣ a j
    let Starts (a : ℕ → ℕ) (i q : ℕ) : Prop := Fresh a i q ∧ q ∣ a i
    let Epoch (a : ℕ → ℕ) (i q L : ℕ) : Prop :=
      Starts a i q ∧ ∀ j < i+L, ∀ p : ℕ, p.Prime → p ∣ a j → p ≤ q
    let cut (r n : ℕ) : ℕ := if n < r then n else n+1
    let Front (a : ℕ → ℕ) (i q r n : ℕ) : Prop :=
      ∀ m : ℕ, 0 < m → (New a i (m*q) ↔ cut r n < m ∧ m ≠ r)
    let Block (a : ℕ → ℕ) (i q r j : ℕ) : Prop :=
      a i = cf r (4*j)*q ∧ a (i+1) = cf r (4*j+1)*q ∧
      a (i+2) = cf r (4*j+2)*q ∧ Front a (i+3) q r (4*j+2)
    let Pool (q L M : ℕ) : Prop :=
      ∀ A C : ℕ, 0 < A → A ≤ 2*M+2 → 0 < C → C ≤ 2*M+2 →
        ∃ S : Finset ℕ, L+1 ≤ S.card ∧ ∀ x ∈ S, A*q < C*x ∧ C*x < (A+1)*q ∧
          ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 3
    let Short (q B v : ℕ) : Prop := 2*v < (2*B+1)*q
    (∀ {a : ℕ → ℕ} {i j q t L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hj : j < i+L)
        (_ht : Trigger a j t) (_hne : t ≠ q) (_hd : q ∣ a j), a j = t*q) ∧
    (∀ {a : ℕ → ℕ} {i j q r t L n : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hj : j < i+L)
        (_hf : Front a j q r n) (_ht : Trigger a j t) (_hne : t ≠ q)
        (_hl : t ≤ cut r n ∨ t = r), ¬ q ∣ a j) ∧
    (∀ {a : ℕ → ℕ} {i j p q r L M n : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hs : Pool q L M)
        (_hj : j+3 < i+L) (_hf : Front a (j+3) q r n)
        (_hb : 3 ≤ cut r n) (_hm : cut r n ≤ M)
        (_hp : p.Prime) (_hd : p ∣ a (j+1)) (_hl : p ≤ cut r n)
        (_ho : ∀ t, ¬ InPrimeDifference (a j) (a (j+2)) t), Short q (cut r n) (a (j+3)) ∧ ¬ q ∣ a (j+3)) ∧
    (∀ {a : ℕ → ℕ} {i j b q r L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hj : b+4 < i+L)
        (_hr : r.Prime) (_hrq : r < q) (_hu : cut r (4*j+3) < q)
        (_hb : Block a b q r j), ¬ q ∣ a (b+3) ∧ a (b+4) = cf r (4*j+3)*q ∧ Front a (b+5) q r (4*j+3) ∧
        (∀ t, Top (cf r (4*j)) (cf r (4*j+2)) t → Trigger a (b+3) t) ∧
        ∃ t, Trigger a (b+3) t ∧ (t ≤ cut r (4*j+3) ∨ (j=0 ∧ r=t))) ∧
    (∀ {a : ℕ → ℕ} {i j b q r L M : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hs : Pool q L M)
        (_hj : b+5 < i+L) (_hr : r.Prime) (_hrq : r < q)
        (_hu : cut r (4*j+3) < q) (_hm : cut r (4*j+3) ≤ M)
        (_hb : Block a b q r j) (_hf : a (b+4) = cf r (4*j+3)*q)
        (_hff : Front a (b+5) q r (4*j+3))
        (_hx : ∀ t, Top (cf r (4*j)) (cf r (4*j+2)) t → Trigger a (b+3) t), Short q (cut r (4*j+3)) (a (b+5)) ∧ ¬ q ∣ a (b+5) ∧
        ∀ t, Top (cf r (4*j+2)) (cf r (4*j+3)) t → Trigger a (b+5) t) := by
  intro New Seq cf Top Trigger Fresh Starts Epoch cut Front Block Pool Short

  obtain ⟨_, largest, _⟩ :
      (∃ a : ℕ → ℕ, Seq a) ∧
      (∀ {x z : ℕ} (_hx : 0 < x) (_hz : 0 < z)
          (_h : ∃ p, InPrimeDifference x z p), ∃ r, IsGreatest {q : ℕ | InPrimeDifference x z q} r) ∧
      (∀ {p y v : ℕ} (_hp : p.Prime) (_hy : p ∣ y) (_hv : p ∣ v) (_h : 0 < v), 1 < Nat.gcd v y) := construction

  obtain ⟨pos, _, _, unused, _, forced, alt, _, _, via_fresh, _, _⟩ :
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), 0 < a i) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a), Function.Injective a) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : i<3), a i = i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), New a i (a i)) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : 3 ≤ i), ∃ p : ℕ, Trigger a i p ∧ ∃ j < i, p ∣ a j) ∧
      (∀ {a : ℕ → ℕ} {n p : ℕ} (_h : Seq a) (_ht : Top (a n) (a (n+2)) p), Trigger a (n+3) p) ∧
      (∀ {a : ℕ → ℕ} {n v p : ℕ} (_h : Seq a)
          (_he : ∀ p, ¬ InPrimeDifference (a n) (a (n+2)) p)
          (_hp : p.Prime) (_hd : p ∣ a (n+1)) (_hv : 0 < v) (_hd' : p ∣ v)
          (_hnew : New a (n+3) v), a (n+3) ≤ v) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_ht : Trigger a i p) (_hv : 0 < v) (_hd : p ∣ v) (_hl : v < a i), ∃ j < i, a j = v) ∧
      (∀ {a : ℕ → ℕ} {i v q : ℕ} (_hf : Fresh a i q) (_hd : q ∣ v), New a i v) ∧
      (∀ {a : ℕ → ℕ} {i p q : ℕ} (_ht : Trigger a i p) (_hf : Fresh a i q), a i ≤ p*q) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_h : Seq a) (_ht : Trigger a i p)
          (_hv : 0 < v) (_hd : p ∣ v) (_hl : v ≤ a i), ∃ j, a j = v) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (B : ℕ), ∃ H, ∀ i ≥ H, B < a i) := greedyRules

  obtain ⟨_, cf_diff⟩ :
      (∀ {p r : ℕ} (_hp : p.Prime) (_hp3 : 3 ≤ p) (_hr : r.Prime) (_hne : r ≠ p), ∃ j : ℕ, j ≤ p^2 ∧ (Top (cf r (4*j)) (cf r (4*j+2)) p ∨
            Top (cf r (4*j+2)) (cf r (4*j+3)) p)) ∧
      (∀ {r : ℕ} (_hr : r.Prime) (j : ℕ), (∃ p, InPrimeDifference (cf r (4*j)) (cf r (4*j+2)) p) ∧
          ((∃ p, InPrimeDifference (cf r (4*j+2)) (cf r (4*j+3)) p) ∨ (j=0 ∧ r=3))) := cofactorPattern

  obtain ⟨_, _, _, wait_step, take_step, top_cancel, dominant, _⟩ :
      (∀ (r n : ℕ), cf r (n+1) = cut r (n+1)) ∧
      (∀ {a : ℕ → ℕ} {i v : ℕ}, New a (i+1) v ↔ New a i v ∧ a i ≠ v) ∧
      (∀ {a : ℕ → ℕ} {i q r : ℕ} (_hs : Starts a i q) (_hr : r.Prime) (_hv : a i = r*q), Front a (i+1) q r 0) ∧
      (∀ {a : ℕ → ℕ} {i q r n : ℕ} (_hf : Front a i q r n) (_h : ¬ q ∣ a i), Front a (i+1) q r n) ∧
      (∀ {a : ℕ → ℕ} {i q r n : ℕ} (_hf : Front a i q r n) (_ht : Trigger a i q) (_h : Seq a), a i = cf r (n+1)*q ∧ Front a (i+1) q r (n+1)) ∧
      (∀ {p q x z : ℕ} (_ht : Top x z p) (_hq : q.Prime) (_hne : p ≠ q), Top (x*q) (z*q) p) ∧
      (∀ {a : ℕ → ℕ} {i j q L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hj : j+2 < i+L)
          (_hd : (q ∣ a j ∧ ¬ q ∣ a (j+2)) ∨ (q ∣ a (j+2) ∧ ¬ q ∣ a j)), Trigger a (j+3) q) ∧
      (∀ {a : ℕ → ℕ} {i q r L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hL : 3 ≤ L)
          (_hi : 3 ≤ i) (_hr : r.Prime) (_hv : a i = r*q), Block a i q r 0) := divisionByQ

  obtain ⟨_, _, stock, short_step, _⟩ :
      (∀ (L M : ℕ), ∃ H, ∀ q ≥ H, Pool q L M) ∧
      (∀ {a : ℕ → ℕ} {i k q B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hb : 3 ≤ B)
          (_hk : k < i) (_hv : B*q < a k), ∃ p, Trigger a k p ∧ B < p) ∧
      (∀ {a : ℕ → ℕ} {i j p q L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
          (_hb : 3 ≤ B) (_hm : B ≤ M) (_hp : p.Prime) (_hl : p ≤ B), ∃ v, 0 < v ∧ p ∣ v ∧ New a j v ∧ Short q B v) ∧
      (∀ {a : ℕ → ℕ} {i j p q L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
          (_hb : 3 ≤ B) (_hm : B ≤ M) (_ht : Trigger a j p) (_hl : p ≤ B), Short q B (a j)) ∧
      (∀ {a : ℕ → ℕ} {i j k q t L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
          (_hb : 3 ≤ B) (_hm : B ≤ M) (_ht : Trigger a j t) (_hl : B < t)
          (_hw : i ≤ k) (_hd : t ∣ a k) (_hu : Short q B (a k)), a j < t*q) := unusedNumbers

  have first_product {a : ℕ → ℕ} {i j q t L : ℕ} (h : Seq a) (he : Epoch a i q L) (hj : j < i+L)
      (ht : Trigger a j t) (hne : t ≠ q) (hd : q ∣ a j) : a j = t*q := by
    have hq := he.1.1.1
    obtain ⟨w,hw,hwq,hb⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
    have hlt : w < 2*q := by
      refine lt_of_le_of_ne hb ?_
      intro heq
      have hh := (Nat.prime_dvd_prime_iff_eq hq hw).mp (show q ∣ w by rw [heq];exact dvd_mul_left _ _)
      omega
    have hf : Fresh a j w :=
      ⟨hw,fun n hn hd => hwq.not_ge (he.2 _ (hn.trans hj) w hw hd)⟩
    have hu : a j < t*(2*q) := (via_fresh ht hf).trans_lt (Nat.mul_lt_mul_of_pos_left hlt ht.1.pos)
    obtain ⟨m,hm⟩ := ((Nat.coprime_primes ht.1 hq).mpr hne).mul_dvd_of_dvd_of_dvd ht.2.1 hd
    have hv := pos h j
    rw [hm] at hu hv ⊢
    rw [mul_comm 2 q,←mul_assoc] at hu
    have hh := Nat.lt_of_mul_lt_mul_left hu
    have hh' := Nat.pos_of_mul_pos_left hv
    rw [show m = 1 by omega,mul_one]

  have skip_old {a : ℕ → ℕ} {i j q r t L n : ℕ} (h : Seq a) (he : Epoch a i q L) (hj : j < i+L)
      (hf : Front a j q r n) (ht : Trigger a j t) (hne : t ≠ q)
      (hl : t ≤ cut r n ∨ t = r) : ¬ q ∣ a j := by
    intro hd
    have hu := unused h j
    rw [first_product h he hj ht hne hd,hf _ ht.1.pos] at hu
    omega

  have skip_short {a : ℕ → ℕ} {j q r n : ℕ} (h : Seq a) (hf : Front a j q r n)
      (hb : Short q (cut r n) (a j)) : ¬ q ∣ a j := by
    intro hd
    obtain ⟨m,hm⟩ := hd
    rw [mul_comm] at hm
    have hu := unused h j
    have hp := pos h j
    rw [hm] at hp hu
    have hi := (hf m (Nat.pos_of_mul_pos_right hp)).mp hu
    unfold Short at hb
    rw [hm,←mul_assoc] at hb
    have := Nat.lt_of_mul_lt_mul_right hb
    omega

  have cf_pos {r : ℕ} (hr : r.Prime) (i : ℕ) : 0 < cf r i := by
    have := hr.pos
    unfold cf
    split_ifs <;> omega

  have cf_bound {r t u v : ℕ} (hr : r.Prime) (hu : u < v)
      (ht : Top (cf r u) (cf r v) t) : t ≤ cut r v ∨ (u=0 ∧ t=r) := by
    rcases ht.1.2 with hd|hd
    · by_cases hz : u=0
      · have hh := hd.1
        rw [hz,show cf r 0 = r from if_pos rfl] at hh
        exact Or.inr ⟨hz,(Nat.prime_dvd_prime_iff_eq ht.1.1 hr).mp hh⟩
      have hh := Nat.le_of_dvd (cf_pos hr u) hd.1
      left
      unfold cf at hh
      unfold cut
      split_ifs at * <;> omega
    · have hh := Nat.le_of_dvd (cf_pos hr v) hd.1
      left
      unfold cf at hh
      unfold cut
      split_ifs at * <;> omega

  have cf_trigger {a : ℕ → ℕ} {i j q r t u v L : ℕ} (h : Seq a) (he : Epoch a i q L) (hj : j+3 < i+L)
      (hr : r.Prime) (hrq : r < q) (hu : u < v) (hv : cut r v < q)
      (hl : a j = cf r u*q) (hz : a (j+2) = cf r v*q)
      (hf : Front a (j+3) q r v) (ht : Top (cf r u) (cf r v) t) :
      Trigger a (j+3) t ∧ ¬ q ∣ a (j+3) := by
    have hb := cf_bound hr hu ht
    have hne : t ≠ q := by omega
    have hh : Trigger a (j+3) t := forced h (by
      rw [hl,hz]
      exact top_cancel ht he.1.1.1 hne)
    exact ⟨hh,skip_old h he hj hf hh hne (by omega)⟩

  have short_alt {a : ℕ → ℕ} {i j p q r L M n : ℕ} (h : Seq a) (he : Epoch a i q L) (hs : Pool q L M)
      (hj : j+3 < i+L) (hf : Front a (j+3) q r n)
      (hb : 3 ≤ cut r n) (hm : cut r n ≤ M)
      (hp : p.Prime) (hd : p ∣ a (j+1)) (hl : p ≤ cut r n)
      (ho : ∀ t, ¬ InPrimeDifference (a j) (a (j+2)) t) :
      Short q (cut r n) (a (j+3)) ∧ ¬ q ∣ a (j+3) := by
    obtain ⟨v,hv,hpv,hnew,hb'⟩ := stock h he.1.1 hs hj hb hm hp hl
    have hh := Nat.mul_le_mul_left 2 (alt h ho hp hd hv hpv hnew)
    have hc : Short q (cut r n) (a (j+3)) := hh.trans_lt hb'
    exact ⟨hc,skip_short h hf hc⟩

  have x_step {a : ℕ → ℕ} {i j b q r L : ℕ} (h : Seq a) (he : Epoch a i q L) (hj : b+4 < i+L)
      (hr : r.Prime) (hrq : r < q) (hu : cut r (4*j+3) < q)
      (hb : Block a b q r j) :
      ¬ q ∣ a (b+3) ∧ a (b+4) = cf r (4*j+3)*q ∧ Front a (b+5) q r (4*j+3) ∧
      (∀ t, Top (cf r (4*j)) (cf r (4*j+2)) t → Trigger a (b+3) t) ∧
      ∃ t, Trigger a (b+3) t ∧ (t ≤ cut r (4*j+3) ∨ (j=0 ∧ r=t)) := by
    have hu' : cut r (4*j+2) < q := by unfold cut at *;split_ifs at * <;> omega
    have H (t : ℕ) (ht : Top (cf r (4*j)) (cf r (4*j+2)) t) :=
      cf_trigger h he (show b+3 < i+L by omega) hr hrq (by omega : 4*j < 4*j+2)
        hu' hb.1 hb.2.2.1 hb.2.2.2 ht
    obtain ⟨t,ht⟩ := largest (cf_pos hr _) (cf_pos hr _) (cf_diff hr j).1
    obtain ⟨hx,hnq⟩ := H _ ht
    have hq := dominant (j:=b+1) h he (by omega)
      (Or.inl ⟨by rw [hb.2.1];exact dvd_mul_left _ _,hnq⟩)
    obtain ⟨hf,hff⟩ := take_step (wait_step hb.2.2.2 hnq) hq h
    refine ⟨hnq,hf,hff,fun t ht => (H t ht).1,t,hx,?_⟩
    have := cf_bound hr (by omega : 4*j < 4*j+2) ht
    unfold cut at *
    split_ifs at * <;> omega

  have y_step {a : ℕ → ℕ} {i j b q r L M : ℕ} (h : Seq a) (he : Epoch a i q L) (hs : Pool q L M)
      (hj : b+5 < i+L) (hr : r.Prime) (hrq : r < q)
      (hu : cut r (4*j+3) < q) (hm : cut r (4*j+3) ≤ M)
      (hb : Block a b q r j) (hf : a (b+4) = cf r (4*j+3)*q)
      (hff : Front a (b+5) q r (4*j+3))
      (hx : ∀ t, Top (cf r (4*j)) (cf r (4*j+2)) t → Trigger a (b+3) t) :
      Short q (cut r (4*j+3)) (a (b+5)) ∧ ¬ q ∣ a (b+5) ∧
      ∀ t, Top (cf r (4*j+2)) (cf r (4*j+3)) t → Trigger a (b+5) t := by
    have h3 : 3 ≤ cut r (4*j+3) := by unfold cut;split <;> omega
    have H (t : ℕ) (ht : Top (cf r (4*j+2)) (cf r (4*j+3)) t) :=
      cf_trigger (j:=b+2) h he hj hr hrq (by omega : 4*j+2 < 4*j+3)
        hu hb.2.2.1 hf hff ht
    suffices ho : Short q (cut r (4*j+3)) (a (b+5)) from
      ⟨ho,skip_short h hff ho,fun t ht => (H t ht).1⟩
    ·
      by_cases hoe : ∃ p, InPrimeDifference (cf r (4*j+2)) (cf r (4*j+3)) p
      · obtain ⟨t,ht⟩ := largest (cf_pos hr _) (cf_pos hr _) hoe
        have := cf_bound hr (by omega : 4*j+2 < 4*j+3) ht
        exact short_step h he.1.1 hs hj h3 hm (H _ ht).1 (by omega)
      obtain ⟨rfl,rfl⟩ := (cf_diff hr j).2.resolve_left hoe
      have ht3 : Top 3 2 3 := by
        refine ⟨⟨Nat.prime_three,Or.inl ⟨dvd_refl _,by decide⟩⟩,?_⟩
        intro t ht
        rcases ht.2 with hv|hv
        · exact Nat.le_of_dvd (by decide) hv.1
        · exact (Nat.le_of_dvd (by decide : 0 < 2) hv.1).trans (by decide)
      have hd := (hx 3 (by simpa [cf] using ht3)).2.1
      have hn : ∀ t, ¬ InPrimeDifference (a (b+2)) (a (b+2+2)) t := by
        intro t ht
        rw [hb.2.2.1,hf] at ht
        have hh := ht.1
        rw [InPrimeDifference,hh.dvd_mul,hh.dvd_mul] at ht
        apply hoe
        exact ⟨t,hh,by tauto⟩
      exact (short_alt (j:=b+2) h he hs hj hff h3 hm Nat.prime_three hd h3 hn).1

  exact ⟨@first_product, @skip_old, @short_alt, @x_step, @y_step⟩

/- The third comparison, the restart, and the unconditional recurrence of each odd prime as a selector. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem blockInduction :
    let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
    let Seq (a : ℕ → ℕ) : Prop :=
      a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
    let Trigger (a : ℕ → ℕ) (i p : ℕ) : Prop :=
      p.Prime ∧ p ∣ a i ∧ ∀ v : ℕ, 0 < v → p ∣ v → New a i v → a i ≤ v
    (∀ {a : ℕ → ℕ} {p : ℕ} (_h : Seq a) (_hp : p.Prime) (_hp3 : 3 ≤ p) (B : ℕ), ∃ j ≥ B, Trigger a j p) ∧
    (∀ {a : ℕ → ℕ} {p v : ℕ} (_h : Seq a) (_hp : p.Prime) (_hp3 : 3 ≤ p) (_hv : 0 < v)
        (_hd : p ∣ v), ∃ j, a j = v) := by
  intro New Seq Trigger

  let cf (r i : ℕ) : ℕ := if i = 0 then r else if i < r then i else i+1
  let Top (x z p : ℕ) : Prop := IsGreatest {q : ℕ | InPrimeDifference x z q} p
  let Fresh (a : ℕ → ℕ) (i q : ℕ) : Prop :=
    q.Prime ∧ ∀ j < i, ¬ q ∣ a j
  let Starts (a : ℕ → ℕ) (i q : ℕ) : Prop := Fresh a i q ∧ q ∣ a i
  let Epoch (a : ℕ → ℕ) (i q L : ℕ) : Prop :=
    Starts a i q ∧ ∀ j < i+L, ∀ p : ℕ, p.Prime → p ∣ a j → p ≤ q
  let cut (r n : ℕ) : ℕ := if n < r then n else n+1
  let Front (a : ℕ → ℕ) (i q r n : ℕ) : Prop :=
    ∀ m : ℕ, 0 < m → (New a i (m*q) ↔ cut r n < m ∧ m ≠ r)
  let Block (a : ℕ → ℕ) (i q r j : ℕ) : Prop :=
    a i = cf r (4*j)*q ∧ a (i+1) = cf r (4*j+1)*q ∧
    a (i+2) = cf r (4*j+2)*q ∧ Front a (i+3) q r (4*j+2)
  let Pool (q L M : ℕ) : Prop :=
    ∀ A C : ℕ, 0 < A → A ≤ 2*M+2 → 0 < C → C ≤ 2*M+2 →
      ∃ S : Finset ℕ, L+1 ≤ S.card ∧ ∀ x ∈ S, A*q < C*x ∧ C*x < (A+1)*q ∧
        ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 3
  let Short (q B v : ℕ) : Prop := 2*v < (2*B+1)*q

  obtain ⟨_, largest, _⟩ :
      (∃ a : ℕ → ℕ, Seq a) ∧
      (∀ {x z : ℕ} (_hx : 0 < x) (_hz : 0 < z)
          (_h : ∃ p, InPrimeDifference x z p), ∃ r, IsGreatest {q : ℕ | InPrimeDifference x z q} r) ∧
      (∀ {p y v : ℕ} (_hp : p.Prime) (_hy : p ∣ y) (_hv : p ∣ v) (_h : 0 < v), 1 < Nat.gcd v y) := construction

  obtain ⟨pos, _, _, _, _, forced, _, _, _, _, occur_of_large, eventually_large⟩ :
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), 0 < a i) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a), Function.Injective a) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : i<3), a i = i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), New a i (a i)) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : 3 ≤ i), ∃ p : ℕ, Trigger a i p ∧ ∃ j < i, p ∣ a j) ∧
      (∀ {a : ℕ → ℕ} {n p : ℕ} (_h : Seq a) (_ht : Top (a n) (a (n+2)) p), Trigger a (n+3) p) ∧
      (∀ {a : ℕ → ℕ} {n v p : ℕ} (_h : Seq a)
          (_he : ∀ p, ¬ InPrimeDifference (a n) (a (n+2)) p)
          (_hp : p.Prime) (_hd : p ∣ a (n+1)) (_hv : 0 < v) (_hd' : p ∣ v)
          (_hnew : New a (n+3) v), a (n+3) ≤ v) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_ht : Trigger a i p) (_hv : 0 < v) (_hd : p ∣ v) (_hl : v < a i), ∃ j < i, a j = v) ∧
      (∀ {a : ℕ → ℕ} {i v q : ℕ} (_hf : Fresh a i q) (_hd : q ∣ v), New a i v) ∧
      (∀ {a : ℕ → ℕ} {i p q : ℕ} (_ht : Trigger a i p) (_hf : Fresh a i q), a i ≤ p*q) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_h : Seq a) (_ht : Trigger a i p)
          (_hv : 0 < v) (_hd : p ∣ v) (_hl : v ≤ a i), ∃ j, a j = v) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (B : ℕ), ∃ H, ∀ i ≥ H, B < a i) := greedyRules

  obtain ⟨_, _, _, debut, _, _, _, long_epochs⟩ :
      (∀ {P : ℕ → Prop} (_h : ∃ i, P i), ∃ i, P i ∧ ∀ j < i, ¬ P j) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), 3 ≤ i) ∧
      (∀ {a : ℕ → ℕ} {i j p q : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hj : j < i)
          (_hp : p.Prime) (_hd : p ∣ a j), p < q) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), ∃ r, Trigger a i r ∧ r < q ∧ a i = r*q) ∧
      (∀ {a : ℕ → ℕ} {p : ℕ} (_h : Seq a) (_hp : p.Prime), ∃ i, Starts a i p) ∧
      (∀ {a : ℕ → ℕ} {i j p q : ℕ} (_h : Seq a) (_hp : Starts a i p) (_hq : Starts a j q) (_hlt : p < q), i < j) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), q ≤ i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (L B : ℕ), ∃ i q, B ≤ i ∧ B ≤ q ∧ Epoch a i q L) := firstMultiples

  obtain ⟨cf_force, _⟩ :
      (∀ {p r : ℕ} (_hp : p.Prime) (_hp3 : 3 ≤ p) (_hr : r.Prime) (_hne : r ≠ p), ∃ j : ℕ, j ≤ p^2 ∧ (Top (cf r (4*j)) (cf r (4*j+2)) p ∨
            Top (cf r (4*j+2)) (cf r (4*j+3)) p)) ∧
      (∀ {r : ℕ} (_hr : r.Prime) (j : ℕ), (∃ p, InPrimeDifference (cf r (4*j)) (cf r (4*j+2)) p) ∧
          ((∃ p, InPrimeDifference (cf r (4*j+2)) (cf r (4*j+3)) p) ∨ (j=0 ∧ r=3))) := cofactorPattern

  obtain ⟨cf_succ, _, _, wait_step, take_step, _, dominant, open_block⟩ :
      (∀ (r n : ℕ), cf r (n+1) = cut r (n+1)) ∧
      (∀ {a : ℕ → ℕ} {i v : ℕ}, New a (i+1) v ↔ New a i v ∧ a i ≠ v) ∧
      (∀ {a : ℕ → ℕ} {i q r : ℕ} (_hs : Starts a i q) (_hr : r.Prime) (_hv : a i = r*q), Front a (i+1) q r 0) ∧
      (∀ {a : ℕ → ℕ} {i q r n : ℕ} (_hf : Front a i q r n) (_h : ¬ q ∣ a i), Front a (i+1) q r n) ∧
      (∀ {a : ℕ → ℕ} {i q r n : ℕ} (_hf : Front a i q r n) (_ht : Trigger a i q) (_h : Seq a), a i = cf r (n+1)*q ∧ Front a (i+1) q r (n+1)) ∧
      (∀ {p q x z : ℕ} (_ht : Top x z p) (_hq : q.Prime) (_hne : p ≠ q), Top (x*q) (z*q) p) ∧
      (∀ {a : ℕ → ℕ} {i j q L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hj : j+2 < i+L)
          (_hd : (q ∣ a j ∧ ¬ q ∣ a (j+2)) ∨ (q ∣ a (j+2) ∧ ¬ q ∣ a j)), Trigger a (j+3) q) ∧
      (∀ {a : ℕ → ℕ} {i q r L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hL : 3 ≤ L)
          (_hi : 3 ≤ i) (_hr : r.Prime) (_hv : a i = r*q), Block a i q r 0) := divisionByQ

  obtain ⟨pool_exists, _, _, short_step, shield⟩ :
      (∀ (L M : ℕ), ∃ H, ∀ q ≥ H, Pool q L M) ∧
      (∀ {a : ℕ → ℕ} {i k q B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hb : 3 ≤ B)
          (_hk : k < i) (_hv : B*q < a k), ∃ p, Trigger a k p ∧ B < p) ∧
      (∀ {a : ℕ → ℕ} {i j p q L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
          (_hb : 3 ≤ B) (_hm : B ≤ M) (_hp : p.Prime) (_hl : p ≤ B), ∃ v, 0 < v ∧ p ∣ v ∧ New a j v ∧ Short q B v) ∧
      (∀ {a : ℕ → ℕ} {i j p q L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
          (_hb : 3 ≤ B) (_hm : B ≤ M) (_ht : Trigger a j p) (_hl : p ≤ B), Short q B (a j)) ∧
      (∀ {a : ℕ → ℕ} {i j k q t L M B : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hs : Pool q L M) (_hj : j < i+L)
          (_hb : 3 ≤ B) (_hm : B ≤ M) (_ht : Trigger a j t) (_hl : B < t)
          (_hw : i ≤ k) (_hd : t ∣ a k) (_hu : Short q B (a k)), a j < t*q) := unusedNumbers

  obtain ⟨ascending, jump⟩ :
      (∀ {a : ℕ → ℕ} {i j p : ℕ} (_h : Seq a) (_ht : Trigger a i p) (_hij : i < j) (_hd : p ∣ a j), a i < a j) ∧
      (∀ {a : ℕ → ℕ} {i q r t : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hr : Trigger a i r) (_h3 : 3 ≤ r) (_hrq : r < q)
          (_hv : a i = r*q) (_hx : Trigger a (i+3) r)
          (_hb : ∀ j, i ≤ j → j < i+6 → j ≠ i+3 → a j ≤ r*q)
          (_ht : Trigger a (i+6) t) (_hlt : r < t) (_hd : t ∣ a (i+3)), a (i+6) < t*q) := dyadicExchange

  obtain ⟨first_product, skip_old, short_alt, x_step, y_step⟩ :
      (∀ {a : ℕ → ℕ} {i j q t L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hj : j < i+L)
          (_ht : Trigger a j t) (_hne : t ≠ q) (_hd : q ∣ a j), a j = t*q) ∧
      (∀ {a : ℕ → ℕ} {i j q r t L n : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hj : j < i+L)
          (_hf : Front a j q r n) (_ht : Trigger a j t) (_hne : t ≠ q)
          (_hl : t ≤ cut r n ∨ t = r), ¬ q ∣ a j) ∧
      (∀ {a : ℕ → ℕ} {i j p q r L M n : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hs : Pool q L M)
          (_hj : j+3 < i+L) (_hf : Front a (j+3) q r n)
          (_hb : 3 ≤ cut r n) (_hm : cut r n ≤ M)
          (_hp : p.Prime) (_hd : p ∣ a (j+1)) (_hl : p ≤ cut r n)
          (_ho : ∀ t, ¬ InPrimeDifference (a j) (a (j+2)) t), Short q (cut r n) (a (j+3)) ∧ ¬ q ∣ a (j+3)) ∧
      (∀ {a : ℕ → ℕ} {i j b q r L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hj : b+4 < i+L)
          (_hr : r.Prime) (_hrq : r < q) (_hu : cut r (4*j+3) < q)
          (_hb : Block a b q r j), ¬ q ∣ a (b+3) ∧ a (b+4) = cf r (4*j+3)*q ∧ Front a (b+5) q r (4*j+3) ∧
          (∀ t, Top (cf r (4*j)) (cf r (4*j+2)) t → Trigger a (b+3) t) ∧
          ∃ t, Trigger a (b+3) t ∧ (t ≤ cut r (4*j+3) ∨ (j=0 ∧ r=t))) ∧
      (∀ {a : ℕ → ℕ} {i j b q r L M : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hs : Pool q L M)
          (_hj : b+5 < i+L) (_hr : r.Prime) (_hrq : r < q)
          (_hu : cut r (4*j+3) < q) (_hm : cut r (4*j+3) ≤ M)
          (_hb : Block a b q r j) (_hf : a (b+4) = cf r (4*j+3)*q)
          (_hff : Front a (b+5) q r (4*j+3))
          (_hx : ∀ t, Top (cf r (4*j)) (cf r (4*j+2)) t → Trigger a (b+3) t), Short q (cut r (4*j+3)) (a (b+5)) ∧ ¬ q ∣ a (b+5) ∧
          ∀ t, Top (cf r (4*j+2)) (cf r (4*j+3)) t → Trigger a (b+5) t) := outerComparisons

  have start_jump {a : ℕ → ℕ} {i q r t L : ℕ} (h : Seq a) (he : Epoch a i q L) (hr : Trigger a i r)
      (hrq : r < q) (hv : a i = r*q) (hb : Block a i q r 0)
      (hf : a (i+4) = cf r (4*0+3)*q)
      (hx : Trigger a (i+3) r) (hy : Short q (cut r (4*0+3)) (a (i+5)))
      (hl : cut r (4*0+3) < r) (ht : Trigger a (i+6) t)
      (hmax : Top (a (i+3)) (a (i+5)) t)
      (hne : t ≠ r) (hd : t ∣ a (i+3)) : a (i+6) < t*q := by
    have h3 : 3 < r := by unfold cut at hl;split at hl <;> omega
    have hsmall : a (i+5) < r*q := by
      unfold Short at hy
      have ht' := Nat.mul_le_mul_right q (show 2*cut r (4*0+3)+1 ≤ 2*r by omega)
      rw [mul_assoc 2 r] at ht'
      omega
    have ho : ¬ r ∣ a (i+5) := by
      intro h'
      have ha := ascending h hr (show i < i+5 by omega) h'
      rw [hv] at ha
      omega
    have hrt : r ≤ t := hmax.2 ⟨hr.1,Or.inl ⟨hx.2.1,ho⟩⟩
    refine jump h he.1 hr h3.le hrq hv hx ?_ ht (by omega) hd
    intro k hk hk' hn
    rcases show k=i ∨ k=i+1 ∨ k=i+2 ∨ k=i+4 ∨ k=i+5 by omega with e|e|e|e|e
    · rw [e,hv]
    · rw [e,hb.2.1];apply Nat.mul_le_mul_right;unfold cf;split_ifs <;> omega
    · rw [e,hb.2.2.1];apply Nat.mul_le_mul_right;unfold cf;split_ifs <;> omega
    · rw [e,hf];apply Nat.mul_le_mul_right;unfold cf;split_ifs <;> omega
    · rw [e];exact hsmall.le

  have z_step {a : ℕ → ℕ} {i j b q r L M : ℕ} (h : Seq a) (he : Epoch a i q L) (hs : Pool q L M)
      (hj : b+6 < i+L) (hbi : b = i+7*j) (hr : Trigger a i r)
      (hrq : r < q) (hv : a i = r*q)
      (hm : cut r (4*j+3) ≤ M) (hb : Block a b q r j)
      (hf : a (b+4) = cf r (4*j+3)*q)
      (hff : Front a (b+6) q r (4*j+3))
      (hx : ¬ q ∣ a (b+3)) (hy : ¬ q ∣ a (b+5))
      (hX : ∃ t, Trigger a (b+3) t ∧ (t ≤ cut r (4*j+3) ∨ (j=0 ∧ r=t)))
      (hY : Short q (cut r (4*j+3)) (a (b+5))) : ¬ q ∣ a (b+6) := by
    have h3 : 3 ≤ cut r (4*j+3) := by unfold cut;split <;> omega
    by_cases ho : ∃ t, InPrimeDifference (a (b+3)) (a (b+5)) t
    · obtain ⟨t,ht⟩ := largest (pos h _) (pos h _) ho
      have ht' : Trigger a (b+6) t := forced (n:=b+3) h ht
      have hne : t ≠ q := by
        rintro rfl
        rcases ht.1.2 with hd|hd
        · exact hx hd.1
        exact hy hd.1
      by_cases hold : t ≤ cut r (4*j+3) ∨ t = r
      · exact skip_old h he hj hff ht' hne hold
      push Not at hold
      intro hd
      have htq := first_product h he hj ht' hne hd
      suffices HH : a (b+6) < t*q from HH.ne htq
      rcases ht.1.2 with hdx|hdy
      · obtain ⟨s,hc,hc'⟩ := hX
        by_cases htlow : s ≤ cut r (4*j+3)
        · exact shield h he.1.1 hs hj h3 hm ht' hold.1 (by omega : i ≤ b+3) hdx.1
            (short_step h he.1.1 hs (by omega) h3 hm hc htlow)
        obtain ⟨rfl,rfl⟩ := hc'.resolve_left htlow
        have heq : b = i := by omega
        subst b
        exact start_jump h he hr hrq hv hb hf hc hY (by omega) ht' ht hold.2 hdx.1
      exact shield h he.1.1 hs hj h3 hm ht' hold.1 (by omega : i ≤ b+5) hdy.1 hY
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show cut r (4*j+3) ≠ 1 by omega)
    have hfd : p ∣ a (b+4) := by
      rw [hf,show cf r (4*j+3) = cut r (4*j+3) from cf_succ r (4*j+2)]
      exact dvd_mul_of_dvd_left hpd _
    exact (short_alt (j:=b+3) h he hs hj hff h3 hm hp hfd
      (Nat.le_of_dvd (by omega) hpd) (not_exists.mp ho)).2

  have restart {a : ℕ → ℕ} {i j b q r L : ℕ} (h : Seq a) (he : Epoch a i q L) (hj : b+9 < i+L)
      (hf : a (b+4) = cf r (4*j+3)*q) (hy : ¬ q ∣ a (b+5)) (hz : ¬ q ∣ a (b+6))
      (hff : Front a (b+7) q r (4*j+3)) : Block a (b+7) q r (j+1) := by
    have ht := dominant (j:=b+4) h he (by omega)
      (Or.inl ⟨by rw [hf];exact dvd_mul_left _ _,hz⟩)
    obtain ⟨h1,hf1⟩ := take_step hff ht h
    have ht2 := dominant (j:=b+5) h he (by omega) (Or.inr ⟨ht.2.1,hy⟩)
    obtain ⟨h2,hf2⟩ := take_step hf1 ht2 h
    have ht3 := dominant (j:=b+6) h he (by omega) (Or.inr ⟨ht2.2.1,hz⟩)
    obtain ⟨h3,hf3⟩ := take_step hf2 ht3 h
    unfold Block
    rw [Nat.mul_succ]
    exact ⟨h1,h2,h3,hf3⟩

  have step {a : ℕ → ℕ} {i j b q r L M : ℕ} (h : Seq a) (he : Epoch a i q L) (hs : Pool q L M)
      (hr : Trigger a i r) (hrq : r < q) (hv : a i = r*q)
      (hbi : b = i+7*j) (hj : b+9 < i+L) (hm : 4*j+4 ≤ M) (hMq : M < q)
      (hb : Block a b q r j) :
      Block a (b+7) q r (j+1) ∧
      (∀ t, Top (cf r (4*j)) (cf r (4*j+2)) t → Trigger a (b+3) t) ∧
      (∀ t, Top (cf r (4*j+2)) (cf r (4*j+3)) t → Trigger a (b+5) t) := by
    have hu : cut r (4*j+3) ≤ M := by unfold cut; split <;> omega
    obtain ⟨hx,hf,hff,hux,hX⟩ := x_step (b:=b) h he (by omega) hr.1 hrq (hu.trans_lt hMq) hb
    obtain ⟨hY,hy,huy⟩ := y_step (b:=b) h he hs (by omega) hr.1 hrq (hu.trans_lt hMq) hu hb hf hff hux
    have hw := wait_step hff hy
    have hz := z_step (b:=b) h he hs (by omega) hbi hr hrq hv hu hb hf hw hx hy hX hY
    exact ⟨restart h he hj hf hy hz (wait_step hw hz),hux,huy⟩

  have odd_trigger {a : ℕ → ℕ} {p : ℕ} (h : Seq a) (hp : p.Prime) (hp3 : 3 ≤ p) (B : ℕ) :
      ∃ j ≥ B, Trigger a j p := by
    let L := 7*p^2+10
    let M := 4*p^2+4
    obtain ⟨H,hH⟩ := pool_exists L M
    obtain ⟨i,q,hi,hq,he⟩ := long_epochs h L (H+B+M+4)
    have hs := hH q (by omega)
    obtain ⟨r,hr,hrq,hv⟩ := debut h he.1 (by omega)
    by_cases heq : r = p
    · exact ⟨i,by omega,heq ▸ hr⟩
    obtain ⟨j,hj,ht⟩ := cf_force hp hp3 hr.1 heq
    have HH (k : ℕ) (hk : k ≤ p^2) : Block a (i+7*k) q r k := by
      induction k with
      | zero => simpa using open_block h he (by omega) (by omega) hr.1 hv
      | succ k ih =>
        rw [Nat.mul_succ,← add_assoc]
        exact (step (j:=k) h he hs hr hrq hv rfl (by omega) (by omega) (by omega) (ih (by omega))).1
    have ht' := (step (j:=j) h he hs hr hrq hv rfl (by omega) (by omega) (by omega) (HH j hj)).2
    rcases ht with hx|hy
    · exact ⟨i+7*j+3,by omega,ht'.1 p hx⟩
    exact ⟨i+7*j+5,by omega,ht'.2 p hy⟩

  have odd_multiple {a : ℕ → ℕ} {p v : ℕ} (h : Seq a) (hp : p.Prime) (hp3 : 3 ≤ p) (hv : 0 < v)
      (hd : p ∣ v) : ∃ j, a j = v := by
    obtain ⟨H,hH⟩ := eventually_large h v
    obtain ⟨j,hj,ht⟩ := odd_trigger h hp hp3 H
    exact occur_of_large h ht hv hd (hH j hj).le

  exact ⟨@odd_trigger, @odd_multiple⟩

/- The primes occur in increasing order. Every positive omission is a power of two. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem oddCoverage :
    let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
    let Seq (a : ℕ → ℕ) : Prop :=
      a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
    let Fresh (a : ℕ → ℕ) (i q : ℕ) : Prop :=
      q.Prime ∧ ∀ j < i, ¬ q ∣ a j
    let Starts (a : ℕ → ℕ) (i q : ℕ) : Prop := Fresh a i q ∧ q ∣ a i
    (∀ {a : ℕ → ℕ} {i j : ℕ} (_h : Seq a) (_hij : i < j) (_hi : (a i).Prime) (_hj : (a j).Prime), a i < a j) ∧
    (∀ {a : ℕ → ℕ} {v : ℕ} (_h : Seq a) (_hv : 0 < v) (_ho : ∀ j, a j ≠ v), ∃ k : ℕ, v = 2^k) ∧
    (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), a (i+1) = q) ∧
    (∀ {a : ℕ → ℕ} (_h : Seq a), (∀ v : ℕ, 0 < v → ∃ i, a i = v) ∨
        ∃ k : ℕ, 2 ≤ k ∧ ∀ v : ℕ, 0 < v → ((∀ i, a i ≠ v) ↔ ∃ n ≥ k, v = 2^n)) := by
  intro New Seq Fresh Starts

  let cf (r i : ℕ) : ℕ := if i = 0 then r else if i < r then i else i+1
  let Top (x z p : ℕ) : Prop := IsGreatest {q : ℕ | InPrimeDifference x z q} p
  let Trigger (a : ℕ → ℕ) (i p : ℕ) : Prop :=
    p.Prime ∧ p ∣ a i ∧ ∀ v : ℕ, 0 < v → p ∣ v → New a i v → a i ≤ v
  let Epoch (a : ℕ → ℕ) (i q L : ℕ) : Prop :=
    Starts a i q ∧ ∀ j < i+L, ∀ p : ℕ, p.Prime → p ∣ a j → p ≤ q
  let cut (r n : ℕ) : ℕ := if n < r then n else n+1
  let Front (a : ℕ → ℕ) (i q r n : ℕ) : Prop :=
    ∀ m : ℕ, 0 < m → (New a i (m*q) ↔ cut r n < m ∧ m ≠ r)
  let Block (a : ℕ → ℕ) (i q r j : ℕ) : Prop :=
    a i = cf r (4*j)*q ∧ a (i+1) = cf r (4*j+1)*q ∧
    a (i+2) = cf r (4*j+2)*q ∧ Front a (i+3) q r (4*j+2)

  obtain ⟨_, inject, seed, _, via, _, _, _, _, _, occur_of_large, _⟩ :
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), 0 < a i) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a), Function.Injective a) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : i<3), a i = i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), New a i (a i)) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : 3 ≤ i), ∃ p : ℕ, Trigger a i p ∧ ∃ j < i, p ∣ a j) ∧
      (∀ {a : ℕ → ℕ} {n p : ℕ} (_h : Seq a) (_ht : Top (a n) (a (n+2)) p), Trigger a (n+3) p) ∧
      (∀ {a : ℕ → ℕ} {n v p : ℕ} (_h : Seq a)
          (_he : ∀ p, ¬ InPrimeDifference (a n) (a (n+2)) p)
          (_hp : p.Prime) (_hd : p ∣ a (n+1)) (_hv : 0 < v) (_hd' : p ∣ v)
          (_hnew : New a (n+3) v), a (n+3) ≤ v) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_ht : Trigger a i p) (_hv : 0 < v) (_hd : p ∣ v) (_hl : v < a i), ∃ j < i, a j = v) ∧
      (∀ {a : ℕ → ℕ} {i v q : ℕ} (_hf : Fresh a i q) (_hd : q ∣ v), New a i v) ∧
      (∀ {a : ℕ → ℕ} {i p q : ℕ} (_ht : Trigger a i p) (_hf : Fresh a i q), a i ≤ p*q) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_h : Seq a) (_ht : Trigger a i p)
          (_hv : 0 < v) (_hd : p ∣ v) (_hl : v ≤ a i), ∃ j, a j = v) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (B : ℕ), ∃ H, ∀ i ≥ H, B < a i) := greedyRules

  obtain ⟨first_index, late, before_bound, debut, starts_all, begins_later, _, _⟩ :
      (∀ {P : ℕ → Prop} (_h : ∃ i, P i), ∃ i, P i ∧ ∀ j < i, ¬ P j) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), 3 ≤ i) ∧
      (∀ {a : ℕ → ℕ} {i j p q : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hj : j < i)
          (_hp : p.Prime) (_hd : p ∣ a j), p < q) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), ∃ r, Trigger a i r ∧ r < q ∧ a i = r*q) ∧
      (∀ {a : ℕ → ℕ} {p : ℕ} (_h : Seq a) (_hp : p.Prime), ∃ i, Starts a i p) ∧
      (∀ {a : ℕ → ℕ} {i j p q : ℕ} (_h : Seq a) (_hp : Starts a i p) (_hq : Starts a j q) (_hlt : p < q), i < j) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), q ≤ i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (L B : ℕ), ∃ i q, B ≤ i ∧ B ≤ q ∧ Epoch a i q L) := firstMultiples

  obtain ⟨_, _, front_begin, _, take_step, _, dominant, _⟩ :
      (∀ (r n : ℕ), cf r (n+1) = cut r (n+1)) ∧
      (∀ {a : ℕ → ℕ} {i v : ℕ}, New a (i+1) v ↔ New a i v ∧ a i ≠ v) ∧
      (∀ {a : ℕ → ℕ} {i q r : ℕ} (_hs : Starts a i q) (_hr : r.Prime) (_hv : a i = r*q), Front a (i+1) q r 0) ∧
      (∀ {a : ℕ → ℕ} {i q r n : ℕ} (_hf : Front a i q r n) (_h : ¬ q ∣ a i), Front a (i+1) q r n) ∧
      (∀ {a : ℕ → ℕ} {i q r n : ℕ} (_hf : Front a i q r n) (_ht : Trigger a i q) (_h : Seq a), a i = cf r (n+1)*q ∧ Front a (i+1) q r (n+1)) ∧
      (∀ {p q x z : ℕ} (_ht : Top x z p) (_hq : q.Prime) (_hne : p ≠ q), Top (x*q) (z*q) p) ∧
      (∀ {a : ℕ → ℕ} {i j q L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hj : j+2 < i+L)
          (_hd : (q ∣ a j ∧ ¬ q ∣ a (j+2)) ∨ (q ∣ a (j+2) ∧ ¬ q ∣ a j)), Trigger a (j+3) q) ∧
      (∀ {a : ℕ → ℕ} {i q r L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hL : 3 ≤ L)
          (_hi : 3 ≤ i) (_hr : r.Prime) (_hv : a i = r*q), Block a i q r 0) := divisionByQ

  obtain ⟨_, odd_multiple⟩ :
      (∀ {a : ℕ → ℕ} {p : ℕ} (_h : Seq a) (_hp : p.Prime) (_hp3 : 3 ≤ p) (B : ℕ), ∃ j ≥ B, Trigger a j p) ∧
      (∀ {a : ℕ → ℕ} {p v : ℕ} (_h : Seq a) (_hp : p.Prime) (_hp3 : 3 ≤ p) (_hv : 0 < v)
          (_hd : p ∣ v), ∃ j, a j = v) := blockInduction

  have next_prime {a : ℕ → ℕ} {i q : ℕ} (h : Seq a) (hs : Starts a i q) (hq : 3 < q) : a (i+1) = q := by
    obtain ⟨r,hr,hrq,hv⟩ := debut h hs hq
    have he : Epoch a i q 1 := by
      refine ⟨hs,?_⟩
      intro j hj p hp hd
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt|rfl
      · exact (before_bound h hs.1 hlt hp hd).le
      rw [hv,hp.dvd_mul] at hd
      rcases hd with hd|hd
      · exact (Nat.le_of_dvd hr.1.pos hd).trans hrq.le
      exact Nat.le_of_dvd hs.1.1.pos hd
    have hi := late h hs hq
    have ht := dominant (j:=i-2) h he (by omega)
      (Or.inr ⟨by rw [Nat.sub_add_cancel (by omega : 2 ≤ i)];exact hs.2,hs.1.2 _ (by omega)⟩)
    rw [show i-2+3=i+1 by omega] at ht
    have hh := (take_step (front_begin hs hr.1 hv) ht h).1
    simpa [cf,hr.1.one_lt] using hh

  have prime_order {a : ℕ → ℕ} {i j : ℕ} (h : Seq a) (hij : i < j) (hi : (a i).Prime) (hj : (a j).Prime) :
      a i < a j := by
    have H {k : ℕ} (hk : (a k).Prime) (hl : a k ≤ 3) : k < 3 := by
      have := hk.two_le
      rcases show a k = 2 ∨ a k = 3 by omega with e|e
      · have := inject h (e.trans h.2.1.symm);omega
      have := inject h (e.trans h.2.2.1.symm);omega
    by_cases he : a j ≤ 3
    · have h3 := H hj he
      rw [seed h (show i < 3 by omega),seed h h3]
      omega
    by_cases hl : a i ≤ 3
    · omega
    obtain ⟨s,hs⟩ := starts_all h hi
    obtain ⟨t,ht⟩ := starts_all h hj
    have hi' := inject h (next_prime h hs (by omega))
    have hj' := inject h (next_prime h ht (by omega))
    by_contra! he'
    rcases he'.eq_or_lt with eq|lt
    · exact hij.ne (inject h eq.symm)
    have := begins_later h ht hs lt
    omega

  have missing {a : ℕ → ℕ} {v : ℕ} (h : Seq a) (hv : 0 < v) (ho : ∀ j, a j ≠ v) :
      ∃ k : ℕ, v = 2^k := by
    have hnone (p : ℕ) (hp : p.Prime) (hd : p ∣ v) : p = 2 := by
      by_contra hne
      have := hp.two_le
      obtain ⟨j,hj⟩ := odd_multiple h hp (by omega) hv hd
      exact ho j hj
    clear ho
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases h1 : v = 1
      · exact ⟨0,h1⟩
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
      have := hnone p hp hd
      subst p
      obtain ⟨u,hu⟩ := hd
      obtain ⟨k,hk⟩ := ih u (by omega) (by omega)
        (fun p hp hd => hnone p hp (dvd_trans hd ⟨2,by omega⟩))
      exact ⟨k+1,by rw [pow_succ',← hk,hu]⟩

  have powers_down {a : ℕ → ℕ} {m n : ℕ} (h : Seq a) (hm : m ≤ n) (he : ∃ i, a i = 2^n) : ∃ j, a j = 2^m := by
    obtain ⟨i,hi⟩ := he
    have hle : 2^m ≤ a i := hi.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hm
    cases m with
    | zero => exact ⟨0,by simpa using h.1⟩
    | succ k =>
      have hd : 2 ∣ 2^(k+1) := by rw [pow_succ];exact dvd_mul_left _ _
      by_cases h3 : i < 3
      · rw [seed h h3] at hle
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k+1 by omega)
        norm_num at this
        have h2 : 2^(k+1) = 2 := by omega
        exact ⟨1,h.2.1.trans h2.symm⟩
      obtain ⟨p,hp,_⟩ := via h (by omega : 3 ≤ i)
      have hp' := hp.2.1
      rw [hi] at hp'
      have := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).mp (hp.1.dvd_of_dvd_pow hp')
      subst p
      exact occur_of_large h hp (by positivity) hd hle

  have missing_tail {a : ℕ → ℕ} (h : Seq a) :
      (∀ v : ℕ, 0 < v → ∃ i, a i = v) ∨
      ∃ k : ℕ, 2 ≤ k ∧ ∀ v : ℕ, 0 < v → ((∀ i, a i ≠ v) ↔ ∃ n ≥ k, v = 2^n) := by
    by_cases hh : ∀ v : ℕ, 0 < v → ∃ i, a i = v
    · exact Or.inl hh
    push Not at hh
    obtain ⟨v,hv,ho⟩ := hh
    obtain ⟨e,rfl⟩ := missing h hv ho
    obtain ⟨k,hk,hmin⟩ := first_index (P:=fun n => ∀ i, a i ≠ 2^n) ⟨e,ho⟩
    have hk2 : 2 ≤ k := by
      by_contra! hl
      interval_cases k
      · exact hk 0 (by simpa using h.1)
      exact hk 1 (by simpa using h.2.1)
    refine Or.inr ⟨k,hk2,fun v hv => ⟨fun hu => ?_,?_⟩⟩
    · obtain ⟨n,hn⟩ := missing h hv hu
      exact ⟨n,le_of_not_gt (fun hl => hmin n hl (by rwa [←hn])),hn⟩
    rintro ⟨n,hn,rfl⟩ i he
    obtain ⟨j,hj⟩ := powers_down h hn ⟨i,he⟩
    exact hk j hj

  exact ⟨@prime_order, @missing, @next_prime, @missing_tail⟩

/-- Unconditional conclusions about the actual sequence. If any positive
integer is missing, the entire complement consists of a final segment of
the powers of two. All prime terms are in increasing order in either case. -/
theorem unconditional :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      (∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ j < n+3, a j ≠ v) ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))) ∧
      Function.Injective a ∧ (∀ i, 0 < a i) ∧
      (∀ i j : ℕ, i < j → (a i).Prime → (a j).Prime → a i < a j) ∧
      (∀ p v : ℕ, p.Prime → 3 ≤ p → 0 < v → p ∣ v → ∃ i, a i = v) ∧
      ((∀ v : ℕ, 0 < v → ∃ i, a i = v) ∨
        ∃ k : ℕ, 2 ≤ k ∧ ∀ v : ℕ, 0 < v → ((∀ i, a i ≠ v) ↔ ∃ n ≥ k, v = 2^n)) := by
  obtain ⟨a,h⟩ := construction.1
  exact ⟨a,h.1,h.2.1,h.2.2.1,h.2.2.2,greedyRules.2.1 h,greedyRules.1 h,
    fun _ _ hij hi hj => oddCoverage.1 h hij hi hj,
    fun _ _ hp hp3 hv hd => blockInduction.2 h hp hp3 hv hd,
    oddCoverage.2.2.2 h⟩

/- A sufficiently late 3q opening in the presence of an even omission needs a previously unused odd cofactor before each eligible R. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem evenTest :
    let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
    let Seq (a : ℕ → ℕ) : Prop :=
      a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
    let Fresh (a : ℕ → ℕ) (i q : ℕ) : Prop :=
      q.Prime ∧ ∀ j < i, ¬ q ∣ a j
    let Starts (a : ℕ → ℕ) (i q : ℕ) : Prop := Fresh a i q ∧ q ∣ a i
    (∀ {a : ℕ → ℕ} {i q v R : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q) (_ha : a i = 3*q)
        (_hv : 0 < v) (_hd : 2 ∣ v) (_ho : ∀ j, a j ≠ v)
        (_hvq : v < q) (_hv' : v < a (i+5))
        (_hR : q < R) (_hl : R < 2*q) (_he : 2 ∣ R)
        (_hsm : ∀ p : ℕ, p.Prime → p ∣ R → p ≤ 3), ∃ m : ℕ, q < m ∧ m < R ∧ ¬ 2 ∣ m ∧ New a i (3*m) ∧ a (i+3) = 3*m) := by
  intro New Seq Fresh Starts

  let cf (r i : ℕ) : ℕ := if i = 0 then r else if i < r then i else i+1
  let Top (x z p : ℕ) : Prop := IsGreatest {q : ℕ | InPrimeDifference x z q} p
  let Trigger (a : ℕ → ℕ) (i p : ℕ) : Prop :=
    p.Prime ∧ p ∣ a i ∧ ∀ v : ℕ, 0 < v → p ∣ v → New a i v → a i ≤ v
  let Epoch (a : ℕ → ℕ) (i q L : ℕ) : Prop :=
    Starts a i q ∧ ∀ j < i+L, ∀ p : ℕ, p.Prime → p ∣ a j → p ≤ q
  let cut (r n : ℕ) : ℕ := if n < r then n else n+1
  let Front (a : ℕ → ℕ) (i q r n : ℕ) : Prop :=
    ∀ m : ℕ, 0 < m → (New a i (m*q) ↔ cut r n < m ∧ m ≠ r)
  let Block (a : ℕ → ℕ) (i q r j : ℕ) : Prop :=
    a i = cf r (4*j)*q ∧ a (i+1) = cf r (4*j+1)*q ∧
    a (i+2) = cf r (4*j+2)*q ∧ Front a (i+3) q r (4*j+2)

  obtain ⟨pos, _, seed, unused, via, forced, alt, _, fresh_multiple, _, _, _⟩ :
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), 0 < a i) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a), Function.Injective a) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : i<3), a i = i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), New a i (a i)) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : 3 ≤ i), ∃ p : ℕ, Trigger a i p ∧ ∃ j < i, p ∣ a j) ∧
      (∀ {a : ℕ → ℕ} {n p : ℕ} (_h : Seq a) (_ht : Top (a n) (a (n+2)) p), Trigger a (n+3) p) ∧
      (∀ {a : ℕ → ℕ} {n v p : ℕ} (_h : Seq a)
          (_he : ∀ p, ¬ InPrimeDifference (a n) (a (n+2)) p)
          (_hp : p.Prime) (_hd : p ∣ a (n+1)) (_hv : 0 < v) (_hd' : p ∣ v)
          (_hnew : New a (n+3) v), a (n+3) ≤ v) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_ht : Trigger a i p) (_hv : 0 < v) (_hd : p ∣ v) (_hl : v < a i), ∃ j < i, a j = v) ∧
      (∀ {a : ℕ → ℕ} {i v q : ℕ} (_hf : Fresh a i q) (_hd : q ∣ v), New a i v) ∧
      (∀ {a : ℕ → ℕ} {i p q : ℕ} (_ht : Trigger a i p) (_hf : Fresh a i q), a i ≤ p*q) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_h : Seq a) (_ht : Trigger a i p)
          (_hv : 0 < v) (_hd : p ∣ v) (_hl : v ≤ a i), ∃ j, a j = v) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (B : ℕ), ∃ H, ∀ i ≥ H, B < a i) := greedyRules

  obtain ⟨_, late, before_bound, debut, _, _, _, _⟩ :
      (∀ {P : ℕ → Prop} (_h : ∃ i, P i), ∃ i, P i ∧ ∀ j < i, ¬ P j) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), 3 ≤ i) ∧
      (∀ {a : ℕ → ℕ} {i j p q : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hj : j < i)
          (_hp : p.Prime) (_hd : p ∣ a j), p < q) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), ∃ r, Trigger a i r ∧ r < q ∧ a i = r*q) ∧
      (∀ {a : ℕ → ℕ} {p : ℕ} (_h : Seq a) (_hp : p.Prime), ∃ i, Starts a i p) ∧
      (∀ {a : ℕ → ℕ} {i j p q : ℕ} (_h : Seq a) (_hp : Starts a i p) (_hq : Starts a j q) (_hlt : p < q), i < j) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), q ≤ i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (L B : ℕ), ∃ i q, B ≤ i ∧ B ≤ q ∧ Epoch a i q L) := firstMultiples

  obtain ⟨_, next_new, _, wait_step, take_step, top_cancel, dominant, open_block⟩ :
      (∀ (r n : ℕ), cf r (n+1) = cut r (n+1)) ∧
      (∀ {a : ℕ → ℕ} {i v : ℕ}, New a (i+1) v ↔ New a i v ∧ a i ≠ v) ∧
      (∀ {a : ℕ → ℕ} {i q r : ℕ} (_hs : Starts a i q) (_hr : r.Prime) (_hv : a i = r*q), Front a (i+1) q r 0) ∧
      (∀ {a : ℕ → ℕ} {i q r n : ℕ} (_hf : Front a i q r n) (_h : ¬ q ∣ a i), Front a (i+1) q r n) ∧
      (∀ {a : ℕ → ℕ} {i q r n : ℕ} (_hf : Front a i q r n) (_ht : Trigger a i q) (_h : Seq a), a i = cf r (n+1)*q ∧ Front a (i+1) q r (n+1)) ∧
      (∀ {p q x z : ℕ} (_ht : Top x z p) (_hq : q.Prime) (_hne : p ≠ q), Top (x*q) (z*q) p) ∧
      (∀ {a : ℕ → ℕ} {i j q L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hj : j+2 < i+L)
          (_hd : (q ∣ a j ∧ ¬ q ∣ a (j+2)) ∨ (q ∣ a (j+2) ∧ ¬ q ∣ a j)), Trigger a (j+3) q) ∧
      (∀ {a : ℕ → ℕ} {i q r L : ℕ} (_h : Seq a) (_he : Epoch a i q L) (_hL : 3 ≤ L)
          (_hi : 3 ≤ i) (_hr : r.Prime) (_hv : a i = r*q), Block a i q r 0) := divisionByQ

  obtain ⟨ascending, _⟩ :
      (∀ {a : ℕ → ℕ} {i j p : ℕ} (_h : Seq a) (_ht : Trigger a i p) (_hij : i < j) (_hd : p ∣ a j), a i < a j) ∧
      (∀ {a : ℕ → ℕ} {i q r t : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hr : Trigger a i r) (_h3 : 3 ≤ r) (_hrq : r < q)
          (_hv : a i = r*q) (_hx : Trigger a (i+3) r)
          (_hb : ∀ j, i ≤ j → j < i+6 → j ≠ i+3 → a j ≤ r*q)
          (_ht : Trigger a (i+6) t) (_hlt : r < t) (_hd : t ∣ a (i+3)), a (i+6) < t*q) := dyadicExchange

  obtain ⟨_, _, next_prime, _⟩ :
      (∀ {a : ℕ → ℕ} {i j : ℕ} (_h : Seq a) (_hij : i < j) (_hi : (a i).Prime) (_hj : (a j).Prime), a i < a j) ∧
      (∀ {a : ℕ → ℕ} {v : ℕ} (_h : Seq a) (_hv : 0 < v) (_ho : ∀ j, a j ≠ v), ∃ k : ℕ, v = 2^k) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), a (i+1) = q) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a), (∀ v : ℕ, 0 < v → ∃ i, a i = v) ∨
          ∃ k : ℕ, 2 ≤ k ∧ ∀ v : ℕ, 0 < v → ((∀ i, a i ≠ v) ↔ ∃ n ≥ k, v = 2^n)) := oddCoverage

  have epoch_add {a : ℕ → ℕ} {i q L : ℕ} (he : Epoch a i q L) (hp : ∀ t : ℕ, t.Prime → t ∣ a (i+L) → t ≤ q) :
      Epoch a i q (L+1) := by
    refine ⟨he.1,fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hl|rfl
    · exact he.2 _ hl
    exact hp

  have opening_three {a : ℕ → ℕ} {i q : ℕ} (h : Seq a) (hs : Starts a i q) (hq : 3 < q)
      (hv : a i = 3*q) :
      Epoch a i q 3 ∧ Block a i q 3 0 ∧ Trigger a (i+3) 3 := by
    have he : Epoch a i q 0 :=
      ⟨hs,fun j hj t ht hd => (before_bound h hs.1 hj ht hd).le⟩
    have he1 := epoch_add he (by
      intro t ht hd
      change t ∣ a i at hd
      rw [hv,ht.dvd_mul] at hd
      rcases hd with hd|hd
      · exact (Nat.le_of_dvd (by decide : 0 < 3) hd).trans hq.le
      exact Nat.le_of_dvd hs.1.1.pos hd)
    have ha := next_prime h hs hq
    have he2 := epoch_add he1 (by
      intro t _ hd
      rw [ha] at hd
      exact Nat.le_of_dvd hs.1.1.pos hd)
    have hi := late h hs hq
    have ht := dominant (j:=i-1) h he2 (by omega)
      (Or.inr ⟨by rw [show i-1+2=i+1 by omega,ha],hs.1.2 _ (by omega)⟩)
    rw [show i-1+3=i+2 by omega] at ht
    have hx : a (i+2) ≤ 2*q := by
      apply ht.2.2 _ (by omega) (dvd_mul_left _ _)
      rw [next_new,next_new,ha,hv]
      exact ⟨⟨fresh_multiple hs.1 (dvd_mul_left _ _),by omega⟩,by omega⟩
    have he3 := epoch_add he2 (by
      intro t htp hd
      by_contra! hh
      have hh' := ((Nat.coprime_primes htp hs.1.1).mpr hh.ne').mul_dvd_of_dvd_of_dvd hd ht.2.1
      have hh'' := (Nat.le_of_dvd (pos h _) hh').trans hx
      have := Nat.le_of_mul_le_mul_right hh'' hs.1.1.pos
      omega)
    have hb := open_block h he3 (by decide) hi Nat.prime_three hv
    refine ⟨he3,hb,forced h ?_⟩
    rw [hv,hb.2.2.1]
    apply top_cancel _ hs.1.1 hq.ne
    change Top 3 2 3
    refine ⟨⟨Nat.prime_three,Or.inl ⟨dvd_refl _,by decide⟩⟩,?_⟩
    intro t ht
    rcases ht.2 with hd|hd
    · exact Nat.le_of_dvd (by decide) hd.1
    exact (Nat.le_of_dvd (by decide : 0 < 2) hd.1).trans (by decide)

  have even_open {a : ℕ → ℕ} {i q v : ℕ} (h : Seq a) (hs : Starts a i q) (hq : 3 < q)
      (hv : a i = 3*q) (hx : 2 ∣ a (i+3)) (hu : a (i+3) < 6*q)
      (hm : 0 < v) (hd : 2 ∣ v) (ho : New a (i+5) v) : a (i+5) ≤ v := by
    obtain ⟨he,hb,ht⟩ := opening_three h hs hq hv
    have h6 : 6 ∣ a (i+3) := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hx ht.2.1
    obtain ⟨k,hk⟩ := h6
    have hkq : k < q := by omega
    have hp := pos h (i+3)
    have he4 := epoch_add he (by
      intro t htp htd
      rw [hk,show 6=2*3 by decide,htp.dvd_mul,htp.dvd_mul] at htd
      rcases htd with (htd|htd)|htd
      · exact (Nat.le_of_dvd (by decide : 0 < 2) htd).trans (by omega)
      · exact (Nat.le_of_dvd (by decide : 0 < 3) htd).trans hq.le
      exact (Nat.le_of_dvd (by omega : 0 < k) htd).trans hkq.le)
    have hnq : ¬ q ∣ a (i+3) := by
      rw [hk,hs.1.1.dvd_mul,show 6=2*3 by decide,hs.1.1.dvd_mul]
      rintro ((hd|hd)|hd)
      · exact (show 2 < q by omega).not_ge (Nat.le_of_dvd (by decide) hd)
      · exact hq.not_ge (Nat.le_of_dvd (by decide) hd)
      exact hkq.not_ge (Nat.le_of_dvd (by omega) hd)
    have ht4 := dominant (j:=i+1) h he4 (by omega)
      (Or.inl ⟨by rw [hb.2.1];exact dvd_mul_left _ _,hnq⟩)
    have hf := (take_step (wait_step hb.2.2.2 hnq) ht4 h).1
    refine alt (n:=i+2) h ?_ Nat.prime_two hx hm hd ho
    intro p hdiff
    rw [hb.2.2.1,hf] at hdiff
    change InPrimeDifference (2*q) (4*q) p at hdiff
    have hpp := hdiff.1
    rw [InPrimeDifference,hpp.dvd_mul,hpp.dvd_mul,show 4=2*2 by decide,hpp.dvd_mul] at hdiff
    tauto

  have pending_three {a : ℕ → ℕ} {i q v R : ℕ} (h : Seq a) (hv : 0 < v) (hd : 2 ∣ v) (ho : ∀ j, a j ≠ v)
      (hvq : v < q) (hq : 3 < q) (ha : a i = 3*q)
      (hR : q < R) (hsm : ∀ p : ℕ, p.Prime → p ∣ R → p ≤ 3) :
      New a i (3*R) := by
    intro k hk he
    have hk3 : 3 ≤ k := by
      by_contra! hk'
      rw [seed h hk'] at he
      omega
    obtain ⟨t,ht,_⟩ := via h hk3
    have ht2 := ht.1.two_le
    have hh : t ≤ 3 := by
      have htd := ht.2.1
      rw [he,ht.1.dvd_mul] at htd
      rcases htd with hd'|hd'
      · exact Nat.le_of_dvd (by decide) hd'
      exact hsm _ ht.1 hd'
    rcases show t=2 ∨ t=3 by omega with rfl|rfl
    · have := ht.2.2 _ hv hd (fun n _ => ho n)
      omega
    have := ascending h ht hk (by rw [ha];exact dvd_mul_right _ _)
    omega

  have layer {a : ℕ → ℕ} {i q v R : ℕ} (h : Seq a) (hs : Starts a i q) (hq : 3 < q) (ha : a i = 3*q)
      (hv : 0 < v) (hd : 2 ∣ v) (ho : ∀ j, a j ≠ v)
      (hvq : v < q) (hv' : v < a (i+5))
      (hR : q < R) (hl : R < 2*q) (he : 2 ∣ R)
      (hsm : ∀ p : ℕ, p.Prime → p ∣ R → p ≤ 3) :
      ∃ m : ℕ, q < m ∧ m < R ∧ ¬ 2 ∣ m ∧ New a i (3*m) ∧ a (i+3) = 3*m := by
    obtain ⟨_,hb,ht⟩ := opening_three h hs hq ha
    have hn := pending_three h hv hd ho hvq hq ha hR hsm
    have hnew : New a (i+3) (3*R) := by
      rw [next_new,next_new,next_new,ha,hb.2.1,hb.2.2.1]
      change ((New a i (3*R) ∧ 3*q ≠ 3*R) ∧ 1*q ≠ 3*R) ∧ 2*q ≠ 3*R
      exact ⟨⟨⟨hn,by omega⟩,by omega⟩,by omega⟩
    have hu := ht.2.2 (3*R) (by omega) (dvd_mul_right _ _) hnew
    have hx : ¬ 2 ∣ a (i+3) := fun hx =>
      hv'.not_ge (even_open h hs hq ha hx (by omega) hv hd (fun j _ => ho j))
    obtain ⟨r,hr,hrq,heq⟩ := debut h hs hq
    have hr3 : r = 3 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (heq.symm.trans ha)
    subst r
    have hlt := ascending h hr (by omega : i < i+3) ht.2.1
    obtain ⟨m,hm⟩ := ht.2.1
    have hm2 : ¬ 2 ∣ m := fun h' => hx (by rw [hm];exact dvd_mul_of_dvd_right h' _)
    have hne : m ≠ R := by rintro rfl;exact hm2 he
    refine ⟨m,by omega,by omega,hm2,?_,hm⟩
    rw [←hm]
    exact fun j hj => unused h (i+3) j (by omega)

  exact @layer

/- Apply the two hypotheses to rule out such an omission. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem coverage :
    let New (a : ℕ → ℕ) (i v : ℕ) : Prop := ∀ k < i, a k ≠ v
    let Seq (a : ℕ → ℕ) : Prop :=
      a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ New a (n+3) v ∧
        AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))
    (∀ {a : ℕ → ℕ} {v : ℕ} (_h : Seq a) (_h1 : H1) (_h2 : H2) (_hv : 0 < v), ∃ j, a j = v) := by
  intro New Seq

  let Top (x z p : ℕ) : Prop := IsGreatest {q : ℕ | InPrimeDifference x z q} p
  let Trigger (a : ℕ → ℕ) (i p : ℕ) : Prop :=
    p.Prime ∧ p ∣ a i ∧ ∀ v : ℕ, 0 < v → p ∣ v → New a i v → a i ≤ v
  let Fresh (a : ℕ → ℕ) (i q : ℕ) : Prop :=
    q.Prime ∧ ∀ j < i, ¬ q ∣ a j
  let Starts (a : ℕ → ℕ) (i q : ℕ) : Prop := Fresh a i q ∧ q ∣ a i
  let Epoch (a : ℕ → ℕ) (i q L : ℕ) : Prop :=
    Starts a i q ∧ ∀ j < i+L, ∀ p : ℕ, p.Prime → p ∣ a j → p ≤ q

  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, eventually_large⟩ :
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), 0 < a i) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a), Function.Injective a) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : i<3), a i = i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (i : ℕ), New a i (a i)) ∧
      (∀ {a : ℕ → ℕ} {i : ℕ} (_h : Seq a) (_hi : 3 ≤ i), ∃ p : ℕ, Trigger a i p ∧ ∃ j < i, p ∣ a j) ∧
      (∀ {a : ℕ → ℕ} {n p : ℕ} (_h : Seq a) (_ht : Top (a n) (a (n+2)) p), Trigger a (n+3) p) ∧
      (∀ {a : ℕ → ℕ} {n v p : ℕ} (_h : Seq a)
          (_he : ∀ p, ¬ InPrimeDifference (a n) (a (n+2)) p)
          (_hp : p.Prime) (_hd : p ∣ a (n+1)) (_hv : 0 < v) (_hd' : p ∣ v)
          (_hnew : New a (n+3) v), a (n+3) ≤ v) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_ht : Trigger a i p) (_hv : 0 < v) (_hd : p ∣ v) (_hl : v < a i), ∃ j < i, a j = v) ∧
      (∀ {a : ℕ → ℕ} {i v q : ℕ} (_hf : Fresh a i q) (_hd : q ∣ v), New a i v) ∧
      (∀ {a : ℕ → ℕ} {i p q : ℕ} (_ht : Trigger a i p) (_hf : Fresh a i q), a i ≤ p*q) ∧
      (∀ {a : ℕ → ℕ} {i v p : ℕ} (_h : Seq a) (_ht : Trigger a i p)
          (_hv : 0 < v) (_hd : p ∣ v) (_hl : v ≤ a i), ∃ j, a j = v) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (B : ℕ), ∃ H, ∀ i ≥ H, B < a i) := greedyRules

  obtain ⟨_, _, _, debut, _, _, cofactor_full, _⟩ :
      (∀ {P : ℕ → Prop} (_h : ∃ i, P i), ∃ i, P i ∧ ∀ j < i, ¬ P j) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), 3 ≤ i) ∧
      (∀ {a : ℕ → ℕ} {i j p q : ℕ} (_h : Seq a) (_hf : Fresh a i q) (_hj : j < i)
          (_hp : p.Prime) (_hd : p ∣ a j), p < q) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), ∃ r, Trigger a i r ∧ r < q ∧ a i = r*q) ∧
      (∀ {a : ℕ → ℕ} {p : ℕ} (_h : Seq a) (_hp : p.Prime), ∃ i, Starts a i p) ∧
      (∀ {a : ℕ → ℕ} {i j p q : ℕ} (_h : Seq a) (_hp : Starts a i p) (_hq : Starts a j q) (_hlt : p < q), i < j) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), q ≤ i+1) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a) (L B : ℕ), ∃ i q, B ≤ i ∧ B ≤ q ∧ Epoch a i q L) := firstMultiples

  obtain ⟨_, missing, _, _⟩ :
      (∀ {a : ℕ → ℕ} {i j : ℕ} (_h : Seq a) (_hij : i < j) (_hi : (a i).Prime) (_hj : (a j).Prime), a i < a j) ∧
      (∀ {a : ℕ → ℕ} {v : ℕ} (_h : Seq a) (_hv : 0 < v) (_ho : ∀ j, a j ≠ v), ∃ k : ℕ, v = 2^k) ∧
      (∀ {a : ℕ → ℕ} {i q : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q), a (i+1) = q) ∧
      (∀ {a : ℕ → ℕ} (_h : Seq a), (∀ v : ℕ, 0 < v → ∃ i, a i = v) ∨
          ∃ k : ℕ, 2 ≤ k ∧ ∀ v : ℕ, 0 < v → ((∀ i, a i ≠ v) ↔ ∃ n ≥ k, v = 2^n)) := oddCoverage

  obtain layer :
      (∀ {a : ℕ → ℕ} {i q v R : ℕ} (_h : Seq a) (_hs : Starts a i q) (_hq : 3 < q) (_ha : a i = 3*q)
          (_hv : 0 < v) (_hd : 2 ∣ v) (_ho : ∀ j, a j ≠ v)
          (_hvq : v < q) (_hv' : v < a (i+5))
          (_hR : q < R) (_hl : R < 2*q) (_he : 2 ∣ R)
          (_hsm : ∀ p : ℕ, p.Prime → p ∣ R → p ≤ 3), ∃ m : ℕ, q < m ∧ m < R ∧ ¬ 2 ∣ m ∧ New a i (3*m) ∧ a (i+3) = 3*m) := evenTest

  have covers {a : ℕ → ℕ} {v : ℕ} (h : Seq a) (h1 : H1) (h2 : H2) (hv : 0 < v) : ∃ j, a j = v := by
    by_contra! ho
    have hd : 2 ∣ v := by
      obtain ⟨k,hk⟩ := missing h hv ho
      cases k with
      | zero => exact False.elim (ho 0 (by simpa [hk] using h.1))
      | succ k => rw [hk,pow_succ];exact dvd_mul_left _ _
    obtain ⟨H,hH⟩ := eventually_large h v
    obtain ⟨B,hB⟩ := h1 a h.1 h.2.1 h.2.2.1 h.2.2.2
    obtain ⟨i,q,R,hq,hp,hf,hdq,hR,hl,he,hsm,hpg,hodd⟩ :=
      h2 a h.1 h.2.1 h.2.2.1 h.2.2.2 (B+H+v+3)
    have hs : Starts a i q := ⟨⟨hp,hf⟩,hdq⟩
    have hi := cofactor_full h hs (by omega)
    have ha := hB i q R (by omega) hp hf hdq hR hl he hsm hpg
    obtain ⟨r,hr,_,heq⟩ := debut h hs (by omega)
    have hr3 := Nat.le_of_mul_le_mul_right (heq.symm.le.trans ha) hp.pos
    have hr2 := hr.1.two_le
    rcases show r = 2 ∨ r = 3 by omega with rfl|rfl
    · have := hr.2.2 _ hv hd (fun n _ => ho n)
      omega
    obtain ⟨m,hm,hm',hm2,hnew,_⟩ := layer h hs (by omega) heq hv hd ho
      (by omega) (hH (i+5) (by omega)) hR hl he hsm
    obtain ⟨j,hj,hjm⟩ := hodd m hm hm' hm2
    exact hnew j hj hjm

  exact @covers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361133.main := by
  intro h1 h2
  obtain ⟨a,h⟩ := construction.1
  refine ⟨a,h.1,h.2.1,h.2.2.1,h.2.2.2,⟨fun i _ => greedyRules.1 h i,(greedyRules.2.1 h).injOn,?_⟩,
    fun _ _ hij hi hj => oddCoverage.1 h hij hi hj⟩
  intro v hv
  obtain ⟨i,hi⟩ := coverage h h1 h2 (show 0 < v from hv)
  exact ⟨i,Set.mem_univ _,hi⟩

end OMA.R_oeis_a361133_R1
