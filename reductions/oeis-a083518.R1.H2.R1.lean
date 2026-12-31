import OMAReductions.R_oeis_a083518_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a083518_R1_H2_R1
open OMA.S_oeis_a083518 Finset
open scoped Classical

/-- The sieve always has survivors, even with one specified prime value. -/
def H1 : Prop :=
  ∀ s : List ℕ, IsPrefix s → ∀ x ∈ s, ∀ B : ℕ,
    ∃ m : ℕ, B ≤ m ∧ (∀ y ∈ s, y < m) ∧ (x*m+2).Prime ∧
      ∀ y ∈ s, B < (y*m+2).minFac

/-- Convergence at some prefix of the reciprocal series of least survivors.
H1 ensures that a function f with the displayed property exists. -/
def H2 : Prop :=
  ∃ s : List ℕ, IsPrefix s ∧ ∃ x ∈ s, ∀ f : ℕ → ℕ,
    (∀ B : ℕ, IsLeast {m : ℕ | B ≤ m ∧ (∀ y ∈ s, y < m) ∧ (x*m+2).Prime ∧
      ∀ y ∈ s, B < (y*m+2).minFac} (f B)) →
    Summable (fun B => 1 / (f B : ℝ))

lemma three {s : List ℕ} (hs : IsPrefix s) : 3 ∈ s := by
  induction hs with
  | base => simp
  | step _ _ ih => exact List.mem_append_left _ ih

lemma entries {s : List ℕ} (hs : IsPrefix s) :
    ∀ y ∈ s, 3 ≤ y ∧ Odd y := by
  induction hs with
  | base => simp; decide
  | @step s m h hm ih =>
    have hl : 3 < m := hm.1.1 3 (three h)
    have hp := hm.1.2 3 (three h)
    have ho := hp.odd_of_ne_two (by omega)
    have hmo : Odd m := by
      apply Nat.odd_iff.mpr
      rw [Nat.odd_iff] at ho
      omega
    intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact ih y hy
    · rw [List.mem_singleton.mp hy]
      exact ⟨hl.le,hmo⟩

/-- Dirichlet in the class 2 modulo x times the product of the odd
sieving primes. The multiplier m is odd and divisible by every one of
these primes. The lower endpoint L is arbitrary. -/
theorem escape {s : List ℕ} (hs : IsPrefix s) {x : ℕ} (hx : x ∈ s) (B L : ℕ) :
    ∃ m : ℕ, L < m ∧ (x*m+2).Prime ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B → p ∣ m) ∧
      ∀ y ∈ s, B < (y*m+2).minFac := by
  let T := (range (B+1)).filter fun p => p.Prime ∧ p ≠ 2
  let D := ∏ p ∈ T, p
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun _ h => (mem_filter.mp h).2.1.ne_zero
  obtain ⟨hl,ho⟩ := entries hs x hx
  have hcop : Nat.Coprime 2 (x*D) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_prod_right_iff]
    refine ⟨Nat.coprime_two_left.mpr ho, ?_⟩
    intro p hp
    obtain ⟨_,hprime,hp2⟩ := mem_filter.mp hp
    exact Nat.coprime_two_left.mpr (hprime.odd_of_ne_two hp2)
  obtain ⟨q,hq,hprime,he⟩ := Nat.forall_exists_prime_gt_and_modEq (x*L+2)
    (by exact Nat.mul_ne_zero (by omega) hD) hcop
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : 2 ≤ q)).mp he.symm
  let m := D*k
  have heq : x*m+2 = q := by
    unfold m
    rw [← mul_assoc, ← hk]
    omega
  have hm : L < m := lt_of_mul_lt_mul_left' (show x*L < x*m by omega)
  have hodd : Odd m := by
    have hqodd := hprime.odd_of_ne_two (by omega)
    rw [← heq, Nat.odd_iff] at hqodd
    exact (Nat.odd_mul.mp (Nat.odd_iff.mpr (show x*m%2 = 1 by omega))).2
  have hall (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hle : p ≤ B) : p ∣ m := by
    have h : p ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hp2⟩
    exact dvd_mul_of_dvd_left (show p ∣ D from dvd_prod_of_mem id h) k
  refine ⟨m, hm, heq.symm ▸ hprime, hall, ?_⟩
  intro y hy
  by_contra! hle
  let p := (y*m+2).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdiv : p ∣ y*m+2 := Nat.minFac_dvd _
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hdiv
    have hodd' := ((entries hs y hy).2.mul hodd).add_even (by decide : Even 2)
    exact Nat.not_even_iff_odd.mpr hodd' (even_iff_two_dvd.mpr hdiv)
  have hd := (Nat.dvd_add_right (dvd_mul_of_dvd_right (hall p hp hp2 hle) y)).mp hdiv
  exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm

theorem survivors : H1 := by
  intro s hs x hx B
  obtain ⟨m,hl,hp,_,hr⟩ := escape hs hx B (B+s.sum)
  exact ⟨m, by omega, fun y hy => lt_of_le_of_lt (List.le_sum_of_mem hy) (by omega), hp, hr⟩

/-- An unbounded sequence of m with f([0,m]) ⊆ [1,m] forces divergence:
each such m contributes at least 1/2 on its upper half. -/
lemma window (f : ℕ → ℕ) (hpos : ∀ i, 0 < f i)
    (hs : Summable (fun B => 1 / (f B : ℝ))) :
    ∃ N : ℕ, ∀ m > N, ¬ ∀ i ≤ m, f i ≤ m := by
  obtain ⟨s, h⟩ := summable_iff_vanishing_norm.mp hs (1/2) (by norm_num)
  refine ⟨2*(s.sup id + 1), ?_⟩
  intro m hm hle
  let I := Icc (m/2) m
  have hd : Disjoint I s := by
    refine disjoint_left.mpr ?_
    intro i hi his
    have hu : i ≤ s.sup id := Finset.le_sup (f := id) his
    have := (mem_Icc.mp hi).1
    omega
  have hsmall := h I hd
  have hsum : ∑ _i ∈ I, 1/(m:ℝ) ≤ ∑ i ∈ I, 1/(f i:ℝ) :=
    sum_le_sum fun i hi => one_div_le_one_div_of_le
      (by exact_mod_cast hpos i) (by exact_mod_cast hle i (mem_Icc.mp hi).2)
  have hc : m ≤ 2*I.card := by
    unfold I
    rw [Nat.card_Icc]
    omega
  rw [sum_const, nsmul_eq_mul] at hsum
  have hlow : (1:ℝ)/2 ≤ (I.card:ℝ) * (1/(m:ℝ)) := by
    rw [← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (by exact_mod_cast (show 0 < m by omega) : 0 < (m:ℝ))).mpr
    have hc' : (m:ℝ) ≤ 2*(I.card:ℝ) := by exact_mod_cast hc
    linarith
  rw [Real.norm_eq_abs] at hsmall
  exact hsmall.not_ge (hlow.trans (hsum.trans (le_abs_self _)))

lemma size {s : List ℕ} (hs : IsPrefix s) {m : ℕ} (hf : CanFollow s m) :
    s.length < m := by
  induction hs generalizing m with
  | base => simpa using (show 1 < m from lt_trans (by decide) (hf.1 3 (by simp)))
  | @step s x _ hx ih =>
    have := ih hx.1
    have := hf.1 x (by simp)
    simp only [List.length_append, List.length_singleton]
    omega

lemma unique {s t : List ℕ} (hs : IsPrefix s) (ht : IsPrefix t)
    (hlen : s.length = t.length) : s = t := by
  induction hs generalizing t with
  | base =>
    cases ht with
    | base => rfl
    | @step t x h _ =>
      have hne : t ≠ [] := List.ne_nil_of_mem (three h)
      simp [hne] at hlen
  | @step s x h hx ih =>
    cases ht with
    | base =>
      have hne : s ≠ [] := List.ne_nil_of_mem (three h)
      simp [hne] at hlen
    | @step t y ht hy =>
      have he := ih ht (by simpa using hlen)
      subst t
      rw [hx.unique hy]

lemma nested {s t : List ℕ} (hs : IsPrefix s) (ht : IsPrefix t)
    (hle : s.length ≤ t.length) : ∀ y ∈ s, y ∈ t := by
  induction ht with
  | base =>
    have hp := List.length_pos_of_mem (three hs)
    simp only [List.length_cons, List.length_nil] at hle
    rw [unique hs .base (by simp; omega)]
    exact fun _ h => h
  | @step t m ht hm ih =>
    rcases hle.eq_or_lt with he|hl
    · rw [unique hs (.step ht hm) he]
      exact fun _ h => h
    simp only [List.length_append, List.length_singleton] at hl
    exact fun y hy => List.mem_append_left _ (ih (by omega) y hy)

lemma bounded {s : List ℕ} (hs : IsPrefix s) (N : ℕ)
    (h : ∀ m, CanFollow s m → m ≤ N) : OMA.R_oeis_a083518_R1.H2 := by
  refine ⟨2*(s.length+N+1)+1, by omega, ?_⟩
  intro t ht
  cases ht with
  | base => simp
  | @step t m ht hm =>
    simp only [List.length_append, List.length_singleton]
    by_cases hl : s.length ≤ t.length
    · have hi := nested hs ht hl
      have hu := h m ⟨fun y hy => hm.1.1 y (hi y hy), fun y hy => hm.1.2 y (hi y hy)⟩
      have := size ht hm.1
      omega
    · omega

theorem main : H1 → H2 → OMA.R_oeis_a083518_R1.H2 := by
  intro h1 h2
  obtain ⟨s,hs,x,hx,hsum⟩ := h2
  let f := fun B => Nat.find (h1 s hs x hx B)
  have hf : ∀ B : ℕ, IsLeast {m : ℕ | B ≤ m ∧ (∀ y ∈ s, y < m) ∧ (x*m+2).Prime ∧
      ∀ y ∈ s, B < (y*m+2).minFac} (f B) :=
    fun B => Nat.isLeast_find (h1 s hs x hx B)
  have hp (B : ℕ) : 0 < f B := lt_trans (by decide) ((hf B).1.2.1 3 (three hs))
  obtain ⟨N,hN⟩ := window f hp (hsum f hf)
  apply bounded hs N
  intro m hm
  by_contra! hgt
  apply hN m hgt
  intro i hi
  apply (hf i).2
  refine ⟨hi,hm.1,hm.2 x hx,?_⟩
  intro y hy
  rw [(hm.2 y hy).minFac_eq]
  have hy1 : 0 < y := lt_of_lt_of_le (by decide) (entries hs y hy).1
  have := Nat.le_mul_of_pos_left m hy1
  omega

lemma terminal (h : OMA.R_oeis_a083518_R1.H2) :
    ∃ s, IsPrefix s ∧ ∀ m, ¬ CanFollow s m := by
  obtain ⟨N,_,hu⟩ := h
  let S := {n : ℕ | ∃ s, IsPrefix s ∧ s.length = n}
  have hn : S.Nonempty := ⟨1,[3],.base,rfl⟩
  have hb : BddAbove S := by
    refine ⟨N,?_⟩
    rintro n ⟨s,hs,rfl⟩
    exact hu s hs
  obtain ⟨s,hs,hlen⟩ := Nat.sSup_mem hn hb
  refine ⟨s,hs,?_⟩
  intro m hm
  have he : ∃ k, CanFollow s k := ⟨m,hm⟩
  have hl : (s ++ [Nat.find he]).length ≤ sSup S :=
    le_csSup hb ⟨_,.step hs (Nat.isLeast_find he),rfl⟩
  simp only [List.length_append, List.length_singleton] at hl
  omega

/-- At a terminal prefix a surviving multiplier has a composite value,
so one of the values is at least the square of the next integer after B. -/
lemma quadratic {s : List ℕ} (hs : IsPrefix s) (ht : ∀ m, ¬ CanFollow s m)
    {m B : ℕ} (hgt : ∀ y ∈ s, y < m) (hr : ∀ y ∈ s, B < (y*m+2).minFac) :
    (B+1)^2 ≤ (s.sum+2)*m := by
  have hbad : ¬ ∀ y ∈ s, (y*m+2).Prime := fun h => ht m ⟨hgt,h⟩
  push Not at hbad
  obtain ⟨y,hy,hc⟩ := hbad
  calc
    (B+1)^2 ≤ (y*m+2).minFac^2 := Nat.pow_le_pow_left (hr y hy) 2
    _ ≤ y*m+2 := Nat.minFac_sq_le_self (by omega) hc
    _ ≤ (s.sum+2)*m := by
      rw [add_mul]
      have := Nat.mul_le_mul_right m (List.le_sum_of_mem hy)
      have := hgt 3 (three hs)
      omega

theorem exact_criterion : OMA.R_oeis_a083518_R1.H2 ↔ H2 := by
  refine ⟨?_, main survivors⟩
  intro h
  obtain ⟨s,hs,ht⟩ := terminal h
  refine ⟨s,hs,3,three hs,?_⟩
  intro f hf
  have hser : Summable (fun B : ℕ => 1 / ((↑(B+1 : ℕ) : ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      (i := fun B : ℕ => B+1) (by intro i j h; exact Nat.succ.inj h)
  refine Summable.of_nonneg_of_le (fun i => by positivity) ?_
    (hser.mul_left ((s.sum+2:ℕ):ℝ))
  intro B
  have hm : 0 < f B := lt_trans (by decide) ((hf B).1.2.1 3 (three hs))
  have he := quadratic hs ht ((hf B).1.2.1) ((hf B).1.2.2.2)
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast he

/-- There is no local obstruction at any prime, independently of the prefix length. -/
theorem admissible {s : List ℕ} (hs : IsPrefix s) (p : ℕ) (hp : p.Prime) :
    ∃ m : ℕ, ∀ y ∈ s, ¬ p ∣ y*m+2 := by
  by_cases he : p = 2
  · subst p
    refine ⟨1,?_⟩
    intro y hy hd
    rw [mul_one] at hd
    exact Nat.not_even_iff_odd.mpr ((entries hs y hy).2.add_even (by decide : Even 2))
      (even_iff_two_dvd.mpr hd)
  · refine ⟨0,?_⟩
    intro y _ hd
    rw [mul_zero, zero_add] at hd
    exact he ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm

/-- Caution on the direction of the conjecture: the special case of Dickson
for linear forms y*m+2 would refute both finiteness and the series condition. -/
theorem dickson_obstruction
    (hd : ∀ s : List ℕ, (∀ y ∈ s, 0 < y) →
      (∀ p : ℕ, p.Prime → ∃ m : ℕ, ∀ y ∈ s, ¬ p ∣ y*m+2) →
      ∀ L : ℕ, ∃ m > L, ∀ y ∈ s, (y*m+2).Prime) :
    ¬ OMA.R_oeis_a083518_R1.H2 ∧ ¬ H2 := by
  have hn : ¬ OMA.R_oeis_a083518_R1.H2 := by
    intro h
    obtain ⟨s,hs,ht⟩ := terminal h
    obtain ⟨m,hm,hp⟩ := hd s
      (fun y hy => lt_of_lt_of_le (by decide) (entries hs y hy).1) (admissible hs) s.sum
    exact ht m ⟨fun y hy => lt_of_le_of_lt (List.le_sum_of_mem hy) hm,hp⟩
  exact ⟨hn,fun h => hn (exact_criterion.mpr h)⟩

end OMA.R_oeis_a083518_R1_H2_R1
