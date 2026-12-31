import OMAReductions.R_oeis_a053403_R1

-- Credit: @planet-poler-egion, with Codex (GPT-6.3 Astra Persistent Standard).
-- A053403 by R. Keith Dennis. Formal statement by @Dugongue.
-- Parent: @diptobiswas, reduction R1 (PR #150091).
-- Binary continued logarithms: Gosper. Compare Shallit, Integers 20 (2020),
-- A69, Theorems 3-4. For the conductor we use Mathlib's frobeniusNumber_pair.

/-!
# One hit in place of a tail for mixed prime rays

We first cover p = 2 completely. Every coprime pair 0 < a ≤ b ≤ 2^m
has a common dyadic multiple in P, with exponent at most m(m−1)/2.
The proof uses the continued logarithm of b/a and tracks the scalar lost
when the numerator of the fraction is odd. The total number of divisions
is at most m(m−1)/2+1 (m ≥ 1), as recorded by the generic word lemma.

For odd p we need just two coprime attained exponents if p itself is missing,
plus one hit on q times powers of p for each different missing prime q.
The conditions are also necessary. Both remain open.
-/

open OMA.S_oeis_a053403

/-!
Dyadic realizations and the cost of continued logarithms. Q records a starting
state (1,1,0), a Fibonacci step on a strict pair, and doubling the second
coordinate at cost one. A scalar 2^e is paid only when the corresponding
division would be inexact on the second coordinate.
-/

namespace Dyadic053403

lemma one_strip
    {Q : ℕ → ℕ → ℕ → Prop}
    (seed : Q 1 1 0)
    (move : ∀ x y t, x < y → Q x y t → Q y (x+y) t)
    (twice : ∀ x y t, Q x y t → Q x (2*y) (t+1))
    {M B : ℕ}
    (small : ∀ a b : ℕ, 0 < a → a ≤ b → b ≤ M → a.Coprime b →
      ∃ e t : ℕ, 2*e ≤ B ∧ 2*t ≤ B+2 ∧ Q (2^e*a) (2^e*b) t)
    {a b z : ℕ} (ha : 0 < a) (le : a ≤ b) (ca : a ≤ M) (cb : b ≤ 2*M)
    (cop : a.Coprime b) (pay : 2*a ≤ b → b%2 = 0 ∧ 1 ≤ z) :
    ∃ e t : ℕ, 2*e ≤ B ∧ 2*t ≤ B+2+2*z ∧ Q (2^e*a) (2^e*b) t := by
  by_cases same : a = b
  · subst b
    have one := cop.eq_one_of_dvd (dvd_refl a)
    exact ⟨0,0,by omega,by omega,by simpa [one] using seed⟩
  by_cases big : 2*a ≤ b
  · obtain ⟨ev,p⟩ := pay big
    have dc : b/2 ∣ b := ⟨2, by omega⟩
    obtain ⟨e,t,he,ht,h⟩ := small a (b/2) ha (by omega) (by omega)
      (Nat.Coprime.of_dvd_right dc cop)
    refine ⟨e,t+1,he,by omega,?_⟩
    have h2 : 2*(2^e*(b/2)) = 2^e*b := by
      rw [Nat.mul_left_comm,show 2*(b/2) = b by omega]
    rw [← h2]
    exact twice _ _ _ h
  · have hcop := (Nat.coprime_sub_self_left le).mpr cop.symm
    obtain ⟨e,t,he,ht,h⟩ := small (b-a) a (by omega) (by omega) ca hcop
    refine ⟨e,t,he,by omega,?_⟩
    have q := move _ _ _ (Nat.mul_lt_mul_of_pos_left (show b-a < a by omega) (Nat.two_pow_pos e)) h
    rwa [← Nat.mul_add,Nat.sub_add_cancel le] at q

lemma odd_strip
    {Q : ℕ → ℕ → ℕ → Prop}
    (seed : Q 1 1 0)
    (move : ∀ x y t, x < y → Q x y t → Q y (x+y) t)
    (twice : ∀ x y t, Q x y t → Q x (2*y) (t+1))
    {M B : ℕ}
    (small : ∀ a b : ℕ, 0 < a → a ≤ b → b ≤ M → a.Coprime b →
      ∃ e t : ℕ, 2*e ≤ B ∧ 2*t ≤ B+2 ∧ Q (2^e*a) (2^e*b) t)
    {a b r w : ℕ} (ha : 0 < a) (le : a ≤ b) (ca : a ≤ M) (cb : b ≤ 2*M)
    (cop : a.Coprime b) (odd : b%2 = 1)
    (tier : 2^(r+w) = M) (dv : 2^r ∣ a) :
    ∃ e t : ℕ, 2*e ≤ B+2*w ∧ 2*t ≤ B+2+2*w ∧ Q (2^e*a) (2^e*b) t := by
  induction w generalizing a r with
  | zero =>
    have : M ∣ a := by rw [← tier]; exact dv
    have h := Nat.le_of_dvd ha this
    simpa using one_strip seed move twice small ha le ca cb cop
      (z:=0) (by intro; omega)
  | succ w ih =>
    by_cases lo : 2*a < b
    · have cop2 := (Nat.coprime_two_left.mpr (show Odd b from
        ⟨b/2,by omega⟩)).mul_left cop
      have dd : 2^(r+1) ∣ 2*a := by
        rw [pow_succ']
        obtain ⟨j,hj⟩ := dv
        exact ⟨j,by rw [hj,Nat.mul_assoc]⟩
      have tr : 2^(r+1+w) = M := by rw [show r+1+w = r+w.succ by omega,tier]
      have next : ∃ e t : ℕ, 2*e ≤ B+2*w ∧ 2*t ≤ B+2+2*w ∧ Q (2^e*(2*a)) (2^e*b) t := by
        by_cases ok : 2*a ≤ M
        · exact ih (a:=2*a) (r:=r+1) (by omega) (by omega) ok cop2 tr dd
        · have hw : 1 ≤ w := by
            by_contra! bad
            have md : M ∣ 2*a := by
              rw [← tr,show w = 0 by omega,Nat.add_zero]
              exact dd
            obtain ⟨j,hj⟩ := md
            by_cases h : j ≤ 1
            · have q := Nat.mul_le_mul_left M h
              rw [Nat.mul_one] at q
              omega
            · have q := Nat.mul_le_mul_left M (show 2 ≤ j by omega)
              omega
          have dc := (Nat.coprime_sub_self_left lo.le).mpr cop2.symm
          obtain ⟨e,t,he,ht,h⟩ := one_strip seed move twice small (a:=b-2*a)
            (b:=2*a) (z:=1) (by omega) (by omega) (by omega) (by omega) dc (by intro; omega)
          have q := move _ _ _ (Nat.mul_lt_mul_of_pos_left
            (show b-2*a < 2*a by omega) (Nat.two_pow_pos e)) h
          rw [← Nat.mul_add,Nat.sub_add_cancel lo.le] at q
          exact ⟨e,t,by omega,by omega,q⟩
      obtain ⟨e,t,he,ht,h⟩ := next
      have q := twice _ _ _ h
      refine ⟨e+1,t+1,by omega,by omega,?_⟩
      rw [pow_succ, Nat.mul_assoc (2^e) 2 a, Nat.mul_assoc (2^e) 2 b,
        Nat.mul_left_comm (2^e) 2 b]
      exact q
    · obtain ⟨e,t,he,ht,h⟩ := one_strip seed move twice small ha le ca cb cop
        (z:=0) (by intro; omega)
      exact ⟨e,t,by omega,by omega,h⟩

lemma one_tier
    {Q : ℕ → ℕ → ℕ → Prop}
    (seed : Q 1 1 0)
    (move : ∀ x y t, x < y → Q x y t → Q y (x+y) t)
    (twice : ∀ x y t, Q x y t → Q x (2*y) (t+1))
    {M B : ℕ}
    (small : ∀ a b : ℕ, 0 < a → a ≤ b → b ≤ M → a.Coprime b →
      ∃ e t : ℕ, 2*e ≤ B ∧ 2*t ≤ B+2 ∧ Q (2^e*a) (2^e*b) t)
    {m : ℕ} (hm : 1 ≤ m) (mp : 2^m = M)
    {a b : ℕ} (ha : 0 < a) (le : a ≤ b) (cb : b ≤ 2*M) (cop : a.Coprime b) :
    ∃ e t : ℕ, 2*e ≤ B+2*m ∧ 2*t ≤ B+2+2*m ∧ Q (2^e*a) (2^e*b) t := by
  have first : ∀ u v : ℕ, 0 < u → u ≤ v → u ≤ M → v ≤ 2*M → u.Coprime v →
      ∃ e t : ℕ, 2*e ≤ B+2*m ∧ 2*t ≤ B+2+2*m ∧ Q (2^e*u) (2^e*v) t := by
    intro u v hu hle h1 h2 hco
    by_cases ev : v%2 = 0
    · obtain ⟨e,t,he,ht,h⟩ := one_strip seed move twice small hu hle h1 h2 hco
        (z:=1) (fun _ => ⟨ev,le_rfl⟩)
      exact ⟨e,t,by omega,by omega,h⟩
    · exact odd_strip seed move twice small hu hle h1 h2 hco (by omega)
        (r:=0) (w:=m) (by simpa using mp) (by simp)
  by_cases big : M < a
  · have ab : a < b := by
      by_contra! h
      have h' := cop.eq_one_of_dvd (by rw [show b = a by omega])
      have pos := Nat.two_pow_pos m
      omega
    have dc := (Nat.coprime_sub_self_left le).mpr cop.symm
    obtain ⟨e,t,he,ht,h⟩ := first (b-a) a (by omega) (by omega) (by omega) (by omega) dc
    have q := move _ _ _ (Nat.mul_lt_mul_of_pos_left
      (show b-a < a by omega) (Nat.two_pow_pos e)) h
    rw [← Nat.mul_add,Nat.sub_add_cancel le] at q
    exact ⟨e,t,he,ht,q⟩
  · exact first a b ha le (by omega) cb cop

/-- At most m(m−1)/2 scalar doublings and m(m−1)/2+1 divisions suffice.
Here the third argument records the total number of doublings in the word. -/
theorem scaled_word
    {Q : ℕ → ℕ → ℕ → Prop}
    (seed : Q 1 1 0)
    (move : ∀ x y t, x < y → Q x y t → Q y (x+y) t)
    (twice : ∀ x y t, Q x y t → Q x (2*y) (t+1))
    (m : ℕ) (hm : 0 < m)
    (a b : ℕ) (ha : 0 < a) (le : a ≤ b) (cb : b ≤ 2^m) (cop : a.Coprime b) :
    ∃ e t : ℕ, 2*e ≤ m*(m-1) ∧ 2*t ≤ m*(m-1)+2 ∧ Q (2^e*a) (2^e*b) t := by
  induction m generalizing a b with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m
      have hb : b ≤ 2 := by simpa using cb
      have oa : a = 1 := by
        by_contra! bad
        have q := cop.eq_one_of_dvd (by rw [show b = a by omega])
        omega
      subst a
      by_cases e : b = 1
      · exact ⟨0,0,by decide,by decide,by simpa [e] using seed⟩
      · exact ⟨0,1,by decide,by decide,by simpa [show b = 2 by omega] using twice 1 1 0 seed⟩
    · rw [pow_succ'] at cb
      have calc_b : (m+1)*(m+1-1) = m*(m-1)+2*m := by
        rw [Nat.add_sub_cancel, Nat.mul_sub, Nat.mul_one]
        have h := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
        rw [Nat.mul_one] at h
        rw [Nat.add_mul,Nat.one_mul]
        omega
      obtain ⟨e,t,he,ht,h⟩ := one_tier seed move twice (ih (by omega))
        (m:=m) (by omega) rfl ha le cb cop
      rw [calc_b]
      exact ⟨e,t,he,by omega,h⟩

/-- P contains a common dyadic multiple of every reduced fraction in (0,1]. -/
theorem all_ratios (m : ℕ) (hm : 0 < m)
    (a b : ℕ) (ha : 0 < a) (le : a ≤ b) (cb : b ≤ 2^m) (cop : a.Coprime b) :
    ∃ e : ℕ, 2*e ≤ m*(m-1) ∧ InP (2^e*a,2^e*b) := by
  have dbl : ∀ x y : ℕ, InP (x,y) → InP (x,2*y) := by
    intro x y q
    simpa using (InP.step InP.base).mul q
  obtain ⟨e,_,he,_,h⟩ := scaled_word (Q:=fun x y _ => InP (x,y)) InP.base
    (fun _ _ _ _ w => w.step) (fun x y _ => dbl x y) m hm a b ha le cb cop
  exact ⟨e,he,h⟩

lemma times_power {b : ℕ} (hb : ∃ x, InP (x,b)) (e : ℕ) : ∃ x, InP (x,b*2^e) := by
  obtain ⟨x,hx⟩ := hb
  refine ⟨x,?_⟩
  induction e with
  | zero => simpa using hx
  | succ e ih => simpa [pow_succ, ← Nat.mul_assoc] using ih.mul (InP.step InP.base)

/-- The p = 2 branch of the second hypothesis, with a threshold uniform in c. -/
theorem dyadic_tail (m : ℕ) (hm : 0 < m) (c : ℕ) (hc : 0 < c) (hM : c ≤ 2^m)
    (k : ℕ) (hk : m*(m-1) ≤ 2*k) : ∃ x, InP (x,c*2^k) := by
  obtain ⟨e,he,h⟩ := all_ratios m hm 1 c (by decide) hc hM (by simp)
  have h' := times_power (b:=2^e*c) ⟨_,h⟩ (k-e)
  rwa [Nat.mul_comm (2^e) c, Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (show e ≤ k by omega)] at h'

/-- No bound on c in the prime-two case. -/
theorem two_case (c : ℕ) (hc : 0 < c) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ x, InP (x,c*2^k) := by
  refine ⟨c*(c-1), fun k hk => dyadic_tail c hc c hc ?_ k (by omega)⟩
  exact Nat.le_of_lt (Nat.lt_two_pow_self)

end Dyadic053403

namespace OMA.R_oeis_a053403_R1_H2_R2

/-- Every missing odd prime has two attained powers with coprime exponents. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → (¬ ∃ x, InP (x,p)) →
    ∃ i j : ℕ, 1 < i ∧ 1 < j ∧ i.Coprime j ∧
      (∃ x, InP (x,p^i)) ∧ (∃ y, InP (y,p^j))

/-- For each missing odd prime q and each different odd prime p, just one hit
on the ray q times powers of p suffices. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → q ≠ p →
    (¬ ∃ x, InP (x,q)) → ∃ k x : ℕ, InP (x,q*p^k)

lemma attained_mul {u v : ℕ} (h : ∃ x, InP (x,u)) (g : ∃ y, InP (y,v)) :
    ∃ z, InP (z,u*v) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  exact ⟨x*y,hx.mul hy⟩

lemma attained_pow {u : ℕ} (h : ∃ x, InP (x,u)) (k : ℕ) :
    ∃ y, InP (y,u^k) := by
  induction k with
  | zero => exact ⟨1,by rw [pow_zero]; exact InP.base⟩
  | succ k ih => rw [pow_succ]; exact attained_mul ih h

/-- Explicit conductor for a pair of attained powers. -/
lemma conductor (p i j : ℕ) (hi : 1 < i) (hj : 1 < j) (hc : i.Coprime j)
    (h : ∃ x, InP (x,p^i)) (g : ∃ y, InP (y,p^j))
    (k : ℕ) (hk : i*j-i-j < k) : ∃ z, InP (z,p^k) := by
  have cover := (frobeniusNumber_iff.mp (frobeniusNumber_pair hc hi hj)).2 k hk
  obtain ⟨a,b,hk'⟩ := (AddSubmonoid.mem_closure_pair _ _ _).mp cover
  simp only [smul_eq_mul] at hk'
  rw [← hk',pow_add,Nat.mul_comm a i,Nat.mul_comm b j,pow_mul,pow_mul]
  exact attained_mul (attained_pow h a) (attained_pow g b)

lemma odd_powers (h : H1) (p : ℕ) (hp : p.Prime) (ne : p ≠ 2) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ x, InP (x,p^k) := by
  by_cases good : ∃ x, InP (x,p)
  · exact ⟨0,fun k _ => attained_pow good k⟩
  obtain ⟨i,j,hi,hj,hc,hi',hj'⟩ := h p hp ne good
  exact ⟨i*j-i-j+1,fun k hk => conductor p i j hi hj hc hi' hj' k hk⟩

/-- The mixed hypothesis and the power bound give a single hit for each
prime multiplier. This includes both equality and the prime two. -/
lemma prime_multiple (g : H2) (p : ℕ) (hp : p.Prime) (ne : p ≠ 2)
    (tail : ∃ K : ℕ, ∀ k ≥ K, ∃ x, InP (x,p^k))
    (q : ℕ) (hq : q.Prime) : ∃ k x : ℕ, InP (x,q*p^k) := by
  by_cases good : ∃ x, InP (x,q)
  · exact ⟨0,by simpa using good⟩
  have odd : q ≠ 2 := by
    rintro rfl
    exact good ⟨1,InP.step InP.base⟩
  by_cases e : q = p
  · subst q
    obtain ⟨K,hK⟩ := tail
    exact ⟨K,by simpa [pow_succ'] using hK (K+1) (by omega)⟩
  exact g p q hp hq ne odd e good

/-- Multiplication upgrades prime multipliers to all positive multipliers. -/
lemma one_hit (p : ℕ)
    (primes : ∀ q : ℕ, q.Prime → ∃ k x : ℕ, InP (x,q*p^k))
    (c : ℕ) (hc : 0 < c) : ∃ k x : ℕ, InP (x,c*p^k) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases e : c = 1
    · exact ⟨0,1,by simpa [e] using InP.base⟩
    obtain ⟨q,hq,hqc⟩ := Nat.exists_prime_and_dvd e
    have low := Nat.div_lt_self hc hq.one_lt
    have pos := Nat.div_pos (Nat.le_of_dvd hc hqc) hq.pos
    obtain ⟨i,x,hx⟩ := ih (c/q) low pos
    obtain ⟨j,y,hy⟩ := primes q hq
    refine ⟨i+j,x*y,?_⟩
    have hm : c/q*p^i*(q*p^j) = c*p^(i+j) := by
      rw [Nat.mul_mul_mul_comm,Nat.div_mul_cancel hqc,pow_add]
    rw [← hm]
    exact hx.mul hy

/-- Both conditions are also necessary. -/
theorem necessary (h : OMA.R_oeis_a053403_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro p hp _ _
    obtain ⟨K,hK⟩ := h 1 (by decide) p hp
    refine ⟨K+2,K+2+1,by omega,by omega,Nat.coprime_self_add_right.mpr
      (Nat.coprime_one_right _),?_,?_⟩
    · simpa using hK (K+2) (by omega)
    · simpa using hK (K+2+1) (by omega)
  · intro p q hp hq _ _ _ _
    obtain ⟨K,hK⟩ := h q hq.pos p hp
    exact ⟨K,hK K le_rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a053403_R1.H2 := by
  intro h g c hc p hp
  by_cases e : p = 2
  · subst p
    exact Dyadic053403.two_case c hc
  have tail := odd_powers h p hp e
  obtain ⟨i,x,hx⟩ := one_hit p (prime_multiple g p hp e tail) c hc
  obtain ⟨K,hK⟩ := tail
  refine ⟨i+K,?_⟩
  intro k hk
  have r := attained_mul (u:=c*p^i) ⟨x,hx⟩ (hK (k-i) (by omega))
  rwa [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (show i ≤ k by omega)] at r

end OMA.R_oeis_a053403_R1_H2_R2
