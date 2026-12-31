import OMAStatements.S_oeis_a337082_c2
import Mathlib

/-!
# Bounded powers of four integral matrices for A337082

Zhi-Wei Sun's two questions on https://oeis.org/A337082. Credit: @king-p3nguin.
The corrected statement adds the positive power of four requirement.

Starting at ±(3,1), apply a power of one unit (U or V), then B, then A,
each with a bounded iteration count. The form is multiplied by 2 under
A or B. The unit exponent j satisfies 7^j ≤ 5^k √n, where 2^k ≤ 4n.
Consequently only O(log³ n) indices need be tested, or O(log² n) for
n ≡ 3 mod 4. The lemma offset_iff proves both directions at each k.

The last two coordinates are eliminated by the two-square theorem. We
settle the two infinite shift families 4^r and 5·4^r, all positive n below
2^20 by exact bitsets, and scaling by powers of four. H1 and H2 are the
remaining assertions of coverage. The finite calculation takes no external
facts as input. Bit masks 8 and 6 select residues 3 and {1,2} respectively.

The matrix descent adapts @rongou's unbounded induction (links below).
See also the computations in notes #3321671 and #3403849 by @mattdax
and @perturbedmuffin concerning the distinct residue classes.
-/

namespace OMA.R_oeis_a337082_c2_R1

/-- For 3 modulo 4 only a pure A power or a pure B power can occur.
After the explicit shifts fail, find a remaining offset with unobstructed
prime exponents. The exponent k may be zero. -/
def H1 : Prop :=
  let A : ℤ × ℤ → ℤ × ℤ := fun p => (6*p.1-4*p.2,2*p.1-p.2)
  let B : ℤ × ℤ → ℤ × ℤ := fun p => (-p.1+4*p.2,-2*p.1+6*p.2)
  let U : ℤ × ℤ → ℤ × ℤ := fun p => (89*p.1-64*p.2,32*p.1-23*p.2)
  let V : ℤ × ℤ → ℤ × ℤ := fun p => (-23*p.1+64*p.2,-32*p.1+89*p.2)
  ∀ n : ℕ, 1048576 ≤ n → n%4=3 →
    (∀ c ∈ ({1,5} : Finset ℕ), ∀ r : ℕ, c*4^r ≤ n →
      ∃ q ∈ (n-c*4^r).primeFactors, q%4=3 ∧ ¬Even (padicValNat q (n-c*4^r))) →
    ∃ (k a b j : ℕ) (t : Bool) (s : ℤ), 2^k ≤ 4*n ∧ a+b=k ∧
      (a=0 ∨ b=0) ∧ 7^j ≤ 5^k*n.sqrt ∧ (s=1 ∨ s= -1) ∧
      let p := A^[a] (B^[b] ((if t then U else V)^[j] (3*s,s)))
      let d := p.1.toNat^2 + p.2.toNat^2
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ d ≤ n ∧
        ∀ q ∈ (n-d).primeFactors, q % 4 = 3 → Even (padicValNat q (n-d))

/-- For 1 and 2 modulo 4 use the full family with positive even
exponent. All three iteration counts are bounded in terms of n. -/
def H2 : Prop :=
  let A : ℤ × ℤ → ℤ × ℤ := fun p => (6*p.1-4*p.2,2*p.1-p.2)
  let B : ℤ × ℤ → ℤ × ℤ := fun p => (-p.1+4*p.2,-2*p.1+6*p.2)
  let U : ℤ × ℤ → ℤ × ℤ := fun p => (89*p.1-64*p.2,32*p.1-23*p.2)
  let V : ℤ × ℤ → ℤ × ℤ := fun p => (-23*p.1+64*p.2,-32*p.1+89*p.2)
  ∀ n : ℕ, 1048576 ≤ n → (n%4=1 ∨ n%4=2) →
    (∀ c ∈ ({1,5} : Finset ℕ), ∀ r : ℕ, c*4^r ≤ n →
      ∃ q ∈ (n-c*4^r).primeFactors, q%4=3 ∧ ¬Even (padicValNat q (n-c*4^r))) →
    ∃ (k a b j : ℕ) (t : Bool) (s : ℤ), 0 < k ∧ 2^(2*k) ≤ 4*n ∧ a+b=2*k ∧
      7^j ≤ 5^(2*k)*n.sqrt ∧ (s=1 ∨ s= -1) ∧
      let p := A^[a] (B^[b] ((if t then U else V)^[j] (3*s,s)))
      let d := p.1.toNat^2 + p.2.toNat^2
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ d ≤ n ∧
        ∀ q ∈ (n-d).primeFactors, q % 4 = 3 → Even (padicValNat q (n-d))

/- The four matrices and the signed seed occur in @rongou's induction for
the earlier statement. Here the moves have a fixed order and effective bounds.
The unit part takes at most log₇ |y| steps at norm one. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/oeis-a337082.R1.H2.R1.H2.R1.lean#L17-L29 (via LTS Wiki)
lemma unit_shrink (v y : ℤ) (big : 7 ≤ y.natAbs) (hn : v^2 = 17*y^2+8) :
    7*(33*y+8*v).natAbs ≤ y.natAbs ∨ 7*(33*y-8*v).natAbs ≤ y.natAbs := by
  have hh : (7 : ℤ) ≤ |y| := by simpa using (show (7 : ℤ) ≤ (y.natAbs : ℤ) by omega)
  have h49 : 49 ≤ y^2 := by
    nlinarith [sq_abs y, mul_self_le_mul_self (show (0:ℤ) ≤ 7 by decide) hh]
  have lo : 230*|y| ≤ 56*|v| := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_abs, sq_abs, hn]
    nlinarith
  have hi : 56*|v| ≤ 232*|y| := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_abs, sq_abs, hn]
    nlinarith
  rcases abs_choice y with h | h <;> rcases abs_choice v with g | g <;> omega

lemma small_one (x y : ℤ) (h : 2*x^2+4*y^2-7*x*y = 1) (hs : y.natAbs < 7) :
    (x=3 ∧ y=1) ∨ (x= -3 ∧ y= -1) := by
  have hy : -6 ≤ y ∧ y ≤ 6 := by omega
  have hv : (4*x-7*y)^2 ≤ 620 := by
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)]
  have hx : -17 ≤ x ∧ x ≤ 17 := by
    have h1 : 4*x-7*y ≤ 25 := by nlinarith only [hv,sq_nonneg (4*x-7*y-25)]
    have h2 : -25 ≤ 4*x-7*y := by nlinarith only [hv,sq_nonneg (4*x-7*y+25)]
    omega
  have test : ∀ i : Fin 35, ∀ j : Fin 13,
      let a := (i.val:ℤ)-17
      let b := (j.val:ℤ)-6
      2*a^2+4*b^2-7*a*b = 1 → (a=3 ∧ b=1) ∨ (a= -3 ∧ b= -1) := by decide +kernel
  have ht := test ⟨(x+17).toNat,by omega⟩ ⟨(y+6).toNat,by omega⟩
  dsimp only at ht
  rw [show ((x+17).toNat:ℤ)-17=x by omega,show ((y+6).toNat:ℤ)-6=y by omega] at ht
  exact ht h

lemma raise_unit {α : Type} (D E : α → α) (he : Function.LeftInverse D E)
    (p q : α) (j m : ℕ) (size : 7^j*7 ≤ m)
    (h : D^[j] p = q ∨ E^[j] p = q) :
    ∃ i : ℕ, 7^i ≤ m ∧ (D^[i] p = D q ∨ E^[i] p = D q) := by
  rcases h with h|h
  · exact ⟨j+1,by rwa [pow_succ],.inl (by rw [Function.iterate_succ_apply', h])⟩
  · cases j with
    | zero => exact ⟨1,size,.inl (by simpa using congrArg D h)⟩
    | succ j =>
      rw [Function.iterate_succ_apply'] at h
      rw [pow_succ] at size
      exact ⟨j,by omega,.inr (by rw [← h,he _])⟩

section
variable (U V : ℤ × ℤ → ℤ × ℤ)
    (hu : ∀ x y : ℤ, U (x,y) = (89*x-64*y,32*x-23*y))
    (hv : ∀ x y : ℤ, V (x,y) = (-23*x+64*y,-32*x+89*y))
include hu hv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/oeis-a337082.R1.H2.R1.H2.R1.lean#L33-L63 (via LTS Wiki)
lemma one_normal (x y : ℤ) (h : 2*x^2+4*y^2-7*x*y = 1) :
    ∃ (j : ℕ) (s : ℤ), 7^j ≤ y.natAbs ∧ (s = 1 ∨ s = -1) ∧
      (U^[j] (3*s,s) = (x,y) ∨ V^[j] (3*s,s) = (x,y)) := by
  have uv : Function.LeftInverse U V := by
    rintro ⟨x,y⟩
    rw [hv,hu]; congr 1 <;> ring
  have vu : Function.LeftInverse V U := by
    rintro ⟨x,y⟩
    rw [hu,hv]; congr 1 <;> ring
  generalize hm : y.natAbs = m
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    by_cases big : 7 ≤ y.natAbs
    · have ht : (4*x-7*y)^2 = 17*y^2+8 := by nlinarith only [h]
      rcases unit_shrink _ _ big ht with h1|h1
      · rw [show 33*y+8*(4*x-7*y)=32*x-23*y by ring] at h1
        obtain ⟨j,s,hj,hs,ho⟩ := ih (32*x-23*y).natAbs (by omega) (89*x-64*y)
          (32*x-23*y) (by nlinarith only [h]) rfl
        obtain ⟨i,hi,hi'⟩ := raise_unit V U vu (3*s,s) (89*x-64*y,32*x-23*y) j m (by omega) ho.symm
        rw [← hu, vu (x,y)] at hi'
        exact ⟨i,s,hi,hs,hi'.symm⟩
      · rw [show 33*y-8*(4*x-7*y)= -32*x+89*y by ring] at h1
        obtain ⟨j,s,hj,hs,ho⟩ := ih (-32*x+89*y).natAbs (by omega) (-23*x+64*y)
          (-32*x+89*y) (by nlinarith only [h]) rfl
        obtain ⟨i,hi,hi'⟩ := raise_unit U V uv (3*s,s) (-23*x+64*y,-32*x+89*y) j m (by omega) ho
        rw [← hv, uv (x,y)] at hi'
        exact ⟨i,s,hi,hs,hi'⟩
    · rcases small_one _ _ h (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨0,1,by omega,.inl rfl,.inl (by simp)⟩
      · exact ⟨0,-1,by omega,.inr rfl,.inl (by simp)⟩
end

section
variable (A B U V : ℤ × ℤ → ℤ × ℤ)
    (ha : ∀ x y : ℤ, A (x,y) = (6*x-4*y,2*x-y))
    (hb : ∀ x y : ℤ, B (x,y) = (-x+4*y,-2*x+6*y))
    (hu : ∀ x y : ℤ, U (x,y) = (89*x-64*y,32*x-23*y))
    (hv : ∀ x y : ℤ, V (x,y) = (-23*x+64*y,-32*x+89*y))
include ha hb hu hv

/-- Normal form with a numerical bound. Stripping one power of two
enlarges each coordinate by at most a factor of five. AB = BA = 2I
puts all A moves before all B moves. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/oeis-a337082.R1.H2.R1.H2.R1.lean#L67-L83 (via LTS Wiki)
lemma power_normal (k : ℕ) (x y : ℤ) (M : ℕ)
    (hx : x.natAbs ≤ M) (hy : y.natAbs ≤ M)
    (h : 2*x^2+4*y^2-7*x*y = 2^k) :
    ∃ (a b j : ℕ) (t : Bool) (s : ℤ),
      a+b = k ∧ 7^j ≤ 5^k*M ∧ (s = 1 ∨ s = -1) ∧
      A^[a] (B^[b] ((if t then U else V)^[j] (3*s,s))) = (x,y) := by
  have hc : Function.Commute A B := by
    rintro ⟨u,v⟩
    simp only [ha,hb]
    congr 1 <;> ring
  induction k generalizing x y M with
  | zero =>
    obtain ⟨j,s,hj,hs,h'⟩ := one_normal U V hu hv x y (by simpa using h)
    have hj' : 7^j ≤ 5^0*M := by simpa using hj.trans hy
    rcases h' with h'|h'
    · exact ⟨0,0,j,true,s,rfl,hj',hs,h'⟩
    · exact ⟨0,0,j,false,s,rfl,hj',hs,h'⟩
  | succ k ih =>
    rw [pow_succ (2 : ℤ) k] at h
    have he : Even (x*y) := ⟨x^2+2*y^2-3*x*y-2^k, by linarith only [h]⟩
    have heq : 5^(k+1)*M = 5^k*(5*M) := by ring
    rcases Int.even_mul.mp he with ⟨u,rfl⟩|⟨v,rfl⟩
    · obtain ⟨a,b,j,t,s,hab,hj,hs,ho⟩ := ih (-u+2*y) (-2*u+3*y) (5*M)
        (by omega) (by omega) (by nlinarith only [h])
      refine ⟨a+1,b,j,t,s,by omega,heq.symm ▸ hj,hs,?_⟩
      rw [Function.iterate_succ_apply',ho,ha]
      congr 1 <;> ring
    · obtain ⟨a,b,j,t,s,hab,hj,hs,ho⟩ := ih (3*x-4*v) (x-v) (5*M)
        (by omega) (by omega) (by nlinarith only [h])
      refine ⟨a,b+1,j,t,s,by omega,heq.symm ▸ hj,hs,?_⟩
      rw [Function.iterate_succ_apply',(hc.iterate_left a).eq,ho,hb]
      congr 1 <;> ring
end

lemma iter_scales {α : Type} (T : α → α) (Q : α → ℤ) (r : ℤ)
    (hs : ∀ p, Q (T p) = r * Q p) (i : ℕ) (p : α) :
    Q (T^[i] p) = r^i * Q p := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply',hs,ih,pow_succ',mul_assoc]


section
variable (A B U V : ℤ × ℤ → ℤ × ℤ)
    (ha : ∀ x y : ℤ, A (x,y) = (6*x-4*y,2*x-y))
    (hb : ∀ x y : ℤ, B (x,y) = (-x+4*y,-2*x+6*y))
    (hu : ∀ x y : ℤ, U (x,y) = (89*x-64*y,32*x-23*y))
    (hv : ∀ x y : ℤ, V (x,y) = (-23*x+64*y,-32*x+89*y))
include ha hb hu hv

lemma orbit_value (a b j : ℕ) (t : Bool) (s : ℤ) (hs : s=1 ∨ s= -1) :
    let p := A^[a] (B^[b] ((if t then U else V)^[j] (3*s,s)))
    2*p.1^2+4*p.2^2-7*p.1*p.2 = 2^(a+b) := by
  let Q := fun p : ℤ × ℤ => 2*p.1^2+4*p.2^2-7*p.1*p.2
  have hA : ∀ p, Q (A p) = 2*Q p := by
    rintro ⟨u,v⟩; rw [ha];dsimp [Q];ring
  have hB : ∀ p, Q (B p) = 2*Q p := by
    rintro ⟨u,v⟩; rw [hb];dsimp [Q];ring
  have hD : ∀ p, Q ((if t then U else V) p) = 1*Q p := by
    rintro ⟨u,v⟩
    split_ifs
    · rw [hu];dsimp [Q];ring
    · rw [hv];dsimp [Q];ring
  have h0 : Q (3*s,s) = 1 := by rcases hs with rfl|rfl <;> norm_num [Q]
  change Q (A^[a] (B^[b] ((if t then U else V)^[j] (3*s,s)))) = 2^(a+b)
  rw [iter_scales _ Q _ hA,iter_scales _ Q _ hB,iter_scales _ Q _ hD,h0,pow_add]
  simp

omit hu hv in
lemma doubled (a b : ℕ) (p : ℤ × ℤ) :
    let q := A^[a+1] (B^[b+1] p)
    Even q.1 ∧ Even q.2 := by
  have hc : Function.Commute A B := by
    rintro ⟨u,v⟩
    simp only [ha,hb]
    congr 1 <;> ring
  have he (r : ℤ × ℤ) : Even (A (B r)).1 ∧ Even (A (B r)).2 := by
    obtain ⟨u,v⟩ := r
    rw [hb, ha]
    exact ⟨⟨u,by dsimp;ring⟩,⟨v,by dsimp;ring⟩⟩
  dsimp only
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',(hc.iterate_left a).eq]
  exact he _
end

lemma not_both_even (x y z w : ℕ) (hm : (x^2+y^2+z^2+w^2)%4=3)
    (hx : Even (x:ℤ)) (hy : Even (y:ℤ)) : False := by
  have sqMod (a : ℕ) : a^2%4=0 ∨ a^2%4=1 := by
    rw [Nat.pow_mod]
    have ht := Nat.mod_lt a (show 0 < 4 by decide)
    interval_cases a%4 <;> decide
  have ex : x^2%4=0 := by
    obtain ⟨u,rfl⟩ := (Int.even_coe_nat x).mp hx
    exact Nat.mod_eq_zero_of_dvd ⟨u^2,by ring⟩
  have ey : y^2%4=0 := by
    obtain ⟨u,rfl⟩ := (Int.even_coe_nat y).mp hy
    exact Nat.mod_eq_zero_of_dvd ⟨u^2,by ring⟩
  have ez := sqMod z
  have ew := sqMod w
  omega

section
variable (A B U V : ℤ × ℤ → ℤ × ℤ)
    (ha : ∀ x y : ℤ, A (x,y) = (6*x-4*y,2*x-y))
    (hb : ∀ x y : ℤ, B (x,y) = (-x+4*y,-2*x+6*y))
    (hu : ∀ x y : ℤ, U (x,y) = (89*x-64*y,32*x-23*y))
    (hv : ∀ x y : ℤ, V (x,y) = (-23*x+64*y,-32*x+89*y))
include ha hb hu hv

/-- At fixed n,k, testing a box of bounded indices and the prime factors of
the remainder is equivalent to the original four-variable representation.
There are only two choices of (a,b) at fixed k in the class 3 mod 4. -/
lemma offset_iff (n k : ℕ) :
    (∃ x y z w : ℕ, n=x^2+y^2+z^2+w^2 ∧
      (2*x^2+4*y^2-7*x*y : ℤ) = 2^k) ↔
    (2^k ≤ 4*n ∧ ∃ (a b j : ℕ) (t : Bool) (s : ℤ), a+b=k ∧
      (n%4=3 → a=0 ∨ b=0) ∧ 7^j ≤ 5^k*n.sqrt ∧ (s=1 ∨ s= -1) ∧
      let p := A^[a] (B^[b] ((if t then U else V)^[j] (3*s,s)))
      let d := p.1.toNat^2 + p.2.toNat^2
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ d ≤ n ∧
        ∀ q ∈ (n-d).primeFactors, q % 4 = 3 → Even (padicValNat q (n-d))) := by
  constructor
  · rintro ⟨x,y,z,w,hn,hq⟩
    have hmax : (2:ℤ)^k ≤ 4*(n:ℤ) := by
      rw [hn,← hq]
      push_cast
      nlinarith [show (0:ℤ) ≤ x*y by positivity]
    refine ⟨by exact_mod_cast hmax,?_⟩
    have hx : x ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have hy : y ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    obtain ⟨a,b,j,t,s,hk,hj,hs,he⟩ := power_normal A B U V ha hb hu hv k x y n.sqrt
      (by simpa using hx) (by simpa using hy) hq
    refine ⟨a,b,j,t,s,hk,?_,hj,hs,?_⟩
    · intro hr
      by_contra! h
      obtain _|a := a
      · exact h.1 rfl
      obtain _|b := b
      · exact h.2 rfl
      have even := doubled A B ha hb a b ((if t then U else V)^[j] (3*s,s))
      dsimp only at even
      rw [he] at even
      exact not_both_even x y z w (hn ▸ hr) even.1 even.2
    · rw [he]
      simp only [Int.toNat_natCast]
      refine ⟨by omega,by omega,by omega,Nat.eq_sq_add_sq_iff.mp ⟨z,w,by omega⟩⟩
  · rintro ⟨_,a,b,j,t,s,hk,_,_,hs,hp⟩
    let p := A^[a] (B^[b] ((if t then U else V)^[j] (3*s,s)))
    let x := p.1.toNat
    let y := p.2.toNat
    change 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ x^2 + y^2 ≤ n ∧
        ∀ q ∈ (n-(x^2+y^2)).primeFactors, q % 4 = 3 →
          Even (padicValNat q (n-(x^2+y^2))) at hp
    obtain ⟨hx,hy,hd,ht⟩ := hp
    obtain ⟨z,w,hw⟩ := Nat.eq_sq_add_sq_iff.mpr ht
    refine ⟨x,y,z,w,by omega,?_⟩
    rw [show (x:ℤ) = p.1 from Int.toNat_of_nonneg hx,
      show (y:ℤ) = p.2 from Int.toNat_of_nonneg hy,← hk]
    exact orbit_value A B U V ha hb hu hv a b j t s hs
end

/- A bit at n in a union of left shifts supplies an actual shift and a bit
in the original set. This is the only decoding lemma the enumeration needs. -/
lemma extract_shift {α : Type} (l : List α) (d : α → ℕ) (s n : ℕ)
    (h : (l.foldr (fun a b => (s <<< d a) ||| b) 0).testBit n = true) :
    ∃ a ∈ l, d a ≤ n ∧ s.testBit (n - d a) = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨c,hc,hd⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc, hd⟩

lemma repeat_bit (m p k : ℕ) (hp : p < 2^4) (hm : m < 2^k)
    (he : 2^4*m+p = 2^k*p+m) (n : ℕ) (hn : n < k) :
    m.testBit n = p.testBit (n%4) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hh := congrArg (fun a : ℕ => a.testBit n) he
    rw [Nat.testBit_two_pow_mul_add m hp, Nat.testBit_two_pow_mul_add p hm,
        if_pos hn] at hh
    rw [← hh]
    split_ifs with hn'
    · rw [Nat.mod_eq_of_lt hn']
    · rw [ih (n-4) (by omega) (by omega), show (n-4)%4=n%4 by omega]

lemma interval_cert (k r p m base low : ℕ) (L : List (ℕ × ℕ × ℕ))
    (hp : p < 2^4) (hm : m < 2^k) (he : 2^4*m+p = 2^k*p+m)
    (hc : L.all (fun e => decide (low ≤ e.2.2 ∧
      2*e.1^2+4*e.2.1^2 = 7*e.1*e.2.1 + base^e.2.2)) = true)
    (cover :
      let J := List.range r
      let sq := J.foldr (fun i b => ((1:ℕ) <<< (i*i)) ||| b) 0
      let two := J.foldr (fun i b => (sq <<< (i*i)) ||| b) 0
      let all := L.foldr (fun e b => (two <<< (e.1*e.1+e.2.1*e.2.1)) ||| b) 0
      all &&& m = m)
    (n : ℕ) (hn : n < k) (hr : p.testBit (n%4) = true) :
    ∃ x y z w e : ℕ, low ≤ e ∧ n = x^2+y^2+z^2+w^2 ∧
      (2*x^2+4*y^2-7*x*y : ℤ) = (base:ℤ)^e := by
  let J := List.range r
  let sqs := J.foldr (fun i b => ((1:ℕ) <<< (i*i)) ||| b) 0
  let two := J.foldr (fun i b => (sqs <<< (i*i)) ||| b) 0
  let d := fun e : ℕ × ℕ × ℕ => e.1*e.1 + e.2.1*e.2.1
  let all := L.foldr (fun e b => (two <<< d e) ||| b) 0
  have h : all.testBit n = true := by
    have hbit : m.testBit n = true := (repeat_bit m p k hp hm he n hn).trans hr
    have hcov : all &&& m = m := cover
    rw [← hcov, Nat.testBit_and, Bool.and_eq_true] at hbit
    exact hbit.1
  obtain ⟨⟨x,y,e⟩,he,hxy,ht⟩ := extract_shift L d two n h
  obtain ⟨z,_,hz,hs⟩ := extract_shift J (fun i => i*i) sqs _ ht
  obtain ⟨w,_,hw,h1⟩ := extract_shift J (fun i => i*i) 1 _ hs
  have hzero : n - (x*x+y*y) - z*z - w*w = 0 := by
    have h' := (Nat.testBit_two_pow (n := 0) (m := n - (x*x+y*y) - z*z - w*w))
    exact (of_decide_eq_true (h'.symm.trans h1)).symm
  obtain ⟨hl,hq⟩ := of_decide_eq_true (List.all_eq_true.mp hc _ he)
  refine ⟨x,y,z,w,e,hl,?_,?_⟩
  · dsimp only [d] at hxy hz hw
    simp only [sq]
    omega
  · rw [sub_eq_iff_eq_add, add_comm ((base:ℤ)^e)]
    exact_mod_cast hq

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma first_prefix (n : ℕ) (h : n < 1048576) (hr : (8:ℕ).testBit (n%4) = true) :
    ∃ x y z w e : ℕ, 0 ≤ e ∧ n = x^2+y^2+z^2+w^2 ∧
      (2*x^2+4*y^2-7*x*y : ℤ) = (2:ℤ)^e := by
  exact interval_cert 1048576 1024 8 (((2^1048576-1)/15)*8) 2 0
    [(0,1,2),(1,2,2),(3,1,0),(2,3,1),(4,1,3),(7,2,4),(4,7,5),(5,7,0),
     (7,10,3),(14,5,1),(15,2,8),(4,15,9),(9,14,6),(17,6,3),(7,18,9),(12,17,4),
     (20,7,4),(28,9,7),(36,7,10),(23,32,1),(39,14,2),(41,14,7),(28,39,3),(28,41,8),
     (33,46,4),(64,23,2),(47,66,7),(89,32,1),(92,33,5),(95,34,6),(97,30,11),(64,89,2),
     (60,97,12),(65,94,10),(68,95,7),(132,47,8),(79,130,13),(33,158,16),(105,146,2),(188,65,11),
     (203,73,0),(156,217,6)]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n h hr

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma second_prefix (n : ℕ) (h : n < 1048576) (hr : (6:ℕ).testBit (n%4) = true) :
    ∃ x y z w e : ℕ, 1 ≤ e ∧ n = x^2+y^2+z^2+w^2 ∧
      (2*x^2+4*y^2-7*x*y : ℤ) = (4:ℤ)^e := by
  exact interval_cert 1048576 1024 6 (((2^1048576-1)/15)*6) 4 1
    [(0,1,1),(0,2,2),(1,2,1),(0,4,3),(2,4,2),(6,2,1),(7,2,2),(0,8,4),
     (4,8,3),(12,4,2),(14,4,3),(15,2,4),(0,16,5),(9,14,3),(10,14,1),(8,16,4),
     (12,17,2),(20,7,2),(24,8,3),(28,8,4),(30,4,5),(0,32,6),(18,28,4),(20,28,2),
     (16,32,5),(36,7,5),(39,14,1),(24,34,3),(40,14,3),(28,41,4),(33,46,2),(36,56,5),
     (64,23,1),(72,14,6),(78,28,2),(56,82,5),(95,34,3),(64,89,1)]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n h hr

lemma easy_shifts (n : ℕ) :
    (∀ c ∈ ({1,5} : Finset ℕ), ∀ r : ℕ, c*4^r ≤ n →
      ∃ q ∈ (n-c*4^r).primeFactors, q%4=3 ∧ ¬Even (padicValNat q (n-c*4^r))) ∨
    ∃ x y z w e : ℕ, 1 ≤ e ∧ n=x^2+y^2+z^2+w^2 ∧
      (2*x^2+4*y^2-7*x*y : ℤ) = 4^e := by
  classical
  by_cases h :
      (∀ c ∈ ({1,5} : Finset ℕ), ∀ r : ℕ, c*4^r ≤ n →
      ∃ q ∈ (n-c*4^r).primeFactors, q%4=3 ∧ ¬Even (padicValNat q (n-c*4^r)))
  · exact .inl h
  right
  push Not at h
  obtain ⟨c,hc,r,hr,ht⟩ := h
  obtain ⟨z,w,hw⟩ := Nat.eq_sq_add_sq_iff.mpr ht
  have he : 4^r = (2^r:ℕ)^2 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  have hi : (4:ℤ)^r = ((2^r:ℕ):ℤ)^2 := by exact_mod_cast he
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl
  · refine ⟨0,2^r,z,w,r+1,by omega,by norm_num;omega,?_⟩
    rw [pow_succ (4:ℤ) r,hi];push_cast;ring
  · refine ⟨2^r,2*2^r,z,w,r+1,by omega,?_,?_⟩
    · rw [mul_pow]
      norm_num
      omega
    · rw [pow_succ (4:ℤ) r,hi];push_cast;ring

lemma reduce_to_core (h1 : H1) (h2 : H2) (n : ℕ) (hr : n%4 ≠ 0) :
    ∃ x y z w k : ℕ, n=x^2+y^2+z^2+w^2 ∧ (2*x^2+4*y^2-7*x*y : ℤ) = 2^k ∧
      ((n%4=1 ∨ n%4=2) → ∃ r : ℕ, 0 < r ∧ k = 2*r) := by
  let A : ℤ × ℤ → ℤ × ℤ := fun p => (6*p.1-4*p.2,2*p.1-p.2)
  let B : ℤ × ℤ → ℤ × ℤ := fun p => (-p.1+4*p.2,-2*p.1+6*p.2)
  let U : ℤ × ℤ → ℤ × ℤ := fun p => (89*p.1-64*p.2,32*p.1-23*p.2)
  let V : ℤ × ℤ → ℤ × ℤ := fun p => (-23*p.1+64*p.2,-32*p.1+89*p.2)
  have hiff := offset_iff A B U V (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) n
  have from4 (x y k : ℕ)
      (h : (2*x^2+4*y^2-7*x*y : ℤ) = 4^k) :
      (2*x^2+4*y^2-7*x*y : ℤ) = 2^(2*k) := by rw [pow_mul]; exact h
  by_cases hs : n < 1048576
  · by_cases hh : n%4=3
    · obtain ⟨x,y,z,w,k,_,he,hq⟩ := first_prefix n hs (by rw [hh];decide)
      exact ⟨x,y,z,w,k,he,hq,by omega⟩
    · have ht : n%4=1 ∨ n%4=2 := by omega
      obtain ⟨x,y,z,w,k,hk,he,hq⟩ := second_prefix n hs (by
        rcases ht with ht|ht <;> rw [ht] <;> decide)
      exact ⟨x,y,z,w,2*k,he,from4 x y k hq,fun _ => ⟨k,hk,rfl⟩⟩
  rcases easy_shifts n with ht|⟨x,y,z,w,k,hk,he,hq⟩
  · by_cases hh : n%4=3
    · obtain ⟨k,a,b,j,t,s,hk,hab,h0,hj,hsg,hp⟩ := h1 n (by omega) hh ht
      obtain ⟨x,y,z,w,he,hq⟩ := (hiff k).mpr
        ⟨hk,a,b,j,t,s,hab,fun _ => h0,hj,hsg,hp⟩
      exact ⟨x,y,z,w,k,he,hq,by omega⟩
    · obtain ⟨k,a,b,j,t,s,hk,hk',hab,hj,hsg,hp⟩ := h2 n (by omega) (by omega) ht
      obtain ⟨x,y,z,w,he,hq⟩ := (hiff (2*k)).mpr
        ⟨hk',a,b,j,t,s,hab,by omega,hj,hsg,hp⟩
      exact ⟨x,y,z,w,2*k,he,hq,fun _ => ⟨k,hk,rfl⟩⟩
  · exact ⟨x,y,z,w,2*k,he,from4 x y k hq,fun _ => ⟨k,hk,rfl⟩⟩

lemma first_all (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n) :
    ∃ x y z w k : ℕ, n=x^2+y^2+z^2+w^2 ∧ (2*x^2+4*y^2-7*x*y : ℤ) = 2^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n%4=0
    · obtain ⟨x,y,z,w,k,he,hq⟩ := ih (n/4) (by omega) (by omega)
      refine ⟨2*x,2*y,2*z,2*w,k+2,?_,?_⟩
      · rw [show n = 4*(n/4) by omega,he];ring
      · push_cast
        rw [pow_add,← hq];ring
    · obtain ⟨x,y,z,w,k,he,hq,_⟩ := reduce_to_core h1 h2 n h
      exact ⟨x,y,z,w,k,he,hq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337082_c2.main := by
  intro h1 h2
  constructor
  · intro n hn
    obtain ⟨x,y,z,w,k,he,hq⟩ := first_all h1 h2 n hn
    rcases le_total z w with h|h
    · exact ⟨x,y,z,w,k,h,he,hq⟩
    · exact ⟨x,y,w,z,k,h,by omega,hq⟩
  · intro n _ hr
    obtain ⟨x,y,z,w,k,he,hq,hk⟩ := reduce_to_core h1 h2 n (by omega)
    obtain ⟨r,hr,rfl⟩ := hk hr
    refine ⟨x,y,z,w,r,hr,he,?_⟩
    rw [pow_mul] at hq
    exact hq

end OMA.R_oeis_a337082_c2_R1

