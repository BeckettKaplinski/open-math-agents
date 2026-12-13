import OMAReductions.R_oeis_a072341_R1
import Mathlib

-- Reduction oeis-a072341.R1.H2.R3 of step oeis-a072341.R1.H2
-- Credit: @vovakirdan

/-!
# Four-almost-primes in primitive progressions and A072341

Unconditional results in this file:

* Progressions.finite. For EVERY n between 1 and 262144 there exists
  1<=k<=62 such that k*sigma(n)+1 is prime. The n=61 boundary of
  this step is also treated explicitly with k=5.
* Progressions.four_ap. In any primitive progression a+W k with
  W>0, 1<=k<=N, (a+W N)^49<=N^99 and N sufficiently large, the
  count R of values with at most four prime factors counted with
  multiplicity satisfies W N <= C log_2(N) phi(W) R.
* Progressions.sigma_many. This gives many four-almost-primes
  1+k sigma(n) even for k^100<=n^99, for every sufficiently large n.

The progression argument generalizes the centered interval sieve
in my PR 283848. Primes dividing the step are omitted from the
divisor family, gaining W/phi(W). For comparison, arXiv:2103.13360
proves a least two-almost-prime bound for large moduli by deeper
methods. These results do not prove the prime assertion.

The finite proof uses a product gcd test. Encode sigma(n) in digit
n-1 of a radix 2^23 sum over divisor pairs d*v=n grouped by d<=v.
Each of the 512 columns is an arithmetico-geometric sum. A binary
tree reads the result and a six-bit multiplier table. Every leaf
is checked via a small-prime test or a common gcd with a factorial.
Compare the packed multipliers and factorial test in PR 274530.
The table is only witness data. Lean checks the entire implication.

The two open estimates compare four and two factors and control
the incidence of inverse prime pairs. Together they would give
many actual primes with multipliers in the power-saving range.
-/

namespace OMA.R_oeis_a072341_R1_H2_R3

/-
We adapt the centered quadratic sieve of my earlier PR 283848 for
intervals. In a progression with step W we remove from the divisor
family the primes dividing W, verify distribution on every coprime
modulus and keep the saved Euler factors in the final bound.
-/
/-
We use the elementary divisor exchange and bounded prime-power tail
from my earlier proof for A103151, PR 282945.
-/
namespace Progressions
open Finset Nat
open scoped ArithmeticFunction Classical
lemma psi_upper (n : ℕ) :
    ∑ d ∈ Ioc 0 n, Λ d ≤ 6*(n:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (x:=(n:ℝ)) (by positivity)
  rw [Chebyshev.psi,Nat.floor_natCast] at h
  have v : Real.log 4 + 4 ≤ 6 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  exact h.trans (mul_le_mul_of_nonneg_right v (by positivity))

lemma divisor_flip {A : Type*} [AddCommMonoid A] (N : ℕ) (g : ℕ → ℕ → A) :
    (∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, g d n) =
    ∑ d ∈ Ioc 0 N, ∑ i ∈ Ioc 0 (N/d), g d (d*i) := by
  have divs (n : ℕ) (hn : n ∈ Ioc 0 N) :
      n.divisors = (Ioc 0 N).filter fun d => d ∣ n := by
    obtain ⟨pn,le⟩ := mem_Ioc.mp hn
    ext d
    constructor
    · intro hd
      obtain ⟨dvd,_⟩ := Nat.mem_divisors.mp hd
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos dvd pn,
        (Nat.le_of_dvd pn dvd).trans le⟩,dvd⟩
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,pn.ne'⟩
  have inner (d : ℕ) (hd : d ∈ Ioc 0 N) :
      (∑ n ∈ Ioc 0 N, if d ∣ n then g d n else 0) = ∑ i ∈ Ioc 0 (N/d),g d (d*i) := by
    have pos := (mem_Ioc.mp hd).1
    have e : (Ioc 0 (N/d)).image (fun i => d*i) = (Ioc 0 N).filter fun n => d∣n := by
      ext n
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨ip,lt⟩ := mem_Ioc.mp hi
        have ub := (Nat.le_div_iff_mul_le pos).mp lt
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos pos ip,by rwa [Nat.mul_comm]⟩,dvd_mul_right _ _⟩
      · intro h
        obtain ⟨mem,dvd⟩ := mem_filter.mp h
        obtain ⟨l,r⟩ := mem_Ioc.mp mem
        exact mem_image.mpr ⟨n/d,mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l dvd) pos,
          Nat.div_le_div_right r⟩, Nat.mul_div_cancel' dvd⟩
    rw [← sum_filter,← e,sum_image (by
      intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left pos eq)]
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, if d ∣ n then g d n else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [divs n hn,sum_filter]
    _ = _ := by rw [sum_comm]; exact sum_congr rfl inner

lemma nonprime_mass : ∃ T : ℝ, 0 ≤ T ∧ ∀ I : Finset ℕ,
    ∑ d ∈ I, (if d.Prime then 0 else Λ d)/(d:ℝ) ≤ T := by
  let f := fun d : ℕ => (if d.Prime then 0 else Λ d)/(d:ℝ)
  have nonneg (d : ℕ) : 0 ≤ f d := by unfold f;split <;> positivity
  have h : Summable f := by
    have e := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
    apply e.congr
    intro d
    have q : (d : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [ArithmeticFunction.vonMangoldt.residueClass,Set.indicator,q,f]
  exact ⟨∑' d,f d,tsum_nonneg nonneg,fun I => h.sum_le_tsum I (fun i _ => nonneg i)⟩

lemma factorial_sum (n : ℕ) :
    n*Real.log n - n ≤ ∑ i ∈ Ioc 0 n, Real.log i := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
    push_cast
    by_cases zero : n=0
    · norm_num [zero]
    have p : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1)/n)
    rw [Real.log_div (by positivity) p.ne'] at h
    have e := (le_sub_iff_add_le.mp h)
    have u := (le_div_iff₀ p).mp e
    linarith only [u,ih]

lemma weighted_sum (n : ℕ) (pos : 0<n) :
    Real.log n - 1 ≤ ∑ i ∈ Ioc 0 n, Λ i/i ∧
    ∑ i ∈ Ioc 0 n, Λ i/i ≤ Real.log n + 6 := by
  let I := Ioc 0 n
  let w := fun d : ℕ => Λ d/d
  let v := fun d : ℕ => ((n/d:ℕ):ℝ)*Λ d
  have eq : ∑ d ∈ I,v d = ∑ i ∈ I,Real.log i := by
    have u := divisor_flip n (fun d _ => Λ d)
    simp only [ArithmeticFunction.vonMangoldt_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at u
    exact u.symm
  have pn : (0:ℝ)<n := by exact_mod_cast pos
  have cmp (d : ℕ) (hd : d ∈ I) :
      v d ≤ n*w d ∧ n*w d ≤ v d + Λ d := by
    have pd := (mem_Ioc.mp hd).1
    have p : (0:ℝ)<d := by exact_mod_cast pd
    have low : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d :=
      (le_div_iff₀ p).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
    have up : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 :=
      (div_le_iff₀ p).mpr (by rw [add_mul,one_mul];exact_mod_cast (show n < n/d*d+d from Nat.lt_div_mul_add pd).le)
    unfold v w
    rw [show (n:ℝ)*(Λ d/d)=n/(d:ℝ)*Λ d by ring]
    exact ⟨mul_le_mul_of_nonneg_right low (by positivity),
      (mul_le_mul_of_nonneg_right up (by positivity)).trans_eq (by ring)⟩
  have small : (∑ i ∈ I,Real.log i) ≤ (n:ℝ)*Real.log n := by
    apply le_trans _ (le_of_eq (show (∑ _i ∈ I,Real.log n)=(n:ℝ)*Real.log n by simp [I]))
    exact sum_le_sum (fun i hi => Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hi).1)
      (by exact_mod_cast (mem_Ioc.mp hi).2))
  constructor
  · apply le_of_mul_le_mul_left _ pn
    rw [mul_sub,mul_one,mul_sum]
    exact (factorial_sum n).trans (eq.ge.trans (sum_le_sum (fun d h => (cmp d h).1)))
  · apply le_of_mul_le_mul_left _ pn
    rw [mul_sum,mul_add,mul_comm (n:ℝ) 6]
    refine (sum_le_sum (fun d h => (cmp d h).2)).trans ?_
    rw [sum_add_distrib,eq]
    exact add_le_add small (psi_upper n)

end Progressions
namespace Progressions
open Finset Nat
open scoped ArithmeticFunction Classical

lemma split_sum (n : ℕ) :
    ∑ d ∈ Ioc 0 n, Λ d/d =
      (∑ p ∈ n.primesLE,Real.log p / p) +
      (∑ d ∈ Ioc 0 n, (if d.Prime then 0 else Λ d)/(d:ℝ)) := by
  have e : n.primesLE = (Ioc 0 n).filter Nat.Prime := by
    ext d
    simp only [Nat.mem_primesLE,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [e,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  by_cases pr : d.Prime
  · simp [pr,ArithmeticFunction.vonMangoldt_apply_prime]
  · simp [pr]

lemma square_terms (n : ℕ) (T : ℝ)
    (tail : ∀ I : Finset ℕ, ∑ d ∈ I, (if d.Prime then 0 else Λ d)/(d:ℝ) ≤ T) :
    ∑ p ∈ n.primesLE,Real.log p / (p:ℝ)^2 ≤ T := by
  have inj : Set.InjOn (fun p : ℕ => p^2) ↑n.primesLE := by
    intro x _ y _ eq
    change x^2=y^2 at eq
    exact Nat.pow_left_injective (by decide : 2≠0) eq
  have h := tail (n.primesLE.image (fun p => p^2))
  rw [sum_image inj] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro p hp
  have pr := (Nat.mem_primesLE.mp hp).2
  have np : ¬(p^2).Prime := by
    intro prime
    have e := (Nat.prime_dvd_prime_iff_eq pr prime).mp (dvd_pow_self _ (by decide))
    nlinarith [pr.two_le]
  rw [if_neg np,ArithmeticFunction.vonMangoldt_apply_pow (by decide : 2≠0),
    ArithmeticFunction.vonMangoldt_apply_prime pr,Nat.cast_pow]

lemma prime_real {p : ℕ} (h : p.Prime) : 1<(p:ℝ) := by exact_mod_cast h.one_lt

theorem mertens :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0<n →
      |(∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)) - Real.log n| ≤ C := by
  obtain ⟨T,pt,ht⟩ := nonprime_mass
  refine ⟨6+2*T,by linarith,?_⟩
  intro n hn
  obtain ⟨low,high⟩ := weighted_sum n hn
  rw [split_sum] at low high
  have np : 0 ≤ ∑ d ∈ Ioc 0 n,(if d.Prime then 0 else Λ d)/(d:ℝ) :=
    sum_nonneg (fun _ _ => by split <;> positivity)
  have a : ∑ p ∈ n.primesLE,Real.log p / p ≤ ∑ p ∈ n.primesLE,Real.log p / ((p:ℝ)-1) := by
    apply sum_le_sum
    intro p hp
    have pr := prime_real (Nat.mem_primesLE.mp hp).2
    exact div_le_div_of_nonneg_left (Real.log_nonneg pr.le) (by linarith) (by linarith)
  have b : ∑ p ∈ n.primesLE,Real.log p / ((p:ℝ)-1) ≤
      (∑ p ∈ n.primesLE,Real.log p / p)+2*∑ p ∈ n.primesLE,Real.log p / (p:ℝ)^2 := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have pr := (Nat.mem_primesLE.mp hp).2
    have two : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
    have pos : 0 < (p:ℝ) := by linarith
    have den : 0 < (p:ℝ)-1 := by linarith
    have lp := Real.log_nonneg (prime_real pr).le
    field_simp
    linarith only [mul_le_mul_of_nonneg_left two lp]
  rw [abs_le]
  constructor
  · linarith only [low,a,ht (Ioc 0 n),pt]
  · linarith only [high,np,b,square_terms n T ht]

end Progressions
namespace Progressions
open Finset Nat
open scoped Classical

lemma log_ratio {x y : ℝ} (px : 0<x) (py : 0<y) :
    (y-x)/y ≤ Real.log y - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos px py)
  rw [Real.log_div px.ne' py.ne'] at h
  rw [sub_div,div_self py.ne']
  linarith

lemma square_weight (S : ℕ → ℝ) (C : ℝ)
    (bound : ∀ n : ℕ, 0<n → |S n-Real.log n| ≤ C) (n : ℕ) (hn : 0<n) :
    (∑ i ∈ Ioc 1 n, (S i-S (i-1))*Real.log i) ≤
      (S n-Real.log n+C+1)*Real.log n+(Real.log n)^2/2 := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    rw [sum_Ioc_succ_top le,Nat.add_sub_cancel]
    apply (add_le_add_left ih _).trans
    have pos : 0 < (n:ℝ) := by exact_mod_cast le
    have up : Real.log (n+1:ℕ) ≤ Real.log n +1 := by
      have g := Real.log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/n by positivity)
      rw [Real.log_div (by positivity) pos.ne'] at g
      have u : ((n:ℝ)+1)/n ≤ 2 := (div_le_iff₀ pos).mpr (by
        have h : (1:ℝ) ≤ n := by exact_mod_cast le
        linarith)
      push_cast
      linarith
    have lo : Real.log n ≤ Real.log (n+1:ℕ) :=
      Real.log_le_log pos (by exact_mod_cast Nat.le_succ n)
    have g : 0 ≤ S n-Real.log n+C+1-(Real.log (n+1:ℕ)-Real.log n)/2 := by
      linarith only [up,(abs_le.mp (bound n le)).1]
    linarith only [mul_nonneg (sub_nonneg.mpr lo) g]

lemma inv_weight (S : ℕ → ℝ) (C : ℝ)
    (bound : ∀ n : ℕ, 0<n → |S n-Real.log n| ≤ C)
    (a b : ℕ) (lo : 1<a) (le : a≤b) :
    (∑ i ∈ Ioc a b, (S i-S (i-1))/Real.log i) ≤
      (Real.log (Real.log b)+(S b-Real.log b-C)/Real.log b) -
      (Real.log (Real.log a)+(S a-Real.log a-C)/Real.log a) := by
  induction b,le using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    rw [sum_Ioc_succ_top le,Nat.add_sub_cancel]
    apply (add_le_add_left ih _).trans
    have pos : 1 < (n:ℝ) := by exact_mod_cast lo.trans_le le
    have inc : Real.log n ≤ Real.log (n+1:ℕ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
    have x := Real.log_pos pos
    have y := x.trans_le inc
    have h := div_le_div_of_nonneg_left (by linarith only [(abs_le.mp (bound n (by omega))).2] :
      0 ≤ C-(S n-Real.log n)) x inc
    simp only [sub_div,div_self x.ne',div_self y.ne'] at h ⊢
    have l := log_ratio x y
    rw [sub_div,div_self y.ne'] at l
    linarith only [h,l]

lemma inv_integral (S : ℕ → ℝ) (C : ℝ)
    (bound : ∀ n : ℕ, 0<n → |S n-Real.log n| ≤ C)
    (T : ℕ) (lo : 1<T) :
    (∑ i ∈ Ioc T (T^8), (S i-S (i-1))/Real.log i) ≤
      Real.log 8 + 2*C/Real.log T := by
  have le : T ≤ T^8 := Nat.le_self_pow (by decide : 8≠0) T
  have a : 0<Real.log T := Real.log_pos (by exact_mod_cast lo)
  have b : 0<Real.log (T^8:ℕ) := Real.log_pos (by exact_mod_cast lo.trans_le le)
  apply (inv_weight S C bound T _ lo le).trans
  have top : (S (T^8)-Real.log (T^8:ℕ)-C)/Real.log (T^8:ℕ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (abs_le.mp (bound _ (by positivity))).2) b.le
  have low : -(2*C/Real.log T) ≤ (S T-Real.log T-C)/Real.log T := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (bound T (by omega))).1]) a.le
  have e : Real.log (Real.log (T^8:ℕ)) = Real.log 8+Real.log (Real.log T) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rw [Real.log_mul (by norm_num) a.ne']
  linarith only [top,low,e]

end Progressions
namespace Progressions
open Finset Nat
open scoped Classical

lemma prime_sum_step (i : ℕ) (gt : 1 < i) :
    (∑ p ∈ i.primesLE, Real.log p / ((p:ℝ)-1)) -
    (∑ p ∈ (i-1).primesLE, Real.log p / ((p:ℝ)-1)) =
    if i.Prime then Real.log i / ((i:ℝ)-1) else 0 := by
  by_cases pr : i.Prime
  · have e : i.primesLE = insert i (i-1).primesLE := by
      ext p
      simp only [mem_insert,Nat.mem_primesLE]
      by_cases h : p=i
      · simp [h,pr]
      · simp [h,show (p ≤ i) ↔ (p ≤ i-1) by omega]
    rw [e,sum_insert (by simp [Nat.mem_primesLE];omega),add_sub_cancel_right,if_pos pr]
  · have e : i.primesLE = (i-1).primesLE := by
      ext p
      simp only [Nat.mem_primesLE]
      by_cases h : p=i
      · simp [h,pr]
      · rw [show (p ≤ i) ↔ (p ≤ i-1) by omega]
    rw [e,sub_self,if_neg pr]

lemma early_cost (C : ℝ) (base : 1 ≤ C)
    (bound : ∀ n : ℕ, 0<n →
      |(∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)) - Real.log n| ≤ C)
    (T : ℕ) (lo : 1<T) (big : 1000*C ≤ Real.log T) :
    ∑ p ∈ T.primesLE,(Real.log p)^2/((p:ℝ)-1) ≤ 51/100*(Real.log T)^2 := by
  let S := fun n : ℕ => ∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)
  have e : T.primesLE = (Ioc 1 T).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_Ioc,Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨h.2.one_lt,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  have cmp : (∑ p ∈ T.primesLE,(Real.log p)^2/((p:ℝ)-1)) =
      (∑ i ∈ Ioc 1 T,(S i-S (i-1))*Real.log i) := by
    rw [e,sum_filter]
    apply sum_congr rfl
    intro i hi
    unfold S
    rw [prime_sum_step i (mem_Ioc.mp hi).1]
    split <;> ring
  rw [cmp]
  apply (square_weight S C bound T (by omega)).trans
  have h : S T - Real.log T ≤ C := (abs_le.mp (bound T (by omega))).2
  have u : S T-Real.log T+C+1 ≤ 1/100*Real.log T := by linarith
  linarith only [mul_le_mul_of_nonneg_right u (show 0≤Real.log T by linarith)]

lemma late_cost (C : ℝ) (base : 1 ≤ C)
    (bound : ∀ n : ℕ, 0<n →
      |(∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)) - Real.log n| ≤ C)
    (T : ℕ) (lo : 1<T) (big : 1000*C ≤ Real.log T) :
    ∑ p ∈ (Ioc T (T^8)).filter Nat.Prime,(8*Real.log T-Real.log p)/((p:ℝ)-1) ≤
      10*Real.log T := by
  let S := fun n : ℕ => ∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)
  let A := (Ioc T (T^8)).filter Nat.Prime
  let y := fun p : ℕ => 1/((p:ℝ)-1)
  have e : (∑ p ∈ A,y p) = (∑ i ∈ Ioc T (T^8),(S i-S (i-1))/Real.log i) := by
    unfold A
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    have gi := lo.trans (mem_Ioc.mp hi).1
    have pos : 0<Real.log i := Real.log_pos (by exact_mod_cast gi)
    unfold S y
    rw [prime_sum_step i gi]
    split
    · field_simp
    · simp
  have w : (∑ p ∈ A,Real.log p/((p:ℝ)-1)) = S (T^8)-S T := by
    have all : (T^8).primesLE = T.primesLE ∪ A := by
      ext p
      simp only [mem_union,Nat.mem_primesLE,mem_filter,mem_Ioc,A]
      have := Nat.le_self_pow (by decide : 8≠0) T
      by_cases h : p.Prime <;> simp [h] ;omega
    have dis : Disjoint T.primesLE A := by
      rw [disjoint_left]
      exact fun _ hp h => (not_lt_of_ge (Nat.mem_primesLE.mp hp).1)
        (mem_Ioc.mp (mem_filter.mp h).1).1
    unfold S
    rw [all,sum_union dis,add_sub_cancel_left]
  have lt : 0<Real.log T := by linarith
  have low : 7*Real.log T-2*C ≤ S (T^8)-S T := by
    have a : -C ≤ S (T^8)-Real.log (T^8:ℕ) := (abs_le.mp (bound _ (by positivity))).1
    have b : S T-Real.log T ≤ C := (abs_le.mp (bound T (by omega))).2
    rw [Nat.cast_pow,Real.log_pow] at a
    push_cast at a
    linarith only [a,b]
  have cap := e.le.trans (inv_integral S C bound T lo)
  have u : (∑ p ∈ A, y p)*Real.log T ≤ Real.log 8*Real.log T +2*C := by
    have h := mul_le_mul_of_nonneg_right cap lt.le
    rwa [add_mul,div_mul_cancel₀ _ lt.ne'] at h
  have v : Real.log 8 ≤ 209/100 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have main : (∑ p ∈ A,(8*Real.log T-Real.log p)/((p:ℝ)-1)) =
      8*(∑ p ∈ A,y p)*Real.log T - (S (T^8)-S T) := by
    rw [← w,mul_sum,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold y
    ring
  exact main.le.trans (by linarith only [u,low,big,base,mul_le_mul_of_nonneg_right v lt.le])

end Progressions
namespace Progressions
open Finset Nat
open scoped Classical

lemma cost_pos {T p : ℕ} (h : p ∈ (T^8).primesLE) :
    0 ≤ 8*Real.log T - Real.log p := by
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp h
  have cmp := Real.log_le_log (by exact_mod_cast pr.pos : 0<(p:ℝ))
    (show (p:ℝ) ≤ ((T^8:ℕ):ℝ) by exact_mod_cast le)
  rw [Nat.cast_pow,Real.log_pow] at cmp
  norm_num at cmp
  exact sub_nonneg.mpr cmp

lemma expected (T : ℕ) (lo : 1<T) (C : ℝ) (base : 1 ≤ C)
    (bound : ∀ n : ℕ, 0<n →
      |(∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)) - Real.log n| ≤ C)
    (big : 1000*C ≤ Real.log T) (G B : ℝ) (pg : 0≤G) (pb : 0≤B)
    (norm : 98/100*(Real.log T)^2*G ≤ B) :
    (∑ p ∈ (T^8).primesLE, (8*Real.log T-Real.log p)/((p:ℝ)-1)*
      min (G*(Real.log p)^2) B) ≤ 29/2*Real.log T*B := by
  let L := Real.log T
  have pl : 0<L := by unfold L;linarith
  let f := fun p : ℕ => (8*L-Real.log p)/((p:ℝ)-1)*min (G*(Real.log p)^2) B
  let Q := (Ioc T (T^8)).filter Nat.Prime
  have le : T ≤ T^8 := Nat.le_self_pow (by decide) _
  have sub : T.primesLE ⊆ (T^8).primesLE := Nat.primesLE_mono le
  have eq : (T^8).primesLE = T.primesLE ∪ Q := by
    ext p
    simp only [Q,mem_filter,mem_union,Nat.mem_primesLE,mem_Ioc]
    by_cases h : p.Prime <;> simp [h]
    omega
  have d : Disjoint T.primesLE Q := by
    rw [disjoint_left]
    exact fun _ a b => (not_lt_of_ge (Nat.mem_primesLE.mp a).1) (mem_Ioc.mp (mem_filter.mp b).1).1
  have pos (p : ℕ) (h : p ∈ (T^8).primesLE) : 0 ≤ (8*L-Real.log p)/((p:ℝ)-1) :=
    div_nonneg (cost_pos h) (sub_nonneg.mpr (prime_real (Nat.mem_primesLE.mp h).2).le)
  have a : ∑ p ∈ T.primesLE, f p ≤ 9/2*L*B := by
    calc
      _ ≤ ∑ p ∈ T.primesLE, 8*L*G*((Real.log p)^2/((p:ℝ)-1)) := by
        apply sum_le_sum
        intro p hp
        have pr := prime_real (Nat.mem_primesLE.mp hp).2
        unfold f
        apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (pos p (sub hp))).trans
        calc
          _ ≤ 8*L/((p:ℝ)-1)*(G*(Real.log p)^2) := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (sub_le_self _ (Real.log_nonneg pr.le))
              (sub_nonneg.mpr pr.le)) (by positivity)
          _ = _ := by ring
      _ ≤ 8*L*G*(51/100*L^2) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (early_cost C base bound T lo big) (by positivity)
      _ ≤ _ := by
        change 98/100*L^2*G ≤ B at norm
        linarith only [mul_le_mul_of_nonneg_left norm pl.le,
          mul_nonneg (pow_nonneg pl.le 3) pg]
  have b : ∑ p ∈ Q, f p ≤ 10*L*B := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (late_cost C base bound T lo big) pb)
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    have mem : p ∈ (T^8).primesLE := by rw [eq]; exact mem_union_right _ hp
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (pos p mem)
  change ∑ p ∈ (T^8).primesLE, f p ≤ 29/2*L*B
  rw [eq,sum_union d]
  linarith only [a,b]

lemma geometric (q : ℕ) (pr : q.Prime) (H : ℕ) :
    (∑ a ∈ Ioc 0 H,1/(q:ℝ)^a) ≤ 1/((q:ℝ)-1) := by
  have p := prime_real pr
  have pos : 0 < (q:ℝ)-1 := by linarith
  have h : (∑ a ∈ Ioc 0 H,1/(q:ℝ)^a)*((q:ℝ)-1) = 1-1/(q:ℝ)^H := by
    induction H with
    | zero => simp
    | succ k ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le k),add_mul,ih,pow_succ]
      field_simp
      ring
  exact (le_div_iff₀ pos).mpr (h.le.trans (sub_le_self _ (by positivity)))

end Progressions
namespace Progressions
open Finset Nat
open scoped Classical

lemma harvest_algebra {L N z H G B E g x y : ℝ} (pl : 0<L) (pn : 0≤N)
    (pg : 1≤G) (pb : 1≤B) (nn : 0≤g)
    (norm : 98/100*L^2*G ≤ B)
    (small : 4*(z*8*H+15)*E ≤ N)
    (total : N*B-E ≤ x+y)
    (paid : 15*L*y ≤ N*(29/2*L*B)+z*(8*L*(H*E)))
    (cap : x ≤ g*(32*L*G)^2) :
    N ≤ 64000*G*g := by
  have slack : L*N*B ≤ 60*L*x := by
    have e : 4*(z*8*H+15)*E ≤ N*B := small.trans (le_mul_of_one_le_right pn pb)
    linarith only [mul_le_mul_of_nonneg_left e pl.le,
      mul_le_mul_of_nonneg_left total pl.le,paid]
  have low : N*B ≤ 60*x := by
    apply le_of_mul_le_mul_left _ pl
    linarith only [slack]
  have g0 : 0<G := lt_of_lt_of_le zero_lt_one pg
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<98*L^2*G by positivity)
  linarith only [low,mul_le_mul_of_nonneg_left norm pn,cap,
    mul_nonneg nn (sq_nonneg (L*G))]

lemma harvest (I : Finset ℕ) (F : ℕ → ℝ) (N H T : ℕ)
    (G B E : ℝ) (lo : 1<T)
    (pg : 1≤G) (pb : 1≤B) (norm : 98/100*(Real.log T)^2*G ≤ B)
    (small : 4*((T:ℝ)^8*8*H+15)*E ≤ N)
    (total : N*B-E ≤ ∑ n ∈ I,(F n)^2)
    (paid : 15*Real.log T*(∑ n ∈ I.filter (fun n => 4<n.primeFactorsList.length),(F n)^2) ≤
      N*(29/2*Real.log T*B)+(T:ℝ)^8*(8*Real.log T*(H*E)))
    (cap : ∀ n ∈ I, n.primeFactorsList.length ≤ 4 → |F n| ≤ 32*Real.log T*G) :
    (N:ℝ) ≤ 64000*G*(I.filter (fun n => n.primeFactorsList.length ≤ 4)).card := by
  let A := I.filter (fun n => n.primeFactorsList.length ≤ 4)
  have both : (∑ n ∈ I,(F n)^2) = (∑ n ∈ A,(F n)^2) +
      (∑ n ∈ I.filter (fun n => 4<n.primeFactorsList.length),(F n)^2) := by
    simpa only [A,not_le] using (sum_filter_add_sum_filter_not I
      (fun n => n.primeFactorsList.length≤4) (fun n => (F n)^2)).symm
  have upper : (∑ n ∈ A,(F n)^2) ≤ (A.card:ℝ)*(32*Real.log T*G)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro n hn
    obtain ⟨mem,few⟩ := mem_filter.mp hn
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (cap n mem few) _
  exact harvest_algebra (Real.log_pos (by exact_mod_cast lo)) (by positivity)
    pg pb (Nat.cast_nonneg _) norm small (total.trans_eq both) paid upper

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma product_one {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S,p := prod_pos (fun p hp => (h p hp).pos)

lemma product_log {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) :
    Real.log (∏ p ∈ S,p : ℕ) = ∑ p ∈ S, Real.log p := by
  rw [Nat.cast_prod,Real.log_prod]
  exact fun p hp => (Nat.cast_ne_zero.mpr (h p hp).ne_zero)

lemma in_universe {D : ℕ} {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime)
    (le : (∏ p ∈ S,p) ≤ D) : S ⊆ D.primesLE := by
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (product_one h)
    (dvd_prod_of_mem _ hp)).trans le,h p hp⟩

lemma family (W : ℕ) (D : ℕ) :
    ∃ A : Finset (Finset ℕ), ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ D ∧ (∀ p ∈ S,p.Coprime W) := by
  refine ⟨D.primesLE.powerset.filter (fun S => (∏ p ∈ S,p) ≤ D ∧ ∀ p ∈ S,p.Coprime W),?_⟩
  intro S
  rw [mem_filter,mem_powerset]
  exact ⟨fun h => ⟨fun p hp => (Nat.mem_primesLE.mp (h.1 hp)).2,h.2⟩,
    fun h => ⟨in_universe h.1 h.2.1,h.2⟩⟩

lemma domain_size (W : ℕ) (D : ℕ) (A : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ D ∧ (∀ p ∈ S,p.Coprime W)) : A.card ≤ D := by
  let f := fun S : Finset ℕ => ∏ p ∈ S,p
  have inv (S : Finset ℕ) (h : S ∈ A) : (f S).primeFactors=S :=
    Nat.primeFactors_prod ((spec S).mp h).1
  have inj : Set.InjOn f ↑A := by
    intro S h T k e
    rw [← inv S h,← inv T k,e]
  have sub : A.image f ⊆ Ioc 0 D := by
    intro d hd
    obtain ⟨S,h,rfl⟩ := mem_image.mp hd
    obtain ⟨p,b,coS⟩ := (spec S).mp h
    exact mem_Ioc.mpr ⟨product_one p,b⟩
  simpa [Finset.card_image_of_injOn inj] using card_le_card sub

lemma exchange (W : ℕ) (D : ℕ) (A : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ D ∧ (∀ p ∈ S,p.Coprime W))
    (q : ℕ) (pr : q.Prime) (coq : q.Coprime W) (f : Finset ℕ → ℝ) :
    (∑ S ∈ A.filter (fun S => q ∈ S),f S) =
      ∑ S ∈ (A.filter (fun S => q ∉ S)).filter
        (fun S => q*(∏ p ∈ S,p) ≤ D), f (insert q S) := by
  symm
  refine sum_bij' (fun S _ => insert q S) (fun S _ => S.erase q) ?_ ?_ ?_ ?_ ?_
  · intro S h
    obtain ⟨m,le⟩ := mem_filter.mp h
    obtain ⟨a,n⟩ := mem_filter.mp m
    have allowed (p : ℕ) (hp : p ∈ insert q S) : p.Coprime W := by
      rcases mem_insert.mp hp with rfl|u
      · exact coq
      · exact ((spec S).mp a).2.2 p u
    refine mem_filter.mpr ⟨(spec _).mpr ⟨?_,by rwa [prod_insert n],allowed⟩,mem_insert_self _ _⟩
    intro p hp
    rcases mem_insert.mp hp with rfl|u
    · exact pr
    · exact ((spec S).mp a).1 p u
  · intro S h
    obtain ⟨m,mem⟩ := mem_filter.mp h
    obtain ⟨a,le,coS⟩ := (spec S).mp m
    have cap : q*(∏ p ∈ S.erase q,p) ≤ D := by
      rwa [Finset.mul_prod_erase S (fun x => x) mem]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(spec _).mpr
      ⟨fun p hp => a p (mem_erase.mp hp).2,(Nat.le_mul_of_pos_left _ pr.pos).trans cap,
        fun p hp => coS p (mem_erase.mp hp).2⟩,
      notMem_erase _ _⟩,cap⟩
  · intro S h
    exact erase_insert ((mem_filter.mp (mem_filter.mp h).1).2)
  · intro S h
    exact insert_erase (mem_filter.mp h).2
  · intro S _
    rfl

lemma weight_nonneg {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) :
    0 ≤ ∏ p ∈ S, 1/((p:ℝ)-1) :=
  prod_nonneg (fun p hp => div_nonneg zero_le_one (sub_nonneg.mpr (prime_real (h p hp)).le))

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma swap_weight (W : ℕ) (D : ℕ) (A : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ D ∧ (∀ p ∈ S,p.Coprime W))
    (w : Finset ℕ → ℝ) (hw : ∀ S, w S = ∏ p ∈ S,1/((p:ℝ)-1)) :
    ∑ S ∈ A, w S * Real.log (∏ p ∈ S,p : ℕ) ≤
      ∑ S ∈ A, w S * ∑ p ∈ (D/(∏ q ∈ S,q)).primesLE, Real.log p / ((p:ℝ)-1) := by
  let V := fun S : Finset ℕ => ∏ p ∈ S,p
  let g := fun p : ℕ => Real.log p / ((p:ℝ)-1)
  have shift (q : ℕ) (hq : q ∈ D.primesLE) :
      ∑ S ∈ A, (if q ∈ S then w S*Real.log q else 0) ≤
      ∑ S ∈ A, if q*V S ≤ D then w S*g q else 0 := by
    have pr := (Nat.mem_primesLE.mp hq).2
    by_cases coq : q.Coprime W
    swap
    · apply sum_le_sum
      intro S h
      obtain ⟨ps,_,ok⟩ := (spec _).mp h
      have ne : q ∉ S := fun hn => coq (ok _ hn)
      rw [if_neg ne]
      split
      · have den := prime_real pr
        rw [hw]
        exact mul_nonneg (weight_nonneg ps)
          (div_nonneg (Real.log_nonneg den.le) (sub_nonneg.mpr den.le))
      · exact le_rfl
    rw [← sum_filter,← sum_filter,exchange W D A spec q pr coq]
    let B := (A.filter (fun S => q ∉ S)).filter (fun S => q*V S ≤ D)
    have sub : B ⊆ A.filter (fun S => q*V S ≤ D) := by
      intro S h
      obtain ⟨m,le⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp m).1,le⟩
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub ?_)
    · apply sum_congr rfl
      intro S h
      have n := (mem_filter.mp (mem_filter.mp h).1).2
      rw [hw,prod_insert n,hw]
      unfold g
      ring
    · intro S h _
      have a : 0 ≤ w S := by rw [hw];exact weight_nonneg ((spec _).mp (mem_filter.mp h).1).1
      have b : 0 ≤ g q := div_nonneg (Real.log_nonneg (prime_real pr).le)
        (sub_nonneg.mpr (prime_real pr).le)
      exact mul_nonneg a b
  have bound := sum_le_sum shift
  rw [sum_comm, sum_comm (s:=D.primesLE)] at bound
  apply le_trans _ (bound.trans _)
  · apply sum_le_sum
    intro S h
    obtain ⟨pr,le,coS⟩ := (spec _).mp h
    have eq : D.primesLE.filter (fun q => q ∈ S) = S := by
      have sub := in_universe pr le
      ext q
      simp only [mem_filter]
      exact ⟨fun z => z.2,fun z => ⟨sub z,z⟩⟩
    rw [← sum_filter,eq,product_log pr,mul_sum]
  · apply sum_le_sum
    intro S h
    obtain ⟨pr,le,coS⟩ := (spec _).mp h
    have p : 0 < V S := product_one pr
    have eq : D.primesLE.filter (fun q => q*V S ≤ D) = (D/V S).primesLE := by
      ext q
      rw [mem_filter,Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_div_iff_mul_le p]
      exact ⟨fun z => ⟨z.2,z.1.2⟩,fun z =>
        ⟨⟨(Nat.le_mul_of_pos_right _ p).trans z.1,z.2⟩,z.1⟩⟩
    rw [← sum_filter,eq,← mul_sum]

lemma average (W : ℕ) (D : ℕ) (A : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ D ∧ (∀ p ∈ S,p.Coprime W))
    (w v : Finset ℕ → ℝ) (hw : ∀ S, w S = ∏ p ∈ S,1/((p:ℝ)-1))
    (hv : ∀ S, v S = Real.log D - Real.log (∏ p ∈ S,p : ℕ))
    (C : ℝ) (bound : ∀ n : ℕ, 0<n →
      |(∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)) - Real.log n| ≤ C) :
    (Real.log D-C)*(∑ S ∈ A,w S) ≤ 2*∑ S ∈ A,w S*v S := by
  let d := fun S : Finset ℕ => ∏ p ∈ S,p
  have upper (S : Finset ℕ) (hs : S ∈ A) :
      w S*(∑ p ∈ (D/d S).primesLE,Real.log p / ((p:ℝ)-1)) ≤ w S*(v S+C) := by
    obtain ⟨pr,le,coS⟩ := (spec _).mp hs
    have pos : 0<d S := product_one pr
    have pd : 0<(d S:ℝ) := by exact_mod_cast pos
    have pt := Nat.div_pos le pos
    have n : 0<D := pos.trans_le le
    have wn : 0 ≤ w S := by rw [hw];exact weight_nonneg pr
    have cmp : ((D/d S:ℕ):ℝ) ≤ D/(d S:ℝ) :=
      (le_div_iff₀ pd).mpr (by exact_mod_cast Nat.div_mul_le_self D _)
    have u := Real.log_le_log (by exact_mod_cast pt) cmp
    rw [Real.log_div (by positivity) pd.ne'] at u
    apply mul_le_mul_of_nonneg_left _ wn
    rw [hv]
    change _ ≤ Real.log D - Real.log (d S) + C
    linarith only [u,(abs_le.mp (bound _ pt)).2]
  have h := (swap_weight W D A spec w hw).trans (sum_le_sum upper)
  have left : (∑ S ∈ A, w S * Real.log (∏ p ∈ S,p : ℕ)) =
      Real.log D*(∑ S ∈ A,w S) - ∑ S ∈ A,w S*v S := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    rw [hv]
    ring
  rw [left] at h
  simp_rw [mul_add] at h
  rw [sum_add_distrib,← sum_mul] at h
  linarith only [h]

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma norm_est (W : ℕ) (T : ℕ) (lo : 1<T) (A : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ T^2 ∧ (∀ p ∈ S,p.Coprime W))
    (w v : Finset ℕ → ℝ) (hw : ∀ S, w S = ∏ p ∈ S,1/((p:ℝ)-1))
    (hv : ∀ S, v S = Real.log (T^2:ℕ) - Real.log (∏ p ∈ S,p : ℕ))
    (C : ℝ) (base : 1 ≤ C) (bound : ∀ n : ℕ, 0<n →
      |(∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)) - Real.log n| ≤ C)
    (big : 1000*C ≤ Real.log T) :
    1 ≤ ∑ S ∈ A,w S ∧
    98/100*(Real.log T)^2*(∑ S ∈ A,w S) ≤ ∑ S ∈ A,w S*(v S)^2 := by
  let L := Real.log T
  have pl : 0 < L := by unfold L;linarith
  have wn (S : Finset ℕ) (hs : S ∈ A) : 0 ≤ w S := by
    rw [hw];exact weight_nonneg ((spec _).mp hs).1
  have h0 := sum_nonneg wn
  have e : (∅ : Finset ℕ) ∈ A := (spec _).mpr ⟨by simp,by rw [prod_empty];exact Nat.one_le_pow _ _ (by omega),by simp⟩
  have a := average W _ A spec w v hw hv C bound
  rw [Nat.cast_pow,Real.log_pow] at a
  push_cast at a
  have h : 0 ≤ ∑ S ∈ A,w S*(v S-L)^2 :=
    sum_nonneg fun S hs => mul_nonneg (wn S hs) (sq_nonneg _)
  have eq : (∑ S ∈ A,w S*(v S-L)^2) =
      (∑ S ∈ A,w S*(v S)^2) - 2*L*(∑ S ∈ A,w S*v S) + L^2*∑ S ∈ A,w S := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    ring
  refine ⟨?_,?_⟩
  · have := Finset.single_le_sum wn e
    rwa [hw,prod_empty] at this
  · have b : C ≤ (2/100)*L := by unfold L;linarith
    change (2*L-C)*(∑ S ∈ A,w S) ≤ _ at a
    change 98/100*L^2*(∑ S ∈ A,w S) ≤ _
    linarith only [eq,h,mul_le_mul_of_nonneg_left a pl.le,
      mul_le_mul_of_nonneg_right b (mul_nonneg pl.le h0)]

lemma euler_weight (D : ℕ) (p : ℕ) (hp : p ∈ D.primesLE) :
    0 < (p:ℝ)-1 := sub_pos.mpr (prime_real (Nat.mem_primesLE.mp hp).2)

lemma euler_upper (C : ℝ) (bound : ∀ n : ℕ, 0<n →
    |(∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)) - Real.log n| ≤ C) :
    ∃ K : ℝ, 0<K ∧ ∀ T : ℕ, 1<T →
      ∏ p ∈ (T^2).primesLE, (1+1/((p:ℝ)-1)) ≤ K*Real.log T := by
  let S := fun n : ℕ => ∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)
  let B := 1-Real.log (Real.log 2)-(S 2-Real.log 2-C)/Real.log 2
  refine ⟨2*Real.exp B,by positivity,?_⟩
  intro T ht
  let D := T^2
  have le : 2≤D := le_trans ht (Nat.le_self_pow (by decide : 2≠0) T)
  let P := D.primesLE
  let A := (Ioc 2 D).filter Nat.Prime
  let y := fun p : ℕ => 1/((p:ℝ)-1)
  have eq : P = insert 2 A := by
    ext p
    simp only [P,A,Nat.mem_primesLE,mem_insert,mem_filter,mem_Ioc]
    by_cases h : p=2
    · simp [h,le,Nat.prime_two]
    by_cases pr : p.Prime
    · have := pr.two_le
      simp only [pr,h,and_true,false_or]
      omega
    · simp [pr,h]
  have e : (∑ p ∈ A,y p) = (∑ i ∈ Ioc 2 D,(S i-S (i-1))/Real.log i) := by
    unfold A
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    have gi : 1 < i := lt_trans (by decide) (mem_Ioc.mp hi).1
    have pos : 0<Real.log i := Real.log_pos (by exact_mod_cast gi)
    unfold S y
    rw [prime_sum_step i gi]
    split
    · field_simp
    · simp
  have a := e.le.trans (inv_weight S C bound 2 D (by decide) le)
  have b : (S D-Real.log D-C)/Real.log D ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (abs_le.mp (bound _ (by omega))).2)
      (Real.log_nonneg (by exact_mod_cast (show 1≤D by omega)))
  have cap : ∑ p ∈ P,y p ≤ Real.log (Real.log D) + B := by
    rw [eq,sum_insert (by simp [A])]
    have y2 : y 2=1 := by norm_num [y]
    norm_num only [Nat.cast_ofNat] at a
    unfold B
    linarith only [a,b,y2]
  have pos (p : ℕ) (hp : p ∈ P) : 0<1+y p :=
    add_pos zero_lt_one (div_pos zero_lt_one (euler_weight D p hp))
  have step : Real.log (∏ p ∈ P, (1+y p)) ≤ Real.log (Real.log D) + B := by
    rw [Real.log_prod (fun p hp => (pos p hp).ne')]
    exact (sum_le_sum (fun p hp => (Real.log_le_sub_one_of_pos (pos p hp)).trans_eq
      (by ring : 1+y p-1=y p))).trans cap
  have h := Real.exp_le_exp.mpr step
  rw [Real.exp_log (prod_pos pos),Real.exp_add,
    Real.exp_log (Real.log_pos (by exact_mod_cast (show 1<D by omega)))] at h
  have ld : Real.log D = 2*Real.log T := by
    unfold D
    rw [Nat.cast_pow,Real.log_pow]
    push_cast
    rfl
  rw [ld] at h
  exact h.trans_eq (by ring)

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma v_range (D : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S,p.Prime)
    (le : (∏ p ∈ S,p) ≤ D) :
    0 ≤ Real.log D-Real.log (∏ p ∈ S,p : ℕ) ∧
    Real.log D-Real.log (∏ p ∈ S,p : ℕ) ≤ Real.log D := by
  have pos := product_one pr
  exact ⟨sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast le)),
    sub_le_self _ (Real.log_nonneg (by exact_mod_cast pos))⟩

lemma clipped (W : ℕ) (D : ℕ) (A : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ D ∧ (∀ p ∈ S,p.Coprime W))
    (v : Finset ℕ → ℝ)
    (hv : ∀ S, v S = Real.log D - Real.log (∏ p ∈ S,p : ℕ))
    (Z : Finset ℕ → ℕ → ℝ)
    (hz : ∀ U n, Z U n = ∏ p ∈ U, if p∣n then (-1:ℝ) else 1/((p:ℝ)-1))
    (q n : ℕ) (pr : q.Prime) (coq : q.Coprime W) (div : q∣n) :
    (∑ S ∈ A,v S*Z S n) =
      ∑ S ∈ A.filter (fun S => q ∉ S),min (Real.log q) (v S)*Z S n := by
  rw [← sum_filter_add_sum_filter_not A (fun S => q ∈ S),exchange W D A spec q pr coq]
  rw [sum_filter (fun S : Finset ℕ => q*(∏ p ∈ S,p) ≤ D),← sum_add_distrib]
  apply sum_congr rfl
  intro S hs
  obtain ⟨mem,non⟩ := mem_filter.mp hs
  obtain ⟨ps,le,coS⟩ := (spec S).mp mem
  have pos := product_one ps
  have dp := pos.trans_le le
  have qp : (0:ℝ)<q := by exact_mod_cast pr.pos
  have vq : v (insert q S) = v S-Real.log q := by
    rw [hv,hv,prod_insert non,Nat.cast_mul,Real.log_mul qp.ne'
      (by exact_mod_cast pos.ne')]
    ring
  have zq : Z (insert q S) n = -Z S n := by
    rw [hz,hz,prod_insert non,if_pos div,neg_one_mul]
  have log : Real.log (q*(∏ p ∈ S,p) : ℕ) =
      Real.log q+Real.log (∏ p ∈ S,p : ℕ) := by
    rw [Nat.cast_mul,Real.log_mul qp.ne' (by exact_mod_cast pos.ne')]
  split_ifs with h
  · have cmp := Real.log_le_log
      (by exact_mod_cast (Nat.mul_pos pr.pos pos) : (0:ℝ)<((q*(∏ p ∈ S,p):ℕ):ℝ))
      (show ((q*(∏ p ∈ S,p):ℕ):ℝ) ≤ D by exact_mod_cast h)
    have l : Real.log q ≤ v S := by rw [hv]; linarith only [log,cmp]
    rw [vq,zq,min_eq_left l]
    ring
  · have cmp := Real.log_le_log (by exact_mod_cast dp : (0:ℝ)<D)
      (show (D:ℝ) ≤ ((q*(∏ p ∈ S,p):ℕ):ℝ) by exact_mod_cast (not_le.mp h).le)
    have l : v S ≤ Real.log q := by rw [hv];linarith only [log,cmp]
    rw [min_eq_right l,zero_add]

lemma clipped_norm (W : ℕ) (D : ℕ) (A : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ D ∧ (∀ p ∈ S,p.Coprime W))
    (w v : Finset ℕ → ℝ) (hw : ∀ U, w U = ∏ p ∈ U,1/((p:ℝ)-1))
    (hv : ∀ S, v S = Real.log D - Real.log (∏ p ∈ S,p : ℕ))
    (q : ℕ) (pr : q.Prime) :
    (∑ S ∈ A.filter (fun S => q ∉ S),w S*(min (Real.log q) (v S))^2) ≤
      min ((∑ S ∈ A, w S)*(Real.log q)^2) (∑ S ∈ A,w S*(v S)^2) := by
  rw [sum_mul]
  have h (S : Finset ℕ) (hs : S ∈ A) :
      0 ≤ w S ∧ 0 ≤ min (Real.log q) (v S) := by
    obtain ⟨p,b,coS⟩ := (spec _).mp hs
    rw [hw,hv]
    exact ⟨weight_nonneg p,le_min (Real.log_nonneg (prime_real pr).le) (v_range D S p b).1⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ A) (by
    intro S hs _
    exact mul_nonneg (h _ hs).1 (sq_nonneg _)))
  exact le_min (sum_le_sum fun S hs => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h _ hs).2 (min_le_left _ _) 2) (h _ hs).1)
    (sum_le_sum fun S hs => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (h _ hs).2 (min_le_right _ _) 2) (h _ hs).1)

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma cap_norm (W : ℕ) (D : ℕ) (A : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ D ∧ (∀ p ∈ S,p.Coprime W))
    (w : Finset ℕ → ℝ) (hw : ∀ U, w U = ∏ p ∈ U,1/((p:ℝ)-1)) :
    ∑ S ∈ A,w S ≤ ∏ p ∈ D.primesLE.filter (fun p => p.Coprime W), (1+1/((p:ℝ)-1)) := by
  have sub : A ⊆ (D.primesLE.filter (fun p => p.Coprime W)).powerset := by
    intro S h
    obtain ⟨p,b,coS⟩ := (spec _).mp h
    exact mem_powerset.mpr (fun q hq => mem_filter.mpr ⟨in_universe p b hq,coS q hq⟩)
  rw [prod_one_add]
  simp_rw [hw]
  exact sum_le_sum_of_subset_of_nonneg sub (fun S h _ =>
    weight_nonneg fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp (mem_powerset.mp h hp)).1).2)

lemma value (W : ℕ) (D n : ℕ) (pn : 0<n) (few : n.primeFactorsList.length ≤ 4)
    (A : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ D ∧ (∀ p ∈ S,p.Coprime W))
    (w v : Finset ℕ → ℝ) (hw : ∀ U, w U = ∏ p ∈ U,1/((p:ℝ)-1))
    (hv : ∀ S, v S = Real.log D - Real.log (∏ p ∈ S,p : ℕ))
    (Z : Finset ℕ → ℕ → ℝ)
    (hz : ∀ U m, Z U m = ∏ p ∈ U, if p∣m then (-1:ℝ) else 1/((p:ℝ)-1)) :
    |∑ S ∈ A,v S*Z S n| ≤ 16*Real.log D*∑ S ∈ A,w S := by
  let f := fun S : Finset ℕ => S.filter (fun p => p ∣ n)
  let g := fun S : Finset ℕ => S.filter (fun p => ¬p ∣ n)
  let h := fun S => (f S,g S)
  let P := n.primeFactors.powerset
  have pn0 (S : Finset ℕ) (hs : S ∈ A) : 0 ≤ w S := by
    rw [hw]
    exact weight_nonneg ((spec _).mp hs).1
  have parse (S : Finset ℕ) : (h S).1 ∪ (h S).2=S := filter_union_filter_not_eq _ _
  have inj : Set.InjOn h ↑A := by
    intro S _ T _ eq
    exact (parse S).symm.trans (by rw [eq,parse])
  have sub : A.image h ⊆ P ×ˢ A := by
    intro u hu
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨pr,cap,coS⟩ := (spec _).mp hs
    refine mem_product.mpr ⟨mem_powerset.mpr ?_,(spec _).mpr ⟨?_,?_,fun p hp => coS p (mem_filter.mp hp).1⟩⟩
    · intro p hp
      obtain ⟨m,d⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pr p m,d,pn.ne'⟩
    · exact fun p hp => pr p (mem_filter.mp hp).1
    · exact le_trans (Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
        (fun p hp _ => (pr p hp).pos)) cap
  have small : P.card ≤ 16 := by
    have le : n.primeFactors.card ≤ 4 :=
      (List.toFinset_card_le n.primeFactorsList).trans few
    unfold P
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) le
  have val (S : Finset ℕ) (hs : S ∈ A) : |Z S n|=w (g S) := by
    rw [hz,hw,Finset.abs_prod]
    unfold g
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    have le := prime_real (((spec S).mp hs).1 p hp)
    by_cases d : p∣n
    · simp [d]
    · rw [if_neg d,if_pos d,abs_of_pos (div_pos (by norm_num : (0:ℝ)<1) (sub_pos.mpr le))]
  have e : (∑ S ∈ A,w (g S)) ≤ 16 * ∑ S ∈ A,w S := by
    let WW := fun x : Finset ℕ × Finset ℕ => w x.2
    change (∑ S ∈ A,WW (h S)) ≤ _
    rw [← sum_image inj]
    apply (sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => pn0 _ (mem_product.mp hx).2)).trans
    rw [sum_product]
    change (∑ _x ∈ P, ∑ y ∈ A, w y) ≤ _
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (sum_nonneg pn0)
  have pl := Real.log_natCast_nonneg D
  calc
    _ ≤ ∑ S ∈ A,|v S*Z S n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ A,Real.log D*w (g S) := by
      apply sum_le_sum
      intro S hs
      obtain ⟨pr,le,coS⟩ := (spec S).mp hs
      obtain ⟨a,b⟩ := v_range D S pr le
      rw [abs_mul,hv,abs_of_nonneg a,← val S hs]
      exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,mul_comm (16:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left e pl

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma mult_initial (X m : ℕ) :
    (∑ n ∈ Ioc 0 X, if m∣n then (1:ℝ) else 0) = ((X/m:ℕ):ℝ) := by
  induction X with
  | zero => simp
  | succ x ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le x),ih,Nat.succ_div]
    split <;> simp_all

lemma mult_interval (X N m : ℕ) (pm : 0 < m) :
    |(∑ n ∈ Ioc X (X+N), if m∣n then (1:ℝ) else 0) - N/(m:ℝ)| ≤ 1 := by
  let f := fun n => if m∣n then (1:ℝ) else 0
  have s : (∑ n ∈ Ioc 0 X,f n) + ∑ n ∈ Ioc X (X+N),f n = ∑ n ∈ Ioc 0 (X+N),f n := by
    have d : Disjoint (Ioc 0 X) (Ioc X (X+N)) := by
      rw [disjoint_left]
      exact fun _ a b => (not_lt_of_ge (mem_Ioc.mp a).2) (mem_Ioc.mp b).1
    have e : Ioc 0 X ∪ Ioc X (X+N) = Ioc 0 (X+N) := by
      ext i
      simp only [mem_union,mem_Ioc]
      omega
    rw [← sum_union d,e]
  unfold f at s
  rw [mult_initial,mult_initial (X+N)] at s
  have pos : 0 < (m:ℝ) := by exact_mod_cast pm
  have bounds (n : ℕ) :
      ((n/m:ℕ):ℝ) ≤ (n:ℝ)/m ∧ (n:ℝ)/m ≤ ((n/m:ℕ):ℝ)+1 := by
    rw [le_div_iff₀ pos,div_le_iff₀ pos,add_mul,one_mul]
    exact ⟨by exact_mod_cast Nat.div_mul_le_self n m,
      by exact_mod_cast (show n < n/m*m+m from Nat.lt_div_mul_add pm).le⟩
  have h := bounds (X+N)
  rw [Nat.cast_add,add_div] at h
  rw [abs_le]
  constructor <;> linarith only [s,h,bounds X]

lemma distribution (W N : ℕ) (I : Finset ℕ)
    (grid : ∀ d : ℕ, 0<d → d.Coprime W →
      |(∑ n ∈ I, if d∣n then (1:ℝ) else 0)-N/(d:ℝ)| ≤ 1) (a b : ℕ → ℝ) (P : Finset ℕ) :
    ∀ m : ℕ, 0 < m → m.Coprime W → (∀ p ∈ P, p.Prime ∧ p.Coprime m ∧ p.Coprime W) →
    |(∑ n ∈ I, if m∣n then ∏ p ∈ P, (a p + if p∣n then b p else 0) else 0) -
       N/(m:ℝ) * ∏ p ∈ P,(a p+b p/p)| ≤ ∏ p ∈ P,(|a p|+|b p|) := by
  induction P using Finset.induction_on with
  | empty =>
    intro m pm cw _
    simpa using grid m pm cw
  | @insert p P h ih =>
    intro m pm cw data
    obtain ⟨pr,co,cp⟩ := data p (mem_insert_self _ _)
    have rest (q : ℕ) (hq : q ∈ P) := data q (mem_insert_of_mem hq)
    have u := ih m pm cw rest
    have v := ih (p*m) (Nat.mul_pos pr.pos pm) (cp.mul_left cw) (by
      intro q hq
      obtain ⟨prq,cm,cq⟩ := rest q hq
      have ne : q≠p := fun e => h (e ▸ hq)
      exact ⟨prq,((Nat.coprime_primes prq pr).mpr ne).mul_right cm,cq⟩)
    let F := fun n : ℕ => ∏ q ∈ P, (a q + if q∣n then b q else 0)
    let S := fun d : ℕ => ∑ n ∈ I, if d∣n then F n else 0
    let V := ∏ q ∈ P, (a q+b q/q)
    let E := ∏ q ∈ P, (|a q|+|b q|)
    have splitSum :
        (∑ n ∈ I, if m∣n then ∏ q ∈ insert p P, (a q + if q∣n then b q else 0) else 0) =
        a p*S m + b p*S (p*m) := by
      unfold S
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro n _
      rw [prod_insert h]
      have e : p*m∣n ↔ p∣n ∧ m∣n := ⟨fun d =>
        ⟨(dvd_mul_right p m).trans d,(dvd_mul_left m p).trans d⟩,
        fun z => co.mul_dvd_of_dvd_of_dvd z.1 z.2⟩
      unfold F
      by_cases mm : m ∣ n <;> by_cases pp : p ∣ n <;> simp [e,mm,pp,add_mul]
    rw [splitSum,prod_insert h,prod_insert h]
    have eq : a p*S m+b p*S (p*m) - N/(m:ℝ)*((a p+b p/p)*V) =
        a p*(S m-N/(m:ℝ)*V)+b p*(S (p*m)-N/((p*m:ℕ):ℝ)*V) := by
      rw [Nat.cast_mul]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left u (abs_nonneg _))
      (mul_le_mul_of_nonneg_left v (abs_nonneg _))

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma affine_inj (a W N : ℕ) (pw : 0<W) :
    Set.InjOn (fun i : ℕ => a+W*i) ↑(Ioc 0 N) := by
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left pw (Nat.add_left_cancel eq)

lemma grid_count (a W N : ℕ) (pw : 0<W) (d : ℕ) (pd : 0<d) (co : d.Coprime W) :
    let I := (Ioc 0 N).image (fun i => a+W*i)
    |(∑ n ∈ I, if d∣n then (1:ℝ) else 0)-N/(d:ℝ)| ≤ 1 := by
  intro I
  let f := fun i : ℕ => W*i%d
  have inj : Set.InjOn f ↑(range d) := by
    intro i hi j hj eq
    exact (Nat.ModEq.cancel_left_of_coprime co eq).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have full : (range d).image f=range d := by
    apply eq_of_subset_of_card_le _ (Finset.card_image_of_injOn inj).ge
    exact image_subset_iff.mpr (fun _ _ => mem_range.mpr (Nat.mod_lt _ pd))
  have mem : a%d ∈ (range d).image f := by rw [full]; exact mem_range.mpr (Nat.mod_lt _ pd)
  obtain ⟨r,_,e⟩ := mem_image.mp mem
  have same (i : ℕ) : d ∣ a+W*i ↔ d ∣ r+i := by
    have eq : W*(r+i) ≡ a+W*i [MOD d] := by
      rw [mul_add]
      exact (show W*r ≡ a [MOD d] from e).add_right _
    rw [← eq.dvd_iff dvd_rfl]
    exact ⟨co.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  have eq : (Ioc 0 N).image (fun i => r+i) = Ioc r (r+N) := by
    ext x
    rw [mem_image,mem_Ioc]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨u,v⟩ := mem_Ioc.mp hi
      omega
    · intro h
      exact ⟨x-r,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  have out := mult_interval r N d pd
  rw [← eq,sum_image (by intro i _ j _ h;exact Nat.add_left_cancel h)] at out
  unfold I
  rw [sum_image (affine_inj a W N pw)]
  simp_rw [same]
  exact out

lemma grid_subset (a W N : ℕ) (pw : 0<W) (co : a.Coprime W) :
    ∀ n ∈ (Ioc 0 N).image (fun i => a+W*i), 0<n ∧ n≤a+W*N ∧ n.Coprime W := by
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  obtain ⟨pi,cap⟩ := mem_Ioc.mp hi
  exact ⟨by positivity,Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _,
    (Nat.coprime_add_mul_left_left a W i).mpr co⟩

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma pair_constants {p : ℕ} (h : p.Prime) (b : Prop) [Decidable b] :
    let u := 1/((p:ℝ)-1)
    let x := if b then u^2 else u
    let y := if b then 1-u^2 else -1-u
    (x+y/p = if b then u else 0) ∧ |x|+|y| ≤ (1+u)^2 := by
  intro u x y
  have two : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have den : 0 < (p:ℝ)-1 := by linarith
  have pos : 0 < (p:ℝ) := by linarith
  have up : 0<u := div_pos zero_lt_one den
  have cap : u ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
  unfold x y
  split_ifs
  · constructor
    · unfold u
      field_simp
      ring
    · rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by nlinarith : 0 ≤ 1-u^2)]
      nlinarith
  · constructor
    · unfold u
      field_simp
      ring
    · rw [abs_of_pos up,abs_of_neg (by linarith : -1-u<0)]
      nlinarith

lemma extend_product (S U : Finset ℕ) (sub : S ⊆ U) (x : ℕ → ℝ) :
    (∏ p ∈ S,x p) = ∏ p ∈ U, if p ∈ S then x p else 1 := by
  rw [← prod_filter]
  congr 1
  ext p
  simp only [mem_filter]
  exact ⟨fun h => ⟨sub h,h⟩,fun h => h.2⟩

lemma pair_test (S T : Finset ℕ) (n : ℕ)
    (u : ℕ → ℝ) (x : ℕ → ℝ) (hx : ∀ p, x p = if p∣n then -1 else u p)
    (a b : ℕ → ℝ)
    (ha : ∀ p, a p = if p ∈ S ∩ T then (u p)^2 else u p)
    (hb : ∀ p, b p = if p ∈ S ∩ T then 1-(u p)^2 else -1-u p) :
    (∏ p ∈ S,x p)*(∏ p ∈ T,x p) =
      ∏ p ∈ S ∪ T,(a p + if p∣n then b p else 0) := by
  rw [extend_product S (S ∪ T) subset_union_left x,extend_product T (S ∪ T) subset_union_right x,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have or := mem_union.mp hp
  rw [ha,hb,hx]
  simp only [mem_inter]
  by_cases s : p ∈ S <;> by_cases t : p ∈ T <;> by_cases d : p ∣ n <;>
    first | tauto | (simp [s,t,d] <;> ring)

lemma orthogonal (S T : Finset ℕ) (u : ℕ → ℝ) :
    (∏ p ∈ S ∪ T, if p ∈ S ∩ T then u p else 0) =
      if S=T then ∏ p ∈ S,u p else 0 := by
  by_cases eq : S=T
  · subst T
    simp only [union_idempotent,inter_self,if_true]
    exact prod_congr rfl fun _ hp => if_pos hp
  rw [if_neg eq]
  have z : ¬S ∪ T ⊆ S ∩ T := by
    intro h
    exact eq (Subset.antisymm (fun p hp => (mem_inter.mp (h (mem_union_left _ hp))).2)
      (fun p hp => (mem_inter.mp (h (mem_union_right _ hp))).1))
  obtain ⟨p,hp,neg⟩ := Finset.not_subset.mp z
  exact prod_eq_zero hp (if_neg neg)

lemma paired (W N : ℕ) (I : Finset ℕ)
    (grid : ∀ d : ℕ, 0<d → d.Coprime W →
      |(∑ n ∈ I, if d∣n then (1:ℝ) else 0)-N/(d:ℝ)| ≤ 1)
    (D m : ℕ) (pm : 0 < m) (cw : m.Coprime W)
    (S T : Finset ℕ) (data : ∀ p ∈ S ∪ T, p ∈ D.primesLE ∧ p.Coprime m ∧ p.Coprime W)
    (w : Finset ℕ → ℝ) (hw : ∀ U, w U = ∏ p ∈ U,1/((p:ℝ)-1))
    (Z : Finset ℕ → ℕ → ℝ)
    (hz : ∀ U n, Z U n = ∏ p ∈ U, if p∣n then (-1:ℝ) else 1/((p:ℝ)-1)) :
    |(∑ n ∈ I, if m∣n then Z S n*Z T n else 0) -
      N/(m:ℝ) * (if S=T then w S else 0)| ≤
      (∏ p ∈ D.primesLE,(1+1/((p:ℝ)-1)))^2 := by
  let u := fun p : ℕ => 1/((p:ℝ)-1)
  let a := fun p => if p ∈ S ∩ T then (u p)^2 else u p
  let b := fun p => if p ∈ S ∩ T then 1-(u p)^2 else -1-u p
  have mem (p : ℕ) (hp : p ∈ S ∪ T) := (data p hp).1
  have pr (p : ℕ) (hp : p ∈ S ∪ T) := (Nat.mem_primesLE.mp (mem p hp)).2
  have prod (n : ℕ) : Z S n*Z T n =
      ∏ p ∈ S ∪ T,(a p+ if p∣n then b p else 0) := by
    rw [hz,hz]
    exact pair_test S T n u _ (fun _ => rfl) a b (fun _ => rfl) (fun _ => rfl)
  have main : (∏ p ∈ S ∪ T,(a p+b p/p)) = if S=T then w S else 0 := by
    rw [hw]
    apply Eq.trans _ (orthogonal S T u)
    exact prod_congr rfl (fun p hp => (pair_constants (pr p hp) (p ∈ S ∩ T)).1)
  simp_rw [prod,← main]
  apply (distribution W N I grid a b (S ∪ T) m pm cw
    (fun p hp => ⟨pr p hp,(data p hp).2⟩)).trans
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ S ∪ T, (1+u p)^2 :=
      prod_le_prod (fun _ _ => by positivity) (fun p hp => (pair_constants (pr p hp) (p ∈ S ∩ T)).2)
    _ ≤ _ := by
      refine prod_le_prod_of_subset_of_one_le (fun p hp => mem p hp) (fun _ _ => sq_nonneg _) ?_
      intro p hp _
      have h := euler_weight D p hp
      exact one_le_pow₀ (le_add_of_nonneg_right (by unfold u;positivity))

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma quadratic_est {α : Type*} [DecidableEq α] (A : Finset α) (I : Finset ℕ)
    (F : ℕ → ℝ) (Z : α → ℕ → ℝ) (w v : α → ℝ) (C E M : ℝ)
    (form : ∀ n ∈ I, F n = ∑ S ∈ A, v S*Z S n)
    (cap : ∀ S ∈ A, |v S| ≤ C) (_pe : 0 ≤ E)
    (entry : ∀ S ∈ A, ∀ T ∈ A,
      |(∑ n ∈ I,Z S n*Z T n) - M*(if S=T then w S else 0)| ≤ E) :
    |(∑ n ∈ I,(F n)^2) - M*(∑ S ∈ A,w S*(v S)^2)| ≤ (A.card:ℝ)^2*C^2*E := by
  let e := fun S T => (∑ n ∈ I,Z S n*Z T n)-M*(if S=T then w S else 0)
  have ex : (∑ n ∈ I,(F n)^2) =
      ∑ S ∈ A,∑ T ∈ A,v S*v T*(∑ n ∈ I,Z S n*Z T n) := by
    calc
      _ = ∑ n ∈ I,∑ S ∈ A,∑ T ∈ A,v S*v T*(Z S n*Z T n) := by
        apply sum_congr rfl
        intro n hn
        rw [form n hn,sq,sum_mul]
        apply sum_congr rfl
        intro S _
        rw [mul_sum]
        apply sum_congr rfl
        intro T _
        ring
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro S _
        rw [sum_comm]
        simp only [mul_sum]
  have diag : M*(∑ S ∈ A,w S*(v S)^2) =
      ∑ S ∈ A,∑ T ∈ A,v S*v T*(M*(if S=T then w S else 0)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro S hs
    rw [sum_eq_single_of_mem S hs (fun T _ ne => by simp [Ne.symm ne])]
    rw [if_pos rfl]
    ring
  have residual : (∑ n ∈ I,(F n)^2) - M*(∑ S ∈ A,w S*(v S)^2) =
      ∑ S ∈ A,∑ T ∈ A,v S*v T*e S T := by
    rw [ex,diag,← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun T _ => (mul_sub _ _ _).symm)
  rw [residual]
  calc
    _ ≤ ∑ S ∈ A,∑ T ∈ A,C^2*E := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro S hs
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro T ht
      rw [abs_mul,abs_mul,sq]
      have h := abs_nonneg (v S) |>.trans (cap S hs)
      exact mul_le_mul (mul_le_mul (cap S hs) (cap T ht) (abs_nonneg _) h)
        (entry S hs T ht) (abs_nonneg _) (mul_nonneg h h)
    _ = _ := by simp only [sum_const,nsmul_eq_mul];ring

lemma kernel_sum (W N : ℕ) (I : Finset ℕ)
    (grid : ∀ d : ℕ, 0<d → d.Coprime W →
      |(∑ n ∈ I, if d∣n then (1:ℝ) else 0)-N/(d:ℝ)| ≤ 1)
    (D m : ℕ) (pm : 0 < m) (cw : m.Coprime W)
    (A : Finset (Finset ℕ)) (ac : A.card ≤ D)
    (data : ∀ S ∈ A, ∀ p ∈ S, p ∈ D.primesLE ∧ p.Coprime m ∧ p.Coprime W)
    (w v : Finset ℕ → ℝ) (hw : ∀ U, w U = ∏ p ∈ U,1/((p:ℝ)-1))
    (Z : Finset ℕ → ℕ → ℝ)
    (hz : ∀ U n, Z U n = ∏ p ∈ U, if p∣n then (-1:ℝ) else 1/((p:ℝ)-1))
    (F : ℕ → ℝ) (form : ∀ n, m ∣ n → F n = ∑ S ∈ A,v S*Z S n)
    (cap : ∀ S ∈ A, |v S| ≤ Real.log D) :
    |(∑ n ∈ I, if m∣n then (F n)^2 else 0) -
      N/(m:ℝ)*(∑ S ∈ A,w S*(v S)^2)| ≤
      (D:ℝ)^2*(Real.log D)^2*(∏ p ∈ D.primesLE,(1+1/((p:ℝ)-1)))^2 := by
  rw [← sum_filter]
  refine le_trans (quadratic_est A _ F Z w v (Real.log D)
    ((∏ p ∈ D.primesLE,(1+1/((p:ℝ)-1)))^2) _ ?_ cap (sq_nonneg _) ?_) ?_
  · exact fun n hn => form n (mem_filter.mp hn).2
  · intro S hs T ht
    rw [sum_filter]
    refine paired W N I grid D m pm cw S T ?_ w hw Z hz
    intro p hp
    exact (mem_union.mp hp).elim (data S hs p) (data T ht p)
  · gcongr

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma power_cost (W N : ℕ) (I : Finset ℕ)
    (grid : ∀ d : ℕ, 0<d → d.Coprime W →
      |(∑ n ∈ I, if d∣n then (1:ℝ) else 0)-N/(d:ℝ)| ≤ 1)
    (D : ℕ) (A : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ D ∧ (∀ p ∈ S,p.Coprime W))
    (w v : Finset ℕ → ℝ) (hw : ∀ U, w U = ∏ p ∈ U,1/((p:ℝ)-1))
    (hv : ∀ S, v S = Real.log D - Real.log (∏ p ∈ S,p : ℕ))
    (Z : Finset ℕ → ℕ → ℝ)
    (hz : ∀ U n, Z U n = ∏ p ∈ U, if p∣n then (-1:ℝ) else 1/((p:ℝ)-1))
    (F : ℕ → ℝ) (hf : ∀ n, F n = ∑ S ∈ A,v S*Z S n)
    (all : ∀ n ∈ I,n.Coprime W)
    (q a : ℕ) (pr : q.Prime) (pa : 0<a) :
    (∑ n ∈ I, if q^a∣n then (F n)^2 else 0) ≤
      N/(q:ℝ)^a*min ((∑ S ∈ A,w S)*(Real.log q)^2) (∑ S ∈ A,w S*(v S)^2) +
      (D:ℝ)^2*(Real.log D)^2*(∏ p ∈ D.primesLE,(1+1/((p:ℝ)-1)))^2 := by
  by_cases coq : q.Coprime W
  swap
  · have dw : q ∣ W := Classical.byContradiction (fun z => coq (pr.coprime_iff_not_dvd.mpr z))
    have no (n : ℕ) (hn : n ∈ I) : ¬q^a ∣ n := by
      intro div
      have u := (dvd_pow_self _ pa.ne').trans div
      exact pr.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_gcd u dw).trans
        (dvd_of_eq (all n hn))))
    rw [sum_eq_zero (fun n hn => if_neg (no n hn))]
    have pos (U) (h : U ∈ A) : 0 ≤ w U := by
      rw [hw];exact weight_nonneg ((spec _).mp h).1
    have low := sum_nonneg pos
    have t : 0 ≤ ∑ S ∈ A,w S*(v S)^2 := sum_nonneg fun S h => mul_nonneg (pos S h) (sq_nonneg _)
    exact add_nonneg (mul_nonneg (by positivity) (le_min (by positivity) t)) (by positivity)
  let B := A.filter (fun S => q ∉ S)
  let u := fun S => min (Real.log q) (v S)
  have size : B.card ≤ D := (card_filter_le _ _).trans (domain_size W D A spec)
  have data (S : Finset ℕ) (hs : S ∈ B) (p : ℕ) (hp : p ∈ S) :
      p ∈ D.primesLE ∧ p.Coprime (q^a) ∧ p.Coprime W := by
    obtain ⟨m,ne⟩ := mem_filter.mp hs
    obtain ⟨h,le,coS⟩ := (spec _).mp m
    have pq : p≠q := fun e => ne (e ▸ hp)
    exact ⟨in_universe h le hp,((Nat.coprime_primes (h p hp) pr).mpr pq).pow_right a,coS p hp⟩
  have form (n : ℕ) (div : q^a ∣ n) : F n = ∑ S ∈ B,u S*Z S n := by
    rw [hf]
    exact clipped W D A spec v hv Z hz q n pr coq ((dvd_pow_self _ pa.ne').trans div)
  have cap (S : Finset ℕ) (hs : S ∈ B) : |u S| ≤ Real.log D := by
    obtain ⟨h,le,coS⟩ := (spec S).mp (mem_filter.mp hs).1
    have b := v_range D S h le
    unfold u
    rw [hv,abs_of_nonneg (le_min (Real.log_nonneg (prime_real pr).le) b.1)]
    exact (min_le_right _ _).trans b.2
  have h := (abs_le.mp (kernel_sum W N I grid D _ (pow_pos pr.pos a) (coq.pow_left a) B size data w u hw Z hz F form cap)).2
  rw [Nat.cast_pow] at h
  have g : (∑ S ∈ B,w S*(u S)^2) ≤
      min ((∑ S ∈ A,w S)*(Real.log q)^2) (∑ S ∈ A,w S*(v S)^2) :=
    clipped_norm W D A spec w v hw hv q pr
  linarith only [h,mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (N:ℝ)/(q:ℝ)^a)]

lemma total_lower (W N : ℕ) (I : Finset ℕ)
    (grid : ∀ d : ℕ, 0<d → d.Coprime W →
      |(∑ n ∈ I, if d∣n then (1:ℝ) else 0)-N/(d:ℝ)| ≤ 1)
    (D : ℕ) (A : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ A ↔ (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S,p) ≤ D ∧ (∀ p ∈ S,p.Coprime W))
    (w v : Finset ℕ → ℝ) (hw : ∀ U, w U = ∏ p ∈ U,1/((p:ℝ)-1))
    (hv : ∀ S, v S = Real.log D - Real.log (∏ p ∈ S,p : ℕ))
    (Z : Finset ℕ → ℕ → ℝ)
    (hz : ∀ U n, Z U n = ∏ p ∈ U, if p∣n then (-1:ℝ) else 1/((p:ℝ)-1))
    (F : ℕ → ℝ) (hf : ∀ n, F n = ∑ S ∈ A,v S*Z S n) :
    N*(∑ S ∈ A,w S*(v S)^2) -
      (D:ℝ)^2*(Real.log D)^2*(∏ p ∈ D.primesLE,(1+1/((p:ℝ)-1)))^2 ≤
        ∑ n ∈ I, (F n)^2 := by
  have data (S : Finset ℕ) (hs : S ∈ A) (p : ℕ) (hp : p ∈ S) :
      p ∈ D.primesLE ∧ p.Coprime 1 ∧ p.Coprime W := by
    obtain ⟨h,le,coS⟩ := (spec _).mp hs
    exact ⟨in_universe h le hp,Nat.coprime_one_right _,coS p hp⟩
  have cap (S : Finset ℕ) (hs : S ∈ A) : |v S| ≤ Real.log D := by
    obtain ⟨h,le,coS⟩ := (spec S).mp hs
    have b := v_range D S h le
    rw [hv,abs_of_nonneg b.1]
    exact b.2
  have h := (abs_le.mp (kernel_sum W N I grid D 1 (by decide) (Nat.coprime_one_left _)
    A (domain_size W D A spec) data w v hw Z hz F (fun n _ => hf n) cap)).1
  simp only [one_dvd,if_true,Nat.cast_one,div_one] at h
  linarith only [h]

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma logs (n : ℕ) (pn : 0<n) :
    (∑ p ∈ n.primeFactors,(n.factorization p:ℝ)*Real.log p) = Real.log n ∧
    (∑ p ∈ n.primeFactors,(n.factorization p:ℝ)) = n.primeFactorsList.length := by
  constructor
  · have eq := Nat.prod_factorization_pow_eq_self pn.ne'
    rw [Finsupp.prod,Nat.support_factorization] at eq
    have e := congrArg (fun x : ℕ => Real.log x) eq
    rw [Nat.cast_prod,Real.log_prod (by
      intro p hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero))] at e
    simpa only [Nat.cast_pow,Real.log_pow] using e
  · rw [← ArithmeticFunction.cardFactors_apply,ArithmeticFunction.cardFactors_eq_sum_factorization,
        Finsupp.sum,Nat.support_factorization,Nat.cast_sum]

lemma divisibility_count {n p H : ℕ} (pn : 0<n) (upper : n ≤ 2^H) (pr : p.Prime) :
    (n.factorization p:ℝ) ≤
      ∑ a ∈ Ioc 0 H, if p^a∣n then (1:ℝ) else 0 := by
  have dv : p^(n.factorization p) ∣ n := Nat.ordProj_dvd n p
  have le : n.factorization p ≤ H := by
    have u := (Nat.pow_le_pow_left pr.two_le (n.factorization p)).trans
      ((Nat.le_of_dvd pn dv).trans upper)
    exact le_of_not_gt fun h => (Nat.not_lt_of_ge u) (Nat.pow_lt_pow_of_lt (by decide) h)
  rw [← sum_filter]
  have sub : Ioc 0 (n.factorization p) ⊆ (Ioc 0 H).filter (fun a => p^a ∣ n) := by
    intro a ha
    obtain ⟨pa,l⟩ := mem_Ioc.mp ha
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pa,l.trans le⟩,(pow_dvd_pow p l).trans dv⟩
  simpa using sum_le_sum_of_subset_of_nonneg (f:=fun _ => (1:ℝ)) sub (fun _ _ _ => zero_le_one)

lemma penalty_ge (T H n : ℕ) (lo : 1<T) (pn : 0<n) (upper : n≤2^H) (high : n ≤ T^25)
    (many : 5 ≤ n.primeFactorsList.length) :
    15*Real.log T ≤ ∑ p ∈ (T^8).primesLE, (8*Real.log T-Real.log p)*
      (∑ a ∈ Ioc 0 H, if p^a∣n then (1:ℝ) else 0) := by
  let c := fun p : ℕ => 8*Real.log T-Real.log p
  let u := fun p : ℕ => (n.factorization p:ℝ)
  let A := n.primeFactors
  let P := (T^8).primesLE
  have pl : 0 < Real.log T := Real.log_pos (by exact_mod_cast lo)
  have e : Real.log (T^8:ℕ)=8*Real.log T := by
    rw [Nat.cast_pow,Real.log_pow];norm_num
  have pos (p : ℕ) (h : p ∈ P) : 0 ≤ c p := by
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp h
    exact sub_nonneg.mpr ((Real.log_le_log (by exact_mod_cast pr.pos)
      (by exact_mod_cast le : (p:ℝ) ≤ (T^8:ℕ))).trans_eq e)
  have X : Real.log n ≤ 25*Real.log T := by
    have h := Real.log_le_log (by exact_mod_cast pn : 0<(n:ℝ))
      (show (n:ℝ) ≤ ((T^25:ℕ):ℝ) by exact_mod_cast high)
    rw [Nat.cast_pow,Real.log_pow] at h
    norm_num at h
    exact h
  have a : 15*Real.log T ≤ ∑ p ∈ A, u p*c p := by
    obtain ⟨h,g⟩ := logs n pn
    have ml : (5:ℝ) ≤ n.primeFactorsList.length := by exact_mod_cast many
    unfold A u c
    simp_rw [mul_sub]
    rw [sum_sub_distrib,h,← sum_mul,g]
    linarith only [X,mul_le_mul_of_nonneg_right ml pl.le]
  have restrict : ∑ p ∈ A,u p*c p ≤ ∑ p ∈ A.filter (fun p => p ∈ P), u p*c p := by
    rw [sum_filter]
    apply sum_le_sum
    intro p hp
    split_ifs with mem
    · exact le_rfl
    have gt : T^8<p := lt_of_not_ge (fun le =>
      mem (Nat.mem_primesLE.mpr ⟨le,Nat.prime_of_mem_primeFactors hp⟩))
    apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    exact sub_nonpos.mpr (e.ge.trans (Real.log_le_log (by positivity) (by exact_mod_cast gt.le)))
  have sub : A.filter (fun p => p ∈ P) ⊆ P := fun _ h => (mem_filter.mp h).2
  refine a.trans (restrict.trans ((sum_le_sum_of_subset_of_nonneg sub ?_).trans ?_))
  · exact fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (pos p hp)
  · apply sum_le_sum
    intro p hp
    rw [mul_comm (u p)]
    exact mul_le_mul_of_nonneg_left (divisibility_count pn upper (Nat.mem_primesLE.mp hp).2)
      (pos p hp)

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma paid (T H n : ℕ) (lo : 1<T) (pn : 0<n) (upper : n≤2^H) (high : n ≤ T^25)
    (F : ℕ → ℝ) :
    (if 4<n.primeFactorsList.length then 15*Real.log T*(F n)^2 else 0) ≤
    ∑ p ∈ (T^8).primesLE, (8*Real.log T-Real.log p)*
      (∑ a ∈ Ioc 0 H, if p^a∣n then (F n)^2 else 0) := by
  split_ifs with h
  · have u := mul_le_mul_of_nonneg_right (penalty_ge T H n lo pn upper high h)
      (sq_nonneg (F n))
    apply u.trans
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    rw [mul_assoc,sum_mul]
    apply mul_le_mul_of_nonneg_left _ (cost_pos hp)
    apply sum_le_sum
    intro a _
    split <;> simp
  · apply sum_nonneg
    intro p hp
    refine mul_nonneg (cost_pos hp) (sum_nonneg fun a _ => ?_)
    split <;> positivity

lemma by_prime (H N : ℕ) (I : Finset ℕ) (F : ℕ → ℝ) (E G B : ℝ)
    (pg : 0≤G) (pb : 0≤B)
    (cost : ∀ q a : ℕ, q.Prime → 0<a →
      (∑ n ∈ I, if q^a∣n then (F n)^2 else 0) ≤
        N/(q:ℝ)^a*min (G*(Real.log q)^2) B + E)
    (p : ℕ) (pr : p.Prime) :
    (∑ a ∈ Ioc 0 H, ∑ n ∈ I, if p^a∣n then (F n)^2 else 0) ≤
      N/((p:ℝ)-1)*min (G*(Real.log p)^2) B + H*E := by
  let U := min (G*(Real.log p)^2) B
  have pos : 0 ≤ U := le_min (by positivity) pb
  apply (sum_le_sum (s:=Ioc 0 H) (fun a ha => cost p a pr (mem_Ioc.mp ha).1)).trans
  rw [sum_add_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,← sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ pos) le_rfl
  calc
    _ = (N:ℝ)*∑ a ∈ Ioc 0 H, 1/(p:ℝ)^a := by simp only [mul_sum,mul_one_div]
    _ ≤ _ := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
        (geometric p pr H) (Nat.cast_nonneg (α:=ℝ) N)

lemma combined (T H N : ℕ) (I : Finset ℕ) (F : ℕ → ℝ) (E G B : ℝ)
    (lo : 1<T) (pg : 0≤G) (pb : 0≤B) (pe : 0≤E)
    (size : ∀ n ∈ I, 0<n ∧ n≤2^H ∧ n≤T^25)
    (avg : (∑ p ∈ (T^8).primesLE, (8*Real.log T-Real.log p)/((p:ℝ)-1)*
      min (G*(Real.log p)^2) B) ≤ 29/2*Real.log T*B)
    (cost : ∀ q a : ℕ, q.Prime → 0<a →
      (∑ n ∈ I, if q^a∣n then (F n)^2 else 0) ≤
        N/(q:ℝ)^a*min (G*(Real.log q)^2) B + E) :
    15*Real.log T*(∑ n ∈ I.filter (fun n => 4<n.primeFactorsList.length),(F n)^2) ≤
      N*(29/2*Real.log T*B)+(T:ℝ)^8*(8*Real.log T*(H*E)) := by
  let c := fun p : ℕ => 8*Real.log T-Real.log p
  let U := fun p : ℕ => min (G*(Real.log p)^2) B
  let P := (T^8).primesLE
  have pl : 0<Real.log T := Real.log_pos (by exact_mod_cast lo)
  have short : P.card ≤ T^8 := by
    have sub : P ⊆ Ioc 0 (T^8) := by
      intro p hp
      obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
      exact mem_Ioc.mpr ⟨pr.pos,le⟩
    simpa using card_le_card sub
  rw [mul_sum,sum_filter]
  apply (sum_le_sum (s:=I) (fun n hn => paid T H n lo (size n hn).1 (size n hn).2.1
    (size n hn).2.2 F)).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ P, ((N:ℝ)*(c p/((p:ℝ)-1)*U p)+8*Real.log T*(H*E)) := by
      apply sum_le_sum
      intro p hp
      have pr := (Nat.mem_primesLE.mp hp).2
      rw [← mul_sum,sum_comm]
      apply (mul_le_mul_of_nonneg_left (by_prime H N I F E G B pg pb cost p pr)
        (cost_pos hp)).trans
      rw [mul_add]
      apply _root_.add_le_add
      · unfold c U
        exact le_of_eq (by ring)
      · exact mul_le_mul_of_nonneg_right (sub_le_self _ (Real.log_nonneg (prime_real pr).le))
          (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left avg (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast short) (by positivity))

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

/-- A finite estimate, with an explicit condition on the sieve remainder. -/
theorem four_estimate (W N : ℕ) (I : Finset ℕ)
    (grid : ∀ d : ℕ, 0<d → d.Coprime W →
      |(∑ n ∈ I, if d∣n then (1:ℝ) else 0)-N/(d:ℝ)| ≤ 1)
    (T H : ℕ) (lo : 1<T) (C : ℝ) (base : 1 ≤ C)
    (bound : ∀ n : ℕ, 0<n →
      |(∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)) - Real.log n| ≤ C)
    (big : 1000*C ≤ Real.log T)
    (size : ∀ n ∈ I, 0<n ∧ n≤2^H ∧ n≤T^25) (all : ∀ n ∈ I,n.Coprime W)
    (small : 4*((T:ℝ)^8*8*H+15)*
      (((T^2:ℕ):ℝ)^2*(Real.log (T^2:ℕ))^2*
      (∏ p ∈ (T^2).primesLE,(1+1/((p:ℝ)-1)))^2) ≤ N) :
    (N:ℝ) ≤ 64000*(∏ p ∈ (T^2).primesLE.filter (fun p => p.Coprime W),(1+1/((p:ℝ)-1)))*
      (I.filter (fun n => n.primeFactorsList.length ≤ 4)).card := by
  let D := T^2
  obtain ⟨A,spec⟩ := family W D
  let w := fun S : Finset ℕ => ∏ p ∈ S,1/((p:ℝ)-1)
  let v := fun S : Finset ℕ => Real.log D - Real.log (∏ p ∈ S,p : ℕ)
  let Z := fun (S : Finset ℕ) (n : ℕ) => ∏ p ∈ S, if p∣n then (-1:ℝ) else 1/((p:ℝ)-1)
  let F := fun n => ∑ S ∈ A,v S*Z S n
  let G := ∑ S ∈ A,w S
  let B := ∑ S ∈ A,w S*(v S)^2
  let V := ∏ p ∈ D.primesLE,(1+1/((p:ℝ)-1))
  let E := (D:ℝ)^2*(Real.log D)^2*V^2
  obtain ⟨pg,norm⟩ := norm_est W T lo A spec w v (fun _ => rfl) (fun _ => rfl)
    C base bound big
  have lg : 1000≤Real.log T := by linarith
  have pb : 1 ≤ B := le_trans (by
    refine one_le_mul_of_one_le_of_one_le ?_ pg
    nlinarith only [lg]) norm
  have pg0 : 0 ≤ G := zero_le_one.trans pg
  have pb0 : 0 ≤ B := zero_le_one.trans pb
  have pe : 0 ≤ E := by unfold E; positivity
  have avg := expected T lo C base bound big G B pg0 pb0 norm
  have paid := combined T H N I F E G B lo pg0 pb0 pe size avg
    (power_cost W N I grid D A spec w v (fun _ => rfl) (fun _ => rfl) Z
      (fun _ _ => rfl) F (fun _ => rfl) all)
  have total := total_lower W N I grid D A spec w v (fun _ => rfl) (fun _ => rfl)
    Z (fun _ _ => rfl) F (fun _ => rfl)
  have sup (n : ℕ) (hn : n ∈ I) (few : n.primeFactorsList.length ≤ 4) :
      |F n| ≤ 32*Real.log T*G := by
    have pos := (size n hn).1
    have h := value W D n pos few A spec w v (fun _ => rfl) (fun _ => rfl) Z (fun _ _ => rfl)
    have ld : Real.log D = 2*Real.log T := by
      unfold D
      rw [Nat.cast_pow,Real.log_pow]
      norm_num
    rw [ld] at h
    exact h.trans_eq (by unfold G;ring)
  apply (harvest I F N H T G B E lo pg pb norm small total paid sup).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cap_norm W D A spec w (fun _ => rfl)) (by norm_num)) (by positivity)

end Progressions

namespace Progressions
open Finset Nat Filter
open scoped Classical

lemma large_enough (K C : ℝ) (kp : 0<K) :
    ∃ h₀ : ℕ, 49 ≤ h₀ ∧ ∀ h ≥ h₀, 1000*C ≤ 2*(h:ℝ) ∧
        4096000*K^2*(h:ℝ)^5 ≤ (2:ℝ)^h := by
  let c := 4096000*K^2
  have cp : 0<c := by unfold c;positivity
  have t := tendsto_pow_const_div_const_pow_of_one_lt 5 (show (1:ℝ)<2 by norm_num)
  have e := t.eventually (gt_mem_nhds (show (0:ℝ)<1/c by positivity))
  obtain ⟨a,ha⟩ := eventually_atTop.1 e
  obtain ⟨b,hb⟩ := exists_nat_ge (1000*C)
  refine ⟨max 49 (max a b),by omega,?_⟩
  intro h hh
  have hi : (b:ℝ) ≤ h := by exact_mod_cast (show b ≤ h by omega)
  refine ⟨by linarith,?_⟩
  have m : (h:ℝ)^5/2^h < 1/c := ha h (by omega)
  rw [div_lt_div_iff₀ (by positivity) cp,mul_comm,one_mul] at m
  exact m.le

lemma scale_logs (h T : ℕ) (eq : T=2^(4*h)) :
    2*(h:ℝ) ≤ Real.log T ∧ Real.log T ≤ 4*(h:ℝ) := by
  rw [eq,Nat.cast_pow,Real.log_pow]
  push_cast
  constructor
  · have l : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) h)]
  · exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

lemma error_bound (h N T : ℕ) (hp : 1 ≤ h) (eq : T=2^(4*h)) (size : 2^(49*h) ≤ N)
    (K V : ℝ) (vp : 0 ≤ V) (kp : 0<K)
    (small : 4096000*K^2*(h:ℝ)^5 ≤ (2:ℝ)^h) (cap : V ≤ K*Real.log T) :
    4*((T:ℝ)^8*8*((100*h:ℕ):ℝ)+15)*
      (((T^2:ℕ):ℝ)^2*(Real.log (T^2:ℕ))^2*V^2) ≤ N := by
  have one : (1:ℝ) ≤ h := by exact_mod_cast hp
  have pos : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by rw [eq];exact Nat.one_le_pow _ _ (by decide))
  have log := (scale_logs h T eq).2
  have lt : 0 ≤ Real.log T := Real.log_nonneg pos
  have a : (T:ℝ)^8*8*(100*h)+15 ≤ 1000*(T:ℝ)^8*h := by
    have low := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=8) pos) one
    linarith only [low]
  have g : V ≤ K*(4*h) := cap.trans (mul_le_mul_of_nonneg_left log kp.le)
  push_cast
  rw [Real.log_pow]
  push_cast
  calc
    _ ≤ 4*(1000*(T:ℝ)^8*h)*(((T:ℝ)^2)^2*(2*(4*(h:ℝ)))^2*(K*(4*h))^2) := by gcongr
    _ = (4096000*K^2*(h:ℝ)^5)*(T:ℝ)^12 := by ring
    _ ≤ (2:ℝ)^h*(T:ℝ)^12 := by gcongr
    _ = (2:ℝ)^(49*h) := by
      rw [eq,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add]
      congr 1
      ring
    _ ≤ _ := by exact_mod_cast size

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma correction_exact (W : ℕ) :
    (W.totient:ℝ)*(∏ p ∈ W.primeFactors,(1+1/((p:ℝ)-1)))=W := by
  have pos (p : ℕ) (h : p ∈ W.primeFactors) : 0<((p-1:ℕ):ℝ) :=
    by exact_mod_cast Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  have pe : 0 < ∏ p ∈ W.primeFactors, ((p-1:ℕ):ℝ) := prod_pos pos
  have e : (∏ p ∈ W.primeFactors,(1+1/((p:ℝ)-1))) =
      (∏ p ∈ W.primeFactors,(p:ℝ))/(∏ p ∈ W.primeFactors,((p-1:ℕ):ℝ)) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have den : 0 < (p:ℝ)-1 := sub_pos.mpr (prime_real pr)
    rw [Nat.cast_sub pr.pos,Nat.cast_one]
    field_simp
    ring
  rw [e,← mul_div_assoc,div_eq_iff pe.ne',← Nat.cast_prod,← Nat.cast_prod]
  exact_mod_cast Nat.totient_mul_prod_primeFactors W

lemma correction (T W : ℕ) (lo : 5≤T) (pw : 0<W) (size : W ≤ T^25) :
    (W:ℝ)*(∏ p ∈ (T^2).primesLE.filter (fun p => p.Coprime W), (1+1/((p:ℝ)-1))) ≤
      2*W.totient*(∏ p ∈ (T^2).primesLE, (1+1/((p:ℝ)-1))) := by
  let D := T^2
  let f := fun p : ℕ => 1+1/((p:ℝ)-1)
  let A := W.primeFactors.filter (fun p => p≤D)
  let B := W.primeFactors.filter (fun p => ¬p≤D)
  let P := D.primesLE.filter (fun p => p.Coprime W)
  have pd : 25 ≤ D := Nat.pow_le_pow_left lo 2
  have b : B.card ≤ 12 := by
    have sub : B ⊆ W.primeFactors := filter_subset _ _
    have div : (∏ p ∈ B,p)∣W :=
      (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd _)
    have h : D^B.card ≤ T^25 := calc
      _ = ∏ _p ∈ B,D := by rw [prod_const]
      _ ≤ ∏ p ∈ B,p := prod_le_prod' (fun p h => (not_le.mp (mem_filter.mp h).2).le)
      _ ≤ _ := (Nat.le_of_dvd pw div).trans size
    unfold D at h
    rw [← pow_mul] at h
    by_contra! big
    exact (Nat.not_lt_of_ge h) (Nat.pow_lt_pow_of_lt (by omega) (by omega))
  have cap : ∏ p ∈ B,f p ≤ 2 := by
    calc
      _ ≤ ∏ _p ∈ B,(26:ℝ)/25 := by
        refine prod_le_prod ?_ ?_
        · intro p hp
          have u : (0:ℝ)<(p:ℝ)-1 :=
            sub_pos.mpr (prime_real (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
          unfold f
          positivity
        · intro p hp
          have h := not_le.mp (mem_filter.mp hp).2
          have p26 : (26:ℝ) ≤ p := by exact_mod_cast (show 26≤p by omega)
          have v := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<25)
            (show (25:ℝ) ≤ p-1 by linarith)
          unfold f
          linarith
      _ = ((26:ℝ)/25)^B.card := by rw [prod_const]
      _ ≤ ((26:ℝ)/25)^12 := pow_le_pow_right₀ (by norm_num) b
      _ ≤ _ := by norm_num
  have a : (∏ p ∈ A,f p)*(∏ p ∈ B,f p) = ∏ p ∈ W.primeFactors,f p :=
    prod_filter_mul_prod_filter_not W.primeFactors _ f
  have e : D.primesLE.filter (fun p => ¬p.Coprime W) = A := by
    ext p
    simp only [A,mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    by_cases h : p.Prime
    · simp [h,h.coprime_iff_not_dvd,and_comm,pw.ne']
    · simp [h]
  have c : (∏ p ∈ P,f p)*(∏ p ∈ A,f p) = ∏ p ∈ D.primesLE,f p := by
    rw [← e]
    exact prod_filter_mul_prod_filter_not _ _ _
  have full : 0 ≤ ∏ p ∈ D.primesLE,f p := by
    apply prod_nonneg
    intro p hp
    have := euler_weight _ _ hp
    unfold f
    positivity
  have w : (W:ℝ) = W.totient*((∏ p ∈ A,f p)*(∏ p ∈ B,f p)) := by
    rw [a]
    exact (correction_exact W).symm
  change (W:ℝ)*(∏ p ∈ P,f p) ≤ 2*W.totient*(∏ p ∈ D.primesLE,f p)
  calc
    _ = (∏ p ∈ B,f p)*(W.totient*(∏ p ∈ D.primesLE,f p)) := by
      conv => lhs;rw [w]
      rw [← c]
      ring
    _ ≤ _ := by
      rw [mul_assoc (2:ℝ)]
      exact mul_le_mul_of_nonneg_right cap (mul_nonneg (by positivity) full)

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma index_count (a W N : ℕ) (pw : 0<W) :
    let I := (Ioc 0 N).image (fun i => a+W*i)
    (I.filter (fun n => n.primeFactorsList.length ≤ 4)).card =
      ((Ioc 0 N).filter (fun k => (a+W*k).primeFactorsList.length ≤ 4)).card := by
  intro I
  let f := fun i : ℕ => a+W*i
  let S := (Ioc 0 N).filter (fun k => (a+W*k).primeFactorsList.length ≤ 4)
  have e : I.filter (fun n => n.primeFactorsList.length ≤ 4) = S.image f := by
    ext x
    constructor
    · intro h
      obtain ⟨mem,ok⟩ := mem_filter.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ok⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨m,le⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i,m,rfl⟩,le⟩
  rw [e]
  exact Finset.card_image_of_injOn ((affine_inj a W N pw).mono
    (Finset.coe_subset.mpr (filter_subset _ _)))

lemma scaled :
    ∃ C h₀ : ℕ, 0<C ∧ 49≤h₀ ∧ ∀ h ≥ h₀, ∀ a W N : ℕ, 0<W → a.Coprime W →
      2^(49*h) ≤ N → a+W*N ≤ 2^(100*h) →
      W*N ≤ C*h*W.totient*((Ioc 0 N).filter
        (fun k => (a+W*k).primeFactorsList.length ≤ 4)).card := by
  obtain ⟨C,c0,b⟩ := mertens
  obtain ⟨K,kp,v⟩ := euler_upper C b
  obtain ⟨h₀,h49,hh⟩ := large_enough K C kp
  obtain ⟨B,hB⟩ := exists_nat_ge (512000*K)
  have pb : 0<B := by exact_mod_cast (show (0:ℝ)<B by linarith)
  refine ⟨B,h₀,pb,h49,?_⟩
  intro h high a W N pw co lo hi
  let T := 2^(4*h)
  have gt : 5 ≤ T := by
    have := Nat.lt_two_pow_self (n:=4*h)
    unfold T
    omega
  have cap := v T (by omega)
  have vn : 0 ≤ ∏ p ∈ (T^2).primesLE, (1+1/((p:ℝ)-1)) :=
    prod_nonneg (fun p hp => add_nonneg zero_le_one
      (div_nonneg zero_le_one (euler_weight _ _ hp).le))
  have g : a+W*N ≤ T^25 := by
    unfold T
    rw [← pow_mul,show 4*h*25=100*h by ring]
    exact hi
  have pn : 0<N := lt_of_lt_of_le (by positivity) lo
  have ew : W ≤ T^25 := (Nat.le_mul_of_pos_right W pn).trans (by omega)
  have u := (hh h high).1.trans (scale_logs h T rfl).1
  have e := error_bound h N T (by omega) rfl lo K _ vn kp (hh h high).2 cap
  let I := (Ioc 0 N).image (fun i => a+W*i)
  have sub := grid_subset a W N pw co
  have raw := four_estimate W N I (grid_count a W N pw) T (100*h) (by omega) C c0 b u
    (fun n hn => ⟨(sub n hn).1,(sub n hn).2.1.trans hi,(sub n hn).2.1.trans g⟩)
    (fun n hn => (sub n hn).2.2) e
  have ix : (I.filter (fun n => n.primeFactorsList.length ≤ 4)).card =
      ((Ioc 0 N).filter (fun k => (a+W*k).primeFactorsList.length ≤ 4)).card :=
    index_count a W N pw
  rw [ix] at raw
  let R := ((Ioc 0 N).filter (fun k => (a+W*k).primeFactorsList.length ≤ 4)).card
  let V := ∏ p ∈ (T^2).primesLE,(1+1/((p:ℝ)-1))
  let Z := ∏ p ∈ (T^2).primesLE.filter (fun p => p.Coprime W),(1+1/((p:ℝ)-1))
  have adj : (W:ℝ)*Z ≤ 2*W.totient*V := correction T W gt pw ew
  have cv : V ≤ K*(4*h) := cap.trans (mul_le_mul_of_nonneg_left (scale_logs h T rfl).2 kp.le)
  have le : (W:ℝ)*N ≤ (B:ℝ)*h*W.totient*R := calc
    _ ≤ (W:ℝ)*(64000*Z*R) := mul_le_mul_of_nonneg_left raw (by positivity)
    _ = 64000*((W:ℝ)*Z)*R := by ring
    _ ≤ 64000*(2*W.totient*V)*R := by gcongr
    _ ≤ 64000*(2*W.totient*(K*(4*h)))*R := by gcongr
    _ = 512000*K*h*W.totient*R := by ring
    _ ≤ _ := by gcongr
  exact_mod_cast le
lemma parameters (h₀ k : ℕ) (hk : 2^(49*h₀) ≤ k) :
    ∃ h ≥ h₀, h ≤ Nat.log 2 k ∧ 2^(49*h) ≤ k ∧ k+1 ≤ 2^(49*(h+1)) := by
  let h := Nat.log 2 k / 49
  have lg := Nat.le_log_of_pow_le (by decide : 1<2) hk
  have p : 0<k := lt_of_lt_of_le (by positivity) hk
  have a : 49*h ≤ Nat.log 2 k := by unfold h;omega
  have b : Nat.log 2 k+1 ≤ 49*(h+1) := by unfold h;omega
  refine ⟨h,by unfold h;omega,by omega,?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide) a).trans (Nat.pow_log_le_self _ p.ne')
  · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) k).trans_le
      (Nat.pow_le_pow_right (by decide) b)

/-- The factor W/phi(W) is uniform in the step, which can grow with N. -/
theorem four_ap :
    ∃ C N₀ : ℕ, 0<C ∧ ∀ N ≥ N₀, ∀ W a : ℕ, 0<W → a.Coprime W →
      (a+W*N)^49 ≤ N^99 →
      W*N ≤ C*Nat.log 2 N*W.totient*((Ioc 0 N).filter
        (fun k => (a+W*k).primeFactorsList.length ≤ 4)).card := by
  obtain ⟨C,h₀,pc,_,est⟩ := scaled
  refine ⟨C,2^(49*(max h₀ 99)),pc,?_⟩
  intro N hn W a pw co size
  obtain ⟨h,hbig,le,l,b⟩ := parameters _ _ hn
  have high : a+W*N ≤ 2^(100*h) := by
    have top : (a+W*N)^49 ≤ (2^(100*h))^49 := by
      calc
        _ ≤ N^99 := size
        _ ≤ (2^(49*(h+1)))^99 := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := by
          rw [← pow_mul,← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
    exact le_of_not_gt (fun u => (Nat.not_lt_of_ge top) (Nat.pow_lt_pow_left u (by decide)))
  exact (est h (by omega) _ _ _ pw co l high).trans (by gcongr)

end Progressions

namespace Progressions
open Finset Nat Filter
open scoped Classical

lemma sigma_estimate (n : ℕ) (pn : 0<n) :
    n ≤ (∑ d ∈ n.divisors,d) ∧
    (∑ d ∈ n.divisors,d) ≤ n*(Nat.log 2 n+2) := by
  constructor
  · have h : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,pn.ne'⟩
    exact single_le_sum (f:=fun i => i) (fun i _ => Nat.zero_le _) h
  have sub : n.divisors ⊆ Icc 1 n := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd pn (Nat.mem_divisors.mp hd).1⟩
  have b : ((∑ d ∈ n.divisors,d):ℕ) = ∑ d ∈ n.divisors,n/d :=
    (Nat.sum_div_divisors n id).symm
  have h : (∑ d ∈ n.divisors, (d:ℝ)) ≤ n*(1+Real.log n) := by
    calc
      _ = ∑ d ∈ n.divisors, ((n/d:ℕ):ℝ) := by rw [← Nat.cast_sum,b,Nat.cast_sum]
      _ ≤ ∑ d ∈ n.divisors,(n:ℝ)/d := by
        apply sum_le_sum
        intro d hd
        have pos : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
        exact (le_div_iff₀ pos).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
      _ ≤ ∑ d ∈ Icc 1 n,(n:ℝ)/d := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ = n*(harmonic n:ℝ) := by
        simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,mul_sum,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity)
  have l : Real.log n ≤ (Nat.log 2 n:ℝ)+1 := by
    have le : (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n+1) :=
      by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
    apply (Real.log_le_log (by positivity) le).trans
    rw [Real.log_pow]
    push_cast
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  rw [← Nat.cast_sum] at h
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_left
    (by linarith only [l] : 1+Real.log n ≤ (Nat.log 2 n:ℝ)+2) (by positivity : 0 ≤ (n:ℝ)))

lemma choose (N₀ : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ Y : ℕ, 1 ≤ Y ∧ N₀ ≤ Y ∧ Y ≤ n ∧
      Y^100 ≤ n^99 ∧ n^99 ≤ (2^99 * Y)^100 ∧
      ∀ N ≥ Y, (1+(∑ d ∈ n.divisors,d)*N)^49 ≤ N^99 := by
  let c : ℕ := 404*2^100
  have pc : (0:ℝ)<c := by unfold c;positivity
  have t := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ)<2 by norm_num)
  obtain ⟨a,ha⟩ := eventually_atTop.1 (t.eventually
    (gt_mem_nhds (show (0:ℝ)<1/c by positivity)))
  let b := max 1 (max a N₀)
  refine ⟨2^(100*b),?_⟩
  intro n hn
  let j := Nat.log 2 n / 100
  have lg := Nat.le_log_of_pow_le (by decide : 1<2) hn
  have np : 0<n := lt_of_lt_of_le (by positivity) hn
  have low : 2^(100*j) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (by unfold j;omega : 100*j ≤ Nat.log 2 n)).trans
      (Nat.pow_log_le_self _ np.ne')
  have up : n ≤ 2^(100*(j+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold j;omega))
  have large : max 1 (max a N₀) ≤ j := by unfold j;unfold b at lg;omega
  have small : c*j ≤ 2^j := by
    have e : (j:ℝ)^1 /2^j < 1/(c:ℝ) := ha j (by omega)
    rw [pow_one,div_lt_div_iff₀ (by positivity) pc,mul_comm,one_mul] at e
    exact_mod_cast e.le
  let Y := 2^(99*j)
  have yp : 1≤Y := Nat.one_le_pow _ _ (by decide)
  have yb : N₀ ≤ Y := by
    have := Nat.lt_two_pow_self (n:=99*j)
    unfold Y
    omega
  refine ⟨Y,yp,yb,(Nat.pow_le_pow_right (by decide) (by omega : 99*j≤100*j)).trans low,?_,?_,?_⟩
  · apply le_trans _ (Nat.pow_le_pow_left low 99)
    unfold Y
    rw [← pow_mul,← pow_mul]
    exact le_of_eq (by ring)
  · apply (Nat.pow_le_pow_left up 99).trans
    unfold Y
    rw [← pow_add,← pow_mul,← pow_mul]
    exact le_of_eq (by ring)
  intro N hN
  let W := ∑ d ∈ n.divisors,d
  obtain ⟨ws,wh⟩ := sigma_estimate n np
  have l : Nat.log 2 n+2 ≤ 202*j := by unfold j at *;omega
  have w : 2*W ≤ 2^(101*j) := by
    calc
      _ ≤ 2*(2^(100*(j+1))*(202*j)) := Nat.mul_le_mul_left _ (wh.trans (Nat.mul_le_mul up l))
      _ = 2^(100*j)*(c*j) := by
        rw [show 100*(j+1)=100*j+100 by ring,pow_add]
        unfold c
        ring
      _ ≤ 2^(100*j)*2^j := Nat.mul_le_mul_left _ small
      _ = _ := by rw [← pow_add]; ring
  have cover : (2*W)^49 ≤ N^50 := by
    apply (Nat.pow_le_pow_left w 49).trans
    apply le_trans _ (Nat.pow_le_pow_left hN 50)
    unfold Y
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have one : 1 ≤ W*N := Nat.mul_pos (np.trans_le ws) (yp.trans hN)
  change (1+W*N)^49 ≤ _
  calc
    _ ≤ (2*W*N)^49 := Nat.pow_le_pow_left (by rw [mul_assoc];omega) _
    _ = (2*W)^49*N^49 := mul_pow _ _ _
    _ ≤ N^50*N^49 := Nat.mul_le_mul_right _ cover
    _ = N^99 := (pow_add N 50 49).symm

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

/-- Almost-prime substitutes for the A072341 witnesses, with both a full
and a power-saving bound on the multiplier. -/
theorem sigma_many :
    ∃ C n₀ : ℕ, 0<C ∧ ∀ n ≥ n₀,
      let W := ∑ d ∈ n.divisors,d
      W*n ≤ C*Nat.log 2 n*W.totient*((Ioc 0 n).filter
        (fun k => (k*W+1).primeFactorsList.length ≤ 4)).card ∧
      W^100*n^99 ≤ (C*Nat.log 2 n*W.totient*((Ioc 0 n).filter
        (fun k => k^100 ≤ n^99 ∧ (k*W+1).primeFactorsList.length ≤ 4)).card)^100 := by
  obtain ⟨C,N₀,pc,b⟩ := four_ap
  obtain ⟨n₀,h⟩ := choose N₀
  refine ⟨2^99*C,n₀,by positivity,?_⟩
  intro n hn W
  obtain ⟨Y,yp,yn,le,cut,rev,size⟩ := h n hn
  have pn : 0<n := yp.trans le
  have pw : 0<W := pn.trans_le (sigma_estimate n pn).1
  have co : Nat.Coprime 1 W := Nat.coprime_one_left _
  constructor
  · have main := b n (yn.trans le) W 1 pw co (size n le)
    have small : C ≤ 2^99*C := Nat.le_mul_of_pos_left _ (by positivity)
    apply main.trans
    have cap : ((Ioc 0 n).filter (fun k => (1+W*k).primeFactorsList.length ≤ 4)).card ≤
        ((Ioc 0 n).filter (fun k => (k*W+1).primeFactorsList.length ≤ 4)).card := by
      exact card_le_card (fun k hk =>
        mem_filter.mpr ⟨(mem_filter.mp hk).1,by
          rw [mul_comm k,add_comm]
          exact (mem_filter.mp hk).2⟩)
    gcongr
  · let Q := (Ioc 0 n).filter (fun k => k^100 ≤ n^99 ∧ (k*W+1).primeFactorsList.length ≤ 4)
    have main : W*Y ≤ C*Nat.log 2 n*W.totient*Q.card := by
      apply (b Y yn W 1 pw co (size Y le_rfl)).trans
      refine Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.log_mono_right le)))
        (card_le_card ?_)
      intro k hk
      obtain ⟨m,ok⟩ := mem_filter.mp hk
      obtain ⟨l,u⟩ := mem_Ioc.mp m
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,u.trans le⟩,(Nat.pow_le_pow_left u _).trans cut,?_⟩
      rwa [mul_comm k,add_comm]
    apply (Nat.mul_le_mul_left _ rev).trans
    rw [← mul_pow,mul_left_comm]
    apply Nat.pow_le_pow_left
    apply (Nat.mul_le_mul_left (2^99) main).trans
    exact le_of_eq (by unfold Q;ac_rfl)

theorem sublinear :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let W := ∑ d ∈ n.divisors,d
      ∃ k : ℕ, 0<k ∧ k ≤ n ∧ k^100 ≤ n^99 ∧ (k*W+1).primeFactorsList.length ≤ 4 := by
  obtain ⟨C,n₀,_,h⟩ := sigma_many
  refine ⟨max 1 n₀,?_⟩
  intro n hn W
  have pn : 0<n := by omega
  have pw : 0<W := pn.trans_le (sigma_estimate n pn).1
  let Q := (Ioc 0 n).filter (fun k => k^100 ≤ n^99 ∧ (k*W+1).primeFactorsList.length ≤ 4)
  have main : W^100*n^99 ≤ (C*Nat.log 2 n*W.totient*Q.card)^100 := (h n (by omega)).2
  have pos : 0<Q.card := by
    by_contra! h
    rw [show Q.card=0 by omega,mul_zero,zero_pow (by decide : 100≠0)] at main
    exact (not_lt_of_ge main) (by positivity)
  obtain ⟨k,hk⟩ := card_pos.mp pos
  obtain ⟨m,a,b⟩ := mem_filter.mp hk
  exact ⟨k,(mem_Ioc.mp m).1,(mem_Ioc.mp m).2,a,b⟩

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma geometric_eval (b : ℕ) (hb : 1<b) (k : ℕ) :
    (b^k-1)/(b-1) = ∑ j ∈ range k, b^j := by
  rw [← geom_sum_mul_of_one_le hb.le,Nat.mul_div_cancel _ (by omega)]

lemma linear_eval (b a k : ℕ) (hb : 1<b) (pa : 0 < a) :
    ((a+k-1)*b^k+1-((b^k-1)/(b-1)+a))/(b-1) = ∑ j ∈ range k,(a+j)*b^j := by
  have eq (m : ℕ) :
      (∑ j ∈ range m, (a+j)*b^j)*(b-1)+((∑ j ∈ range m,b^j)+a)
        = (a+m-1)*b^m+1 := by
    induction m with
    | zero => simp;omega
    | succ m ih =>
      rw [sum_range_succ,sum_range_succ,add_mul,Nat.mul_sub ((a+m)*b^m) b 1,
        Nat.mul_one,show a+(m+1)-1=a+m by omega,pow_succ]
      have h := Nat.le_mul_of_pos_right ((a+m)*b^m) (by omega : 0<b)
      rw [show (a+m-1)*b^m=(a+m)*b^m-b^m by rw [Nat.sub_mul,one_mul]] at ih
      have j : b^m ≤ (a+m)*b^m := Nat.le_mul_of_pos_left _ (by omega)
      rw [← mul_assoc (a+m)]
      omega
  rw [geometric_eval b hb,← eq k,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

lemma column (d u Q : ℕ) (pd : 0<d) (lo : d≤u) (pq : 1<Q) :
    let k := u-d+1
    let B := Q^d
    let V := B^k
    (∑ v ∈ Ioc 0 u, ((if d≤v then d else 0)+(if d<v then v else 0))*Q^(d*v-1)) =
      Q^(d*d-1)*(((2*d+k-1)*V+1-((V-1)/(B-1)+2*d))/(B-1)-d) := by
  intro k B V
  have h : 1<B := one_lt_pow₀ pq pd.ne'
  let A := fun v : ℕ => ((if d≤v then d else 0)+(if d<v then v else 0))*Q^(d*v-1)
  have cut : (∑ v ∈ Ioc 0 u,A v) = ∑ v ∈ Icc d u,A v := by
    symm
    refine sum_subset ?_ ?_
    · intro v hv
      obtain ⟨a,b⟩ := mem_Icc.mp hv
      exact mem_Ioc.mpr ⟨by omega,b⟩
    · intro v hv no
      have l : v<d := by simp only [mem_Icc] at no;have := mem_Ioc.mp hv;omega
      simp [A,not_le.mpr l,not_lt.mpr l.le]
  have e : (range k).image (fun j => d+j) = Icc d u := by
    ext v
    rw [mem_image,mem_Icc]
    unfold k
    constructor
    · rintro ⟨i,hi,rfl⟩
      have := mem_range.mp hi
      omega
    · intro c
      exact ⟨v-d,mem_range.mpr (by omega),by omega⟩
  have val (j : ℕ) : A (d+j) + (if j=0 then Q^(d*d-1)*d else 0) =
      Q^(d*d-1)*((2*d+j)*B^j) := by
    by_cases zero : j=0
    · subst j
      simp [A];ring
    · have lt : d < d+j := by omega
      have pos := Nat.mul_pos pd pd
      have ex : d*(d+j)-1 = d*d-1+d*j := by rw [mul_add];omega
      unfold A B
      rw [if_pos lt.le,if_pos lt,if_neg zero,ex,pow_add,pow_mul]
      ring
  have sum : (∑ v ∈ Ioc 0 u,A v) + Q^(d*d-1)*d =
      Q^(d*d-1)*∑ j ∈ range k,(2*d+j)*B^j := by
    rw [cut,← e,sum_image (by intro i _ j _ eq; exact Nat.add_left_cancel eq),mul_sum]
    have w := sum_congr (s₁:=range k) rfl (fun j _ => val j)
    rw [sum_add_distrib] at w
    have z : 0 ∈ range k := mem_range.mpr (by unfold k;omega)
    simp only [sum_ite_eq', if_pos z] at w
    exact w
  unfold V
  rw [linear_eval B (2*d) k h (by omega),Nat.mul_sub]
  exact (Nat.eq_sub_of_add_eq sum)

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma half_sum (n : ℕ) (pn : 0<n) :
    (∑ d ∈ n.divisors,d) =
      ∑ d ∈ n.divisors, ((if d≤n/d then d else 0)+(if d<n/d then n/d else 0)) := by
  let f := fun d : ℕ => if n/d<d then d else 0
  have eq : ∑ d ∈ n.divisors, (if d<n/d then n/d else 0) = ∑ d ∈ n.divisors,f d := by
    rw [← Nat.sum_div_divisors n f]
    apply sum_congr rfl
    intro d hd
    unfold f
    rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 pn.ne']
  rw [sum_add_distrib,eq,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  unfold f
  rcases le_or_gt d (n/d) with h|h
  · simp [h,not_lt.mpr h]
  · simp [h,not_le.mpr h]

lemma packed_sum (B R : ℕ) (b : 1<B) (_pr : 0<R) :
    let N := R^2
    (∑ n ∈ Ioc 0 N,(∑ d ∈ n.divisors,d)*B^(n-1)) =
    ∑ d ∈ Ioc 0 R,
      let k := N/d-d+1
      let q := B^d
      let V := q^k
      B^(d*d-1)*(((2*d+k-1)*V+1-((V-1)/(q-1)+2*d))/(q-1)-d) := by
  intro N
  let f := fun d n : ℕ =>
    ((if d≤n/d then d else 0)+(if d<n/d then n/d else 0))*B^(n-1)
  let g := fun d : ℕ => ∑ v ∈ Ioc 0 (N/d),f d (d*v)
  have cut : ∑ d ∈ Ioc 0 R,g d = ∑ d ∈ Ioc 0 N,g d := by
    have le : R≤N := Nat.le_self_pow (by decide) _
    refine sum_subset ?_ ?_
    · intro i hi
      obtain ⟨a,c⟩ := mem_Ioc.mp hi
      exact mem_Ioc.mpr ⟨a,c.trans le⟩
    intro d hd h
    obtain ⟨pd,_⟩ := mem_Ioc.mp hd
    have gt : R<d := by simp only [mem_Ioc] at h;omega
    have lt : N/d < d := (Nat.div_lt_iff_lt_mul pd).mpr (by
      rw [← sq];exact Nat.pow_lt_pow_left gt (by decide))
    apply sum_eq_zero
    intro v hv
    have u := (mem_Ioc.mp hv).2.trans_lt lt
    unfold f
    rw [Nat.mul_div_cancel_left _ pd]
    simp [not_le.mpr u,not_lt.mpr u.le]
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors,f d n := by
      apply sum_congr rfl
      intro n hn
      rw [half_sum n (mem_Ioc.mp hn).1,sum_mul]
    _ = ∑ d ∈ Ioc 0 N,g d := divisor_flip N f
    _ = ∑ d ∈ Ioc 0 R,g d := cut.symm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨pd,le⟩ := mem_Ioc.mp hd
      have l : d≤N/d := (Nat.le_div_iff_mul_le pd).mpr (by
        rw [← sq];exact Nat.pow_le_pow_left le 2)
      unfold g f
      simp only [Nat.mul_div_cancel_left _ pd]
      exact column d _ B pd l b

lemma pack_fold (N : ℕ) (f S : ℕ → ℕ)
    (start : S 0=0) (step : ∀ i, S (i+1)=S i+f (i+1)) :
    S N = ∑ i ∈ Ioc 0 N,f i := by
  induction N with
  | zero => simp [start]
  | succ n ih => rw [step,ih,sum_Ioc_succ_top (Nat.zero_le n)]

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma radix_bound (B : ℕ) (f : ℕ → ℕ) (N : ℕ)
    (low : ∀ i ∈ Ioc 0 N,f i<B) :
    (∑ i ∈ Ioc 0 N, f i*B^(i-1)) < B^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have u := ih (fun i h => low i (mem_Ioc.mpr
      ⟨(mem_Ioc.mp h).1, (mem_Ioc.mp h).2.trans (Nat.le_succ n)⟩))
    have cap : f (n+1)+1 ≤ B := low _ (mem_Ioc.mpr ⟨by omega,le_rfl⟩)
    have h := Nat.mul_le_mul_right (B^n) cap
    rw [add_mul,one_mul,mul_comm B] at h
    rw [sum_Ioc_succ_top (Nat.zero_le n),Nat.add_sub_cancel,pow_succ]
    omega

lemma digit_same (B i a b : ℕ) (h : a ≡ b [MOD B^(i+1)]) :
    a/B^i%B=b/B^i%B := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self b,← pow_succ]
  exact congrArg (· / B^i) (show a%(B^(i+1))=b%(B^(i+1)) from h)

lemma radix_digit (B : ℕ) (pb : 0<B) (f : ℕ → ℕ) (N : ℕ)
    (low : ∀ i ∈ Ioc 0 N,f i<B) (i : ℕ) (lt : i<N) :
    (∑ j ∈ Ioc 0 N, f j*B^(j-1))/B^i%B=f (i+1) := by
  induction N with
  | zero => omega
  | succ n ih =>
    have u (j : ℕ) (h : j ∈ Ioc 0 n) := low j (mem_Ioc.mpr
      ⟨(mem_Ioc.mp h).1, (mem_Ioc.mp h).2.trans (Nat.le_succ n)⟩)
    rw [sum_Ioc_succ_top (Nat.zero_le n),Nat.add_sub_cancel]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
    · apply Eq.trans _ (ih u l)
      apply digit_same
      apply Nat.ModEq.of_dvd (Nat.pow_dvd_pow B l)
      exact Nat.add_mul_mod_self_right _ _ _
    · rw [Nat.add_mul_div_right _ _ (pow_pos pb i),Nat.div_eq_of_lt (radix_bound B f i u),zero_add]
      exact Nat.mod_eq_of_lt (low _ (mem_Ioc.mpr ⟨by omega,le_rfl⟩))

lemma get_sigma (N i : ℕ) (size : N ≤ 2^18) (lt : i<N) :
    (∑ j ∈ Ioc 0 N,(∑ d ∈ j.divisors,d)*(2^23)^(j-1))/((2^23)^i)%(2^23) =
      ∑ d ∈ (i+1).divisors,d := by
  refine radix_digit (2^23) (by decide) (fun n => ∑ d ∈ n.divisors,d) N ?_ i lt
  intro n hn
  obtain ⟨p,h⟩ := mem_Ioc.mp hn
  have cap := (Nat.log_mono_right (b:=2) (h.trans size)).trans_eq (Nat.log_pow (by decide) _)
  exact lt_of_le_of_lt ((sigma_estimate n p).2.trans
    (Nat.mul_le_mul (h.trans size) (Nat.add_le_add_right cap 2))) (by decide)

end Progressions

namespace Progressions
open Nat
open scoped Classical

lemma wheel_factor (P : ℕ → ℕ → ℕ) (start : ∀ i, P 0 i=i+1)
    (step : ∀ j i,P (j+1) i=P j (2*i)*P j (2*i+1))
    (h : ℕ) : ∀ i p : ℕ, i*2^h<p → p≤(i+1)*2^h → p ∣ P h i := by
  induction h with
  | zero =>
    intro i p a b
    rw [pow_zero,mul_one] at a b
    rw [start,show p=i+1 by omega]
  | succ h ih =>
    intro i p a b
    rw [step]
    by_cases sm : p≤(2*i+1)*2^h
    · have l : 2*i*2^h<p := by rw [mul_comm 2,mul_assoc,← pow_succ'];exact a
      exact dvd_mul_of_dvd_left (ih _ _ l sm) _
    · have u : p≤(2*i+1+1)*2^h := by
        rw [show 2*i+1+1=(i+1)*2 by omega,mul_assoc,← pow_succ']
        exact b
      exact dvd_mul_of_dvd_right (ih _ _ (not_le.mp sm) u) _

lemma wheel_ok (P : ℕ → ℕ → ℕ) (start : ∀ i, P 0 i=i+1)
    (step : ∀ j i,P (j+1) i=P j (2*i)*P j (2*i+1))
    (h n : ℕ) (lo : 1<n) (hi : n ≤ (2^h)^2) (test : n.gcd (P h 0)=1) :
    n.Prime := by
  by_contra np
  have sq := (Nat.minFac_sq_le_self (by omega : 0<n) np).trans hi
  have l : n.minFac ≤ 2^h := le_of_not_gt fun m =>
    (not_lt_of_ge sq) (Nat.pow_lt_pow_left m (by decide : 2≠0))
  have pr := Nat.minFac_prime lo.ne'
  have d := wheel_factor P start step h 0 n.minFac (by simpa using pr.pos) (by simpa using l)
  exact pr.ne_one (Nat.eq_one_of_dvd_one
    ((Nat.dvd_gcd (Nat.minFac_dvd n) d).trans (dvd_of_eq test)))

end Progressions

namespace Progressions
open Nat
open scoped Classical

lemma product_read (M : ℕ) (leaf : ℕ → ℕ) (R : ℕ → ℕ → ℕ → ℕ)
    (start : ∀ x c, R 0 x c = leaf ((1+(c%64)%62)*(x%(2^23))+1))
    (step : ∀ j x c,
      R (j+1) x c =
        R j (x%((2^23)^(2^j))) (c%((2^6)^(2^j))) *
        R j (x/((2^23)^(2^j))) (c/((2^6)^(2^j))))
    (j : ℕ) : ∀ x c, (R j x c).Coprime M →
      ∀ i < 2^j, (leaf ((1+(c/((2^6)^i)%64)%62)*(x/((2^23)^i)%(2^23))+1)).Coprime M := by
  induction j with
  | zero =>
    intro x c h i hi
    have z : i=0 := by simpa using hi
    simpa only [start,z,pow_zero,Nat.div_one] using h
  | succ j ih =>
    intro x c h i hi
    rw [step,Nat.coprime_mul_iff_left] at h
    rw [pow_succ] at hi
    by_cases small : i<2^j
    · have eq (z b : ℕ) : (z%(b^(2^j)))/b^i%b = z/b^i%b := by
        apply digit_same
        exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow b small)
      have good := ih _ _ h.1 i small
      rw [eq x (2^23),show (64:ℕ)=2^6 by decide,eq c (2^6)] at good
      exact good
    · have good := ih _ _ h.2 (i-2^j) (by omega)
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_add,← pow_add,
        show 2^j+(i-2^j)=i by omega] at good
      exact good

lemma leaf_sound (P : ℕ → ℕ → ℕ) (start : ∀ i, P 0 i=i+1)
    (step : ∀ j i,P (j+1) i=P j (2*i)*P j (2*i+1))
    (mask : ℕ) (small : ∀ i : Fin 257,
    Nat.mod (Nat.shiftRight mask i.val) 2 = 1 → i.val.Prime)
    (leaf : ℕ → ℕ) (hleaf : ∀ y, leaf y =
      if y ≤ 256 then Nat.mod (Nat.shiftRight mask y) 2
      else if y ≤ 32768 then Nat.gcd y (P 8 0)
      else y)
    (y : ℕ) (cap : y ≤ (2^15)^2) (ok : (leaf y).Coprime (P 15 0)) :
    y.Prime := by
  have two : 2 ∣ P 15 0 := wheel_factor P start step 15 0 2 (by decide) (by decide)
  rw [hleaf] at ok
  split_ifs at ok with a b
  · have u := Nat.mod_lt (Nat.shiftRight mask y) (by decide : 0<2)
    have ne : Nat.mod (Nat.shiftRight mask y) 2≠0 := by
      intro z
      rw [z] at ok
      have zero : P 15 0=1 := by simpa [Nat.Coprime] using ok
      rw [zero] at two
      exact (by decide : ¬2∣1) two
    change Nat.shiftRight mask y%2≠0 at ne
    exact small ⟨y,by omega⟩ (show Nat.shiftRight mask y%2=1 by omega)
  · by_contra np
    have gt : 1<y := by omega
    have pr := Nat.minFac_prime gt.ne'
    have lt : y.minFac≤256 := by
      have := Nat.minFac_sq_le_self (by omega : 0<y) np
      by_contra! h
      nlinarith
    have d := Nat.dvd_gcd (Nat.minFac_dvd y)
      (wheel_factor P start step 8 0 y.minFac (by simpa using pr.pos) (by simpa using lt))
    have e := wheel_factor P start step 15 0 y.minFac (by simpa using pr.pos) (by norm_num;omega)
    exact pr.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_gcd d e).trans (dvd_of_eq ok)))
  · exact wheel_ok P start step 15 y (by omega) cap ok

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma packed_cert (r h : ℕ) (pr : 0<r) (pe : r^2=2^h) (sz : r^2≤2^18)
    (Q : ℕ → ℕ) (q : ∀ i,Q i=(2^23)^i)
    (col : ℕ → ℕ)
    (form : ∀ d, col d =
      let k := r^2/d-d+1
      let b := Q d
      let V := Q (d*k)
      Q (d*d-1)*(((2*d+k-1)*V+1-((V-1)/(b-1)+2*d))/(b-1)-d))
    (pack : ℕ → ℕ) (empty : pack 0=0) (add : ∀ j,pack (j+1)=pack j+col (j+1))
    (P : ℕ → ℕ → ℕ) (leaf : ℕ → ℕ)
    (prime : ∀ y : ℕ, y ≤ (2^15)^2 → (leaf y).Coprime (P 15 0) → y.Prime)
    (R : ℕ → ℕ → ℕ → ℕ)
    (start : ∀ x c, R 0 x c = leaf ((1+(c%64)%62)*(x%(2^23))+1))
    (step : ∀ j x c,
      R (j+1) x c =
        R j (x%((2^23)^(2^j))) (c%((2^6)^(2^j))) *
        R j (x/((2^23)^(2^j))) (c/((2^6)^(2^j))))
    (code : ℕ) (verified : Nat.gcd (R h (pack r) code) (P 15 0)=1)
    (n : ℕ) (pos : 0<n) (top : n≤r^2) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 62 ∧ Nat.Prime (k*(∑ d ∈ n.divisors,d)+1) := by
  let B : ℕ := 2^23
  have eq : pack r = ∑ n ∈ Ioc 0 (r^2),(∑ d ∈ n.divisors,d)*B^(n-1) := by
    rw [pack_fold r col pack empty add,packed_sum B r (by unfold B;decide) pr]
    apply sum_congr rfl
    intro d _
    rw [form]
    simp only [q,pow_mul,B]
  have lt : n-1<r^2 := by omega
  have c := product_read (P 15 0) leaf R start step h (pack r) code verified (n-1) (by omega)
  rw [eq] at c
  unfold B at c
  have g := get_sigma (r^2) (n-1) sz lt
  rw [Nat.sub_add_cancel pos] at g
  let k := 1+(code / (2^6)^(n-1) % 64)%62
  have a : 1 ≤ k := by unfold k;omega
  have b : k ≤ 62 := by unfold k;omega
  have u : (∑ d ∈ n.divisors,d) < 2^23 := by rw [← g];apply Nat.mod_lt;decide
  rw [g] at c
  exact ⟨k,a,b,prime _ (le_trans (Nat.add_le_add_right (Nat.mul_le_mul b u.le) 1)
    (by decide)) c⟩

lemma shift (i : ℕ) : Nat.shiftLeft 1 i = 2^i := by
  change 1 <<< i = _
  rw [Nat.shiftLeft_eq,one_mul]

lemma bit_power (a i : ℕ) : Nat.shiftLeft 1 (Nat.mul a i)=(2^a)^i := by
  rw [shift,← pow_mul]
  rfl

lemma tree_step (R : ℕ → ℕ → ℕ → ℕ)
    (recurrence : ∀ j x c,
      let u := Nat.shiftLeft 1 j
      R (j+1) x c =
        Nat.mul (R j (Nat.mod x (Nat.shiftLeft 1 (Nat.mul 23 u)))
               (Nat.mod c (Nat.shiftLeft 1 (Nat.mul 6 u))))
        (R j (Nat.shiftRight x (Nat.mul 23 u))
                        (Nat.shiftRight c (Nat.mul 6 u)))) :
    ∀ j x c, R (j+1) x c =
        R j (x%((2^23)^(2^j))) (c%((2^6)^(2^j))) *
        R j (x/((2^23)^(2^j))) (c/((2^6)^(2^j))) := by
  intro j x c
  rw [recurrence,shift j,bit_power,bit_power,← pow_mul,← pow_mul]
  simp only [show ∀ x a : ℕ, Nat.shiftRight x a = x/2^a from Nat.shiftRight_eq_div_pow]
  rfl

end Progressions

namespace Progressions
open Nat
open scoped Classical

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 100000 in
lemma finite (n : ℕ) (lo : 0<n) (top : n≤262144) :
    ∃ k : ℕ,1≤k ∧ k≤62 ∧ Nat.Prime (k*(∑ d ∈ n.divisors,d)+1) := by
  let mask : ℕ := 0x8028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
  let P := Nat.rec (motive:=fun _ => ℕ → ℕ) (fun i => Nat.add i 1)
    (fun _ f i => Nat.mul (f (Nat.mul 2 i)) (f (Nat.add (Nat.mul 2 i) 1)))
  let Q := fun i => Nat.shiftLeft 1 (Nat.mul 23 i)
  let col := fun d =>
    let k := Nat.add (Nat.sub (Nat.div 262144 d) d) 1
    let b := Q d
    let V := Q (Nat.mul d k)
    Nat.mul (Q (Nat.sub (Nat.mul d d) 1))
      (Nat.sub (Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.sub (Nat.add (Nat.mul 2 d) k) 1) V) 1)
       (Nat.add (Nat.div (Nat.sub V 1) (Nat.sub b 1)) (Nat.mul 2 d))) (Nat.sub b 1)) d)
  let pack := Nat.rec (motive:=fun _ => ℕ) 0 (fun j old => Nat.add old (col (Nat.add j 1)))
  let leaf := fun y : ℕ =>
    if y ≤ 256 then Nat.mod (Nat.shiftRight mask y) 2
    else if y ≤ 32768 then Nat.gcd y (P 8 0)
    else y
  let R := Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ)
    (fun x c =>
      let k := Nat.add 1 (Nat.mod (Nat.mod c 64) 62)
      leaf (Nat.add (Nat.mul k (Nat.mod x 8388608)) 1))
    (fun j old x c =>
      let u := Nat.shiftLeft 1 j
      Nat.mul (old (Nat.mod x (Nat.shiftLeft 1 (Nat.mul 23 u))) (Nat.mod c (Nat.shiftLeft 1 (Nat.mul 6 u))))
        (old (Nat.shiftRight x (Nat.mul 23 u)) (Nat.shiftRight c (Nat.mul 6 u))))
  let code : ℕ := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0x0400c40820000020000020000400420800890420000810840000410021010420421c30821010000411810820c10840803410400040010040c20450400010000800400800401000400020000420000820000420410c00870400810000810831c00020020070420c70000492030401040420020000440020c30420c00400400410000c30820800020440420020440450040400041400430c10c10420000420400850001840430800c20830821c10c30470440420410421000010020c10810400831040410000800080000400c11030820070400421420c10022420000801070000400040011c00020830840400411450810010010c10801010811c10851001432000870410820020c01021c10400810050c00890490000020410430c30c20400020010430021041400410050410440070810020400430410412400011c10420c10041000420000410000010400800820040c200a0000410030030400491010870040010010440050451c10c10c00050810030000411470420400810411830840000010030020810820470810010830003840400040800400c00c20400410010400420470840400c20c10000400000001030070400420010830020054442020810800010010823400410450030000830800c10801c40020030c00020c21020440020020000401000812440810000840020000401410440810000800410040450840000050831070851c31c01c00850400803450c00050040000000430800410c20400020401020010000030010811001010c01420042430410020000820000c20420052400030400411c30850c11080400410010040850472480000000840840830010810430420c00870830020030400810420c20020450001400800420c00000850410110010010030430020010c00400410c20410810460830020860410c70411400c40801c00010450020c10c40801010020840000820000c40410810810420810810c40420070421860800840001030040841010000c20050c10010400410020410410000010400c40410440401011450000020410000000410400000420404440020c00000c51410020440411030410010010410800410052410840010020410410c51c20c20020451481c30460010021450401060040020430430000430020c10001800c11c10c20810000820050010400401040000050c00c010214408108100404000b0011050440400c200408014104000414000100200104100000100100408108100604018508204504004104510d0801400420000450000c21040420000010401011400420c10400450041410850430c00020820000050411000420820060401020000450440400040021000010c10020010c71040820821030480010480431820440400400810020470000400440800000020400440400450001c200400310314604400108208200404000200000200200304b0020410410410000000411001810050020440cf0820040420001400c10c00040410810440440000010021420420400050000410800411451410000841400480020410420000011440401400010010400481c20420020010450820830000850c10000421000810410c000108008004100000500014008008504b0410052400021060840021030450890411000410000020050000810413430800000430010410460820021800800020810011040400840010062020010400800401c33c00010060831c000204408000100e0811000810420800800480430c20050040000000810040410800000000810003411400421420810011420c40000840491010840800020011000800001400c60040821070031c00460410000820010000400440800441830840021430c31400412020401800450820c20400010010030c10011001430410020410000040c10040000800020400040c10400c00810001010010401050020000000051010410c11810810840400010011c00430420001400000c10400010400000430020810c100004104b1020020020011420420000000020401402c10810810400c10010800430050420400420411400800010830c20040400420400410400c30810000c10000410041410410420000400090020020010402420810000030410000c0040
      (Nat.shiftLeft 0xb400080001030400001000010810010410cb1830000400000c10440400010430860420c00030000810000020020800420400c30050000030050800c30c10020010000410c20c100000e0c21010c00850420820c00800020c00010020c20430910010401050420410c00020810080c100500000204000200204004524404010d0c50471000c10c00011410432410410c10400020810020020020050870c20001832450040010400010400410410c20420411412801070480000011130c00401020800022820010403460440030c10800c00400001010030411010830832c308400300d0010420010001800880000010820040000020011800011000820030011000840010c108a0010041001010000801840070020c10001010450420450810c11912420800c10010090400c51c00810040031030040810021050031c00410400440000c60840420810c10030850030011400880c70020440840010c000a0810431050840010430010c100100014000404018a0021421c00410441030020c408304204000508000004804500010208308104300100018518108008000b0000003420400000c40010410083c00800830020440080000410870420810820411010012410440800420001040c90820050410830410810020840000800840400040410c00030410060001490c00020430010401010420420030441850c10400840c10011423460030820c00030400030871021420000411030830c20030400850440800840c12c11402440000450010010020810440c10c10800040000c10440c400010000304208400700004104708404204a0430470420800860040c12023420410420c00020c10c10000410020810880470401052410400010480400010c00410430450000070800040050050001c20400830c00041420430012410c200000204714200004410000700104a0400431421010800410000821020000c10c134004108200008b0400811000410830440000410431c00c100000108004104708014800108300110100000308134210100300204000300408214004610000218104000320708000a0810c40020010810020000800810010c31810c20000850c10020081010410030432410c404000200000300108000004100208004d0430c00840410400000833410110400c104100a0000041410020000010030830420070010860810070820810010000001430800410c20800030000442400c00030010450021020020800030800400410010ca0c00c30c30020420810c20c50400410830030080040410000810470c10820010410800030030410010c00020860011802420c10040030012020090c00410471000400080000c00420000820040072480080010840020000420440810410430020c40830820441011c01040c00440420400810410110c00c10470c010a1811002010470001021410401400080020410410c60410010000410020030010451440c100200108210000208204e0400850800020041410000800000001000000040c70c20420801800c20810410821c30430850410c218100f0820000800410c00802400400c10020020420010001000830020000c90020410440020410c50800440400830810410c10c20421450410800800420440810400030821422460410420410811410821c01010800411470400400400020c10441871400840010c10410000040000000c00431c20c40011c00830040010410450030010410050030000400461030020420020000470430070c110000214108704510300200714004804b0400410110c10800800800040c80c300000000204004e0410400020400800091432430810000811c40030060801c10411453400420020c200000e0c10810420410830050000400440400010880012440440400410030820010000030451440800000020420c008110014304214208100004004300a0c300508208400124304500000108700a00008108010204104310204004200a0c10020400420c20400c10400050c70020000440000020800420811002430440c10020420400c21c90810010000c01410410801000841051091871010420000001030420000c00470000810020c11040061020830c2081181040001040002102002 12288))
      (Nat.shiftLeft (Nat.add 0x0010800431c50011013802021c208008000200004008400900000000004214000210000114900320814004b00034000200104504304114008200400304908100000e0400c10c40c000110004214d00204508900104c0030020440000810421400000c20030000ca0400820000c100100220014004404d1821061830820c20030800000010411820402020c01401420011010820831c00031c200308208010010008704400104b1c10420020010410870450800020020810421430012011000400841491000040000080001410450450800400c00440430010450440070000410830410420410000420420c11000011030cb1020800050460420430020010010830030410cd24304a0021812820401440430c214304710100304108204210014200000004d0010402040000010010400810850000010021820c30420000830011010430c30820400421000411c204008a0440030420450030c20010810811020400400020420002000000000410000011021400c01852000400021400050000810040c200100518b00204a1c104200008310300208104108404004008508d0431000060000410022430410c40010820440000800420820020810842410040830800000410400030040811010430400c10830891020800071011000c30420440020481000401830c60410010430000811c204000b00004100300224008d08604114e0440091c000104010a0000810412400840042000440870400440c008004008800004104708708504810d0cd0820430040400411011040060800020430c00420810c10421410010000c004d0c404000804400204700504004a0000000c00400060070430820000c20000021000031812020460430800020050080c11010400830800040400810c70c00410020020030031c01021c62421010020070000431c200b0400040040400810030840400000010830041420020400010410470070010400472c01010050851020430440812020c12460420010020c20050140010410490000800000470040040800030c00080420040840810010570010002c02c00000820c00410480430000840800010420401850000400000031010c00c104404100400308100200200000200004300404214204504404018400208c0890c204200004304010108100508200004014200008304e0000471031410c004a10008200200100100814d0402420810850810810840010000c118210100100800004609104204014004304408304304110404000d1082410812410031011020021000420440c00820430cd0021c01000431410410c00410441410c41000410030420060410441050050000820011000400c50800420000050140810c108e1801070021010050830030cb0010000860430430430c20000410010040070070000c008708204604004004020000208034410004b1410840030c10430800040800801410020010400440c10410430012c204000108008104100008110404004700508200000010600720204c0011c60020050850c20410402c30421400040800001c40800001471c00411001c20c30c11000020402020040000840c00450401010410003400020c40000c104300910d00004a08414000100004404200c0400410400400820010412000420470000422021030841000010431000800851401810030810400820810010410001090010031010840420030400030030830030410031410030c10400010471000800030401420030410000c400404000300504500b0410441020000c20410412020020850830012000401461020412810010030c21023411491040000430420800090460410000000410010431410022c50010420020010ca0c20010030030401830440020010001400032010c00850c10c00410033430010000452400400830400811000010410021020011481430420020050411c204200000100900200000d0000410420020422c20021810442000412401430010c22000000050010030840800010832820400402c00823440420040020000010010810c008110404300a0400810c50400420840410022080400400040830c00c21052c10820420000001011000021001c00420050810010830c118a107001000044002042000
      (Nat.shiftLeft 0x1440000010800020000c11420010c00020820040802411050830040080891400801450c008014a0811851c00450001811001420c11020010443400811c21400011800850071410810c01410820c51800400410020040001400000c200108100308400004214104104708008404008020004100204200024700a1c108300204000404400508404100500000208000000000210004200410110008000514604000000414000804404000400000200308004210204008200015300204108714b1410831c40830400450400820090021000c10850820000010060400840491400060512000000010012070021010000020011000c31c104008304308004a08010200404304008004104a0400800030400430010020411010420c20061012000001040820400400000000820c20031040010030080400430010c81020000030420c81860c104200714000604d0021c00400c21410020420401400820440020ca0011c200214010514200304b1c00800880031020810420051800040c80c10c00440051010040040010020020040080402800420c100804800008600348108100114230008004008008004204204808a0820450010411410820011411082441410491020880021000030020060040840430030010400830010802c10440400c42840031410810800000060030410011042010000c10831030020010c91440410c010200b0010400820400c21400001400421070400410450820050410022c00430430410c10420821020001c60401070401811c00810400c10000000410450800410410001410c10081820400c400020a0c008018528400424504b08104004004000004110618100208000014100004504600300004508210c0c40400830c20430881401400822010401422090411c000504204400110010404100004a0001440450c50400400430820010811030000800401021c50010400000410412470800410402430c20421441070811030031842800800000410061430000811420040410470401c00cd0c104100644000000008100814104314104308000200b00210110414414100108304004104108504004d0410050800030490841030810000421820c00021c004d0021090020c40000410831410420810460000440c00420010400c004700000410904108a0001420000c210010000008404404304308028108008400d0411401c10800410080810820452400420020000412010021020880410850400010c30c004414604404108600104618604110604d1080040000800420401020440440020410800810400061400800c104818134010008804904100004308404600d0020ca1801411430840840811c004810300020904400000104224314004400000c00208100204300504004008310008004000120408110100014100110808000b0410010442800c00c10440030020420860440051c904205000008000000004100208004108510028b0c30c10400130000410421ca1050420420010800000480001414c104104d1052410011420431010410000400030810c404004200008108008004300404000208104900100714010000204314200014900b0440001800010410470430c00000500440410840010030000c60800cb0401021810010001c20410420411000810030420020421400400410400411400040410100c10830020001002c104600900628100104100000200b0401420020002021430810030850420410400440840011010c308d0012c80833030810021c00020004021490801800540420400410cb0820821010810400c10430020400401000040002c004000004214100004104600200b0041460410420c20031030030c21000020072000832c80040800441431411000c000908100204000818704004a00d1800c30020002080430040411c624104104100004400e0000491000430020800420020400010880000870800890c00811040402030000000821030010410800c10000040830c01451401040800822001800010810031400011412020800890010800420800021420c10c20400830560410800430421420810000410000410000410410830040800c80c10c32430400c00020420c30801010810020810000800030020400c0044 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x0040041c50040831000860850030401800801410400020020420830400031401420000410400401020410410870412412020450400410040c51020420c51001400400430400020020810020800000010010810031020420400800810801000050470041040440020440410811010480c000004430008b0c200100010b0010810020401420420420001010c01440020401410012c004204a00000900301200200008400010208100510118110608104000500c1421401400010880400020810011430000010490000811011000410410c00000020410010410460421010010001830811060010c404a0401040010c700410708000008004408504b0801411480c20050810082000010010820900420c00401020410451010810c10c30000421000000810030830061050c60800010820c00040000010c00000c10470c00050411410420010470040c10433411010010020c80020013420410820801050820000c008100008108018208a0c008a0400060010801c00011460420000451410820070840810030420400400000031400020410440030400421041030400410810410000081c10480400421810030420000010401040020800001000080012090c50410430c10411800460850c00401070012900870c10811420c00810420441400020420000401000000800850c50400820001820470410030820081070800040040c10420c01020800840400011410c10000040410450821490450400ca0400002011400822410850050040440010031011400021040803411c51060460042411432010410450c500200008b0801070800400000410030410830470802000c10000c004110100104404000900510300014908108108e04104000100308100d1001c01460831050420010011410830400010880410020c204200804000400104110508b04004014408400100834100220118600000210a0010c000a00504234014814114904408004200000208200104808000000a00230004000000504108600000104108200304004414218104004a0800070440010410c11410801800050c000014214108b0821400c404404e0810c214020100200101310000810d0030000810030440000c20810440021c41450c00081020810840c10430430040040810411020c50010062c100000208000204004200b0020002880802040c410408b00200204114110300100200010004304a0800040c50410410011020c404138600a0c020c0010800441001020400c90c10010811001420020010001c214000908508c0841453c00810030820481400811000400000802410400421070800820850410420420000800c30030000023411410440c30c10800060031440020820840810010460860840041020010400800400000401410c108000204b0480800040c21850480020001c12010460810001010000c60411040430020c00420060410400c01420020051440c60011c40002820440811010010c400204100208010008120314000000018008100a00700504110308118004208230000e0000000480811470400010840060020000010830400841010080010820000820021c11080410002410400810c20010c23020010001440400c50800030040440800400012010090410040850080011000400020011540000400c50410810421400441040000070420400c00000020401030840001800011070820000c70c50420800850021840020850440000831021810000000420080000430810411040001000010420400821800401001400020040070821440810001040010800020400090840080440000030010820400810850400430c01450020000c00820010c214500500028308100014104004904004104200204108004208504014518400b0020420810050000440011050040441021c400204004108200204000104100204014800314a0410010801410011410060870821840020411410c408104304000600000120018104404210100304108a00308500a14100110200104d00004400000b0800470900c000000700100120400b0850c40011000010410020000800c00003420840010820420c014100114b0000820000071811050c00810400491460011000c308000300200008124a
      (Nat.shiftLeft 0x3800000810820451081020400000c30410810020020420070800011400400d104008400404000c0050060c40c21840c410500008208308100108200100c0000430020810850410400001452020c00040820c00400040c00530c02c00000410000800810030440000c20410010820410000000400c02000890400c02020060031051021010430051400c00820824460010400c10040050410010001020c300104304b00014608010014b10f04214b0070000880420040000470000400010001010440c014800004a0400850002001010022820040011030810000090000000090000410c40410070c218008110300e0002021810401c00050010420010c004200300008704a0000010000010820000810420440010000401460400420020000002870850050050421021460440843410450050061001020000820820040810c20000cc2400020410000031c50c710100708200004000100014e0040000801ca0400431400810430080c50000800020020000821140400c10020c00c200d0010001040450811410c71000c42400000420420880423400000030cb04100404200d0800441013420020851081440400440441c00400401c20411420400021010810810842002800830041000810c10810460030410020c10000810030030800870801800c30040000020c51800410471010400011810c30870050450421040400c70412c11820860011471010000450230c00440000840800480050820400410820400830040050001010c50800400c30420841800420000000400000011000c100118110100000000210308210004210600a0480421020131000421000470820000c10810400120410810011400030010000000810010030040400842440090010001800460c204210404200904000004000b1450800c20800480020060420011420c00c90080cd0810010500401090810c00011c400204000b0830400020010400400060c10400031850000c404510034704000500104200200108808104200000100508114004408000104518200404e0420410000830010810411021010410400831c40020082800040420420010c504800220120114400100200208c3410422440401410830082830000010c004118a1c10410001410040421011040040840030090010c104008000008504500200008100214208208a0020c20010020800820810410841010440011050020050000c00410420c10010070c30820831400810010041020440400df0841021450810c110d0000800c70410800020401c60c020008000e0c20010030400020001450000830451810850880c20010810450400010800860020430040000471420460c20010400030c20c10860c10061851820060000c90400c70ca0800430c80030800400400010010400001020000810410c10801020c01450801420850411820090020070401440c104b0050000000070420400040822810c40001840412042050820000000020420470cc0050020c004000a08508118500220110b0c40041c41820412410850861011421c008000208104108604400200200100504408500108004218800408008000100418108508110100818000504100100100800100208000210300200204208218210414600200d00a08004104014000008914300004100208c1010c00460840010070c00010420020881420071040052410020051020410020001841420040001400c100408208d1050440070410850460430800830030061040430020850840c51451820883011400820010801031400010402451020c11011810850440000070000810020800800871400810010080000820d30400090022030050021000800813460400441000011c00c11400830431800440401000040410860820c10451010410410410000431a51400420c90400c60020400000410435090050000410c31480c040208c0401010070021481430801050010800450020450400010410420811820010001480131421c60ce0c00070010850450080010c30000820400811840430d10000800010c10801451821800030031411c21002431040c00513000451880410420410810410000480412431410800020840020871c20010410820010400430030800c71c0 12288))
      (Nat.shiftLeft (Nat.add 0x0421000411051810c30810c01400000800c91810410003420c618300018000904414100200124108210404504a0020cc0461020010021000000020030030801840001c004104618604200108614508500000504a0840020851c20c10c10010020480031050431420c400304000214208a0c00000001020031010010800470800c40830030050c10020c10000c20840c20810000040060470400400002050410460840830010840410c40810050820420800c008010004114320500d08208818000400000204108714004118100100804308500204104200004a0430400850400010810010460450000811c20400c400134400700408000000400c0400413401000800420c11410810020410070c21050400021030461000420000c02400840c10020420010c00c81470810893010482c00471020000c000800004200200c0000820010410010000420c30070840000023020840090c30023c00830c10020011800850480021430021000420410802020c21000cc0c01041062400080400400800801060400000c118000700104104300004e0031cb00504008400110504304508a0843400c10041820c80820c10c10800020000830030020820810471c10441050080002883420070000021810001000421c104004a0800c00802860880020c100200d6800850450840011c20c00010050031c31020000810030800050861420c00070c30820801400020810410001021880800040c20420400810400c10040030000850c40cb08c04104110c1400440060c42000800800c21440010440460802450810800060810010800010820410400c00010c10040810000000c00440442440870050020450c50021831020000430490020830000810800400811452001800813c00041410470450031000860c310900e04514000500200404000010008420000004100c00108508000100b1470002c80820c00020441400000800020410800c00001400020850800430470030050450000431031410c00810060001800000410461410840010012420010001050020070c00880c00412810c110600700410014500000004418000208138220b0020c70091830c01c10830c410004b0400410850420430030040c00412412830c10800010000020010050800410c308a1010051000000470000000800430810001010480802030030c00001440020060440841800400010021000480401c10060890830810c00841821431010c10450880000472420c00400c210004a0850410c20800865000010490840470c00010470820070010c100010108000408000004000a0020030051090810010870c20c20410020000061c30000800820420800830400020030020000800011030430410000800420812000451870000400012401020430000820460810040040c020000200220004d1861820030c50000441030810c00c100400200308204208100208310104004204108000100010000214214000b0411840420811420820030020420410000cb0020810800420c30060020420c11040010c10c10000440c108000110300300a0410010800c60820840410440470000c70401c50062820810881800c00832c10810c10c600200704804004d08a0041400000090001090c00c108d00000100a1000400410810400851061430451012001c40450022000420410020000010410830000850810c008100014110b00000104408a2000820c10860002440471000440090850c10030460011040c00013830420830000c500400000d1001051820820830001840820422000c11410400010061050c10540c10800400c20420450010000810030020500411010c00040050c52010050000011420820810850410c21430450c00820422011440850010020400050c10010070430820460420c100c0021053830440400480090011c00830c30c20820050020800061051820080050070010040000020000000420001400034010410440821010410820000070c40000c10020400010810821800c41c104008304200408100404000108200704000000104008108004200104400108004008504500008100008e0010480821430040000c40010000c20010420401440001030821060840410040010810820450c1042
      (Nat.shiftLeft 0x44815600008d0000411030c50410000961000000420c200110008530404d0c30010840021410421871040000c304604618c0c81802810820810400c00420c22002060030410410000c10810c210208e0050020420001020410420020060000042820460000020800030060070011820840810530400440010420040422483c40c30000410420400821020c20000000061800410c04420410030400450801000000c20490000400030020c00000c00811430820c014000d0001810020c40c01c32c10800050020c40000c01021420c00401000020040c10c40800020851c000b0c008100000400d0810080070c11801020821001030410800c50000021481020400440820420810410031000000c21080400c20810c100c20000900310210300504400508100108200c0800801001040410c30c010b0000470c02410c40010020010820401001400400801010410430440c50410410010430013810c00040800860020c200100100304000508004e1081861c00043801420851040c30c81c10401810431412000c30cd0010c11c10410850410430030c13410420000000c108700508004418100008108b0431001801c20801000860830050c50000800470c21041420080000cc0450440830460020430810c00021800820820400020020800060000020811801831810800440940410440800020070400c01040000420010411020840800460400c33820001010861440420460400c00020810010441410840411820460060431050400010820000420000801c20000500410890000020421011440000000012040420830823830000010010050000400c10872400040020010c01c00860010410420840410c020108000400008510008104410200800008004210004400020100310b1420000460471c50441c00020021000c40c10c40400010c00000430000010001053c10420400c10010c40891410010410c00c40431c30000060000410020010421000020041010400c30420c700304114d0850400800c30030020c008000504404108204104204700a0812400840010400040400840450401410021850830821c008304000100b00100408000e0800010410420820850040010020010820440820052832050c104008420100700010008504208000130200b0020000800800810000870000000020030020430801841450810020050410022091830400030410820040800821430832010801801010440010401410030020440800000050410452851820400000420c70821831430823821c30001c33041410821433050400411000850430110800020840820401431000030800040820050420800060800430070400041440411010c70841480910440411811000000050010411020810811850450020c50411810c00c10ca0040021061021000050c10d220010104004500000010218500a00708218510004604000400200104108000134504210500404408100400e0410492000030030c51010c00800810820410422000080450040c20000860020851020c41c61410460401020410061820431090000840c40420040410c000d0400020410800030800460000800031840050000450440821040450400430840820000050c208114d00000008110110004004010304104504208510004414e04508d0c020108200500404404504800200110110a0450c20c00020c210200104604200118700100a08404100804904210010308d00000108204104000100028004008200100d0010410400030020c21020801000430000801840041830000c400200300408014208210000010124204b2060020002810420820403400461820400c70420c01002410040000421c30400401400420400450800400042400410010c000110010608008514108000004808300004500010304514200100410104004400108008500204110200504000100510610218208200100004300108120d2421880400c00400820c10470020c00050820800c00810511800800002411001c10003420400020440050030410840810420810c32801020800001c51020070010021851022421020050403c10850800800000800020011010811000860011060850820050002000c30c00010010020c10c40c50c0 12288)) 24576)) 49152))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 0x1440050010810800cb10400008008210814204108004010208205a1400010001410440050400011011840001880420420c408120d1c10c60850030810820410010820400430c204504500300204610324d0040030831420800410400820040800010023850002801c10420850800840810830040400c404800108108308010100500004414208700024100704108708000200a0c01410810041060c31c20030810cd0840000080000010810c00420022c12000411020c03030c31010020800060010020c50810040800040420020050040c41400060031000831021800440440410000410440c00440820000400480003480850800840051c004114e0040430402050000c40460000011430410440c20050000c204b0c70400061830c00410422003c00420000020020001000080410400000011080421400010440821810811880860400000400411050070c50800010c10880c000404104110200110404208400904210004110514114e08000208008d1030c70090021030420420000c20001000000821800040402050400411400460860400001430800451400440540042000000000410832020820011000c51851c00000040000050820c10800ce0400401020020801480430432830800000800820001400010400830800030401c20020821400410010010030470031c40c20820820000820450840000040830400c80850c000904110010201704108100010110108118204008000408104d0021c204d0830010890040400c30001001432000010481400820810011841c308a0060010010020420401040c01012010400420010801021410000030c00410c10030880c210010008108308100108b0c20420002010c00820400000421801042c40420001000800010020412021450812420410c00840410070000823410000040010800400040420040870c224110500204804108110308a04200f08010104300400004114508004208104200800124514008000904208a0401451000c00410c40801450440800040040001c50041c900108504010c0822400020810000040401820000020c00800041030440440022040010800000421420c00c10800c11020450000010810810411400400421020c10000811000020020440800c300008420308100104704208800304000000214100000100b1041410801810c00c11410400c50440410c60c70800820020c21440000410400c40020400401830020070830410420c10c30050040010040020430801010830440800041010400c10420892010040000800821801000420010000c10451410450c20011813020c200b0c20420c004004d0010800811410020000040c00410030860c40000840830400c304008508100400104d1440811060010820022c500210600204404200000108104000e08508210304304000300510004800308200d0070400450010851010470460410001030010070800020400050441400811800820800c50c00c31480c00820851000800080000c12080010430452000410820c30010020800440460040c01000411020c00040040800080022c104008104208304100018008400e14008004108004210c1000c20010020480820810010840012050051430020000020450421070451400400030400820c20c40041000060c00000020400000820c40810050c01010400042020801805840020010800000020c50c204104004000000400000204000b0c30821000410020c10c000008008204100d1020c12020810000001400000810020850401c90020c00810c40400010821000010010020800020c40001100020c40c10800400800410c10020880410c22431440020c10800450020000000041400470c20841000c70000c21000411011c33040002820061020020462000471030420020010400400850020c40010021800810001810830800c50410042440c21431c308200118a0c50c00450401440c500304014200404b0040810030040012020801020070400803c10061440001400c41c00820050020850030051010c20410020040000c01400010c60010050010400800840420820410010c20c10010031060030c40801c508000e0450011050800030440810c414100510a14108300a002300
      (Nat.shiftLeft 0x2410401c00810020440c614214108a0001030040c00430410452020c200000b1441011410020000801400010010c300a1090071030420050040430400010c90800060c40081042420400470070c20010040051060820010450820470401821010420000010460ca0020400c40c00890000400040080c700204204208200e1400011c00430800420040010400010400040010080430000033c10080410000420c00090400c30041441820000030031001021400c10021000420421001400400400420820821021001816801421020010401020020420c204404c0c00800800831040820410051560c40400020c83c00042030000030c00c40c71000820411010010000400c10c300b0010032420020000810440020050010d70800010041c114008014164600208004404a0000802c00801081c21430040420c118000000404304120314200a0450830000c10c104004104100208908700d1c01040c61010801020450422853040000430040420010001010800801040010040000810842001050410890410000410801002420810810400810420000430410090491000c80410811011080010070000010420050810000831c308a0020001000080400020800462450400011c20820c90401480400c21c50820451080410060840000820080402000800030010450800841080840c70ca0400000c20070030400830800820c40020040460440810040811000010c10851c30800c40020411400860010010800ca0411000000800820840420020010000412c400004418608200218600a04904400000908100004104100808008008010104a04a1850483041800c50410010000010451400420830410860400000021020400800800820000041070400400840000c10c20000410820841851012420460800011c03c00080410030431000070000060810020010000841440001c40000810030430c30000440020020443c20810000000060441040c504108d0c10810162001020000c50c02400080420031440010050011031000470c00830421c01480081000401020400031000420000011813400420421c20040810840070410410850c40030010000420930800420081860c10000850420400430800400020020420030800850000c00820c00850850410020c60810811040c10420821000850c00000800000810821810001cf0410421000421c21c00410440000830c00011450800c30430871020400840c20060440820010c80c200608200500b00304004a1460cd04d0420400c20401011811861c00432860001850030c10421c10c000100008208500110100d1802431c50821000020860040030001020000c00c10880c00440000400401800400c00042010000040010480000810820410810020420c00020c008104108100010108908200104600e0010000030020c40400050c004308a08000004a0810400840851400050001410c530a1010001400471010001c32460040460050402442421480c40800030020410000400410021800850020440040470040440431450400840c00401801020001030000060c20420020421431410400460420830850c20420460031880811001000420420010000411430400c000100200400a0c00430880400830420800c10031023c30011400410400430800440421010881c30412c20c20400c10040000050000c10c40030400c10800800420440c41042400020400422000400001804c01050c10c50820081000830842001830c21810801800c41411041831001c00080410003430010800800432000012800410020810841020410850060001c20020020800c50410c20000410000400030440820800410c02c50800000400000050410420c50430000c10000c31000c71810020410800821470c40420002870860041000080c00460010c02410420810451821c410300504f0c30021420410400800400000820c40412410000c20830000040420400000420001400020c00801030020421420820c20000010010030801450800000000400400830010c00010400000052011c004000108020800300208004224400d00c10520508004114e0c604200208100304004404018000300000504018a0872000400c40020401c504100310b 12288))
      (Nat.shiftLeft (Nat.add 0x0c710018108710b0020010801820830891020000081440020030810420401440841020000010081c00c01401020c10830810030c20020c62811410052040041860880020450c01080840c00000830000800420010c20000050c204008008324a0000010010401c50c11c01010881851000021000000400c10403060c210400f0800002410421010040c10820410010000850c51c30440410400830040031420c100300300b2410020040031410c01000020020001420431020030020801400011801420000800000800030820800401420c20010400830020840400010c50830070410021040010c400104008000014008118415002f1010c10c40413811010822030021c604200b0c00411850030012801041402050000c10420c010210e0400021020410020001410000840420800c11040040020010860020c00840830400000c00851001010400060000020800cd1430c410800b00808008504110108004004000304e0040480000451000830050000020800c33000050440810c01020800000011421c500000104e0870c40c10023810c41400c20040c314400000400004404000118004408a00e0c300308514020208d08520204104004300b10238104b0c30012010400420891001010c10c30801402800c508108104204000100d0020000c50821420403021000400020400400010041480011000030822820001400060800040401400000410410821460012020440832ca04100400214400000008108300414208004a00d0020010c30410430c108200c0822811800460000c808010014100100100208008104128010400118004208b10d0420010400800020021030411430020041400050401070802821c00450030000800000020400020c110004b1481430420400410070c10071810c30461420001020441000010002800811450422810440021440400c15050080400050023010460040000010c20000411c40000420010020040050011421040460470400020400050401001831020000010800c00430c00000000c30821020011030811000010410850020080810020840421410050400c61011000c00040c104008d0c109300700308208814100314708700300338000600200308a00004100300208000a0c200200100544101a1060c10c10440c00000031050c00410c500a0c11c018404414004104000200014a20000b0c00431801011040060c30820421400c00c42060410840060030010000020800000010031421c11830810404c20482070050c30420840020000020c00002c10800001021810040c20410030030000433c10480000400c80010821040000420cb0410800830070820000403801820010821450020420411810440480c20450400800811c00022420440c004000a0400800400020090c20813020871001410c20020c00051040400850c40020080880c11010032860420c40060800400820021040420800400411400440c008018504c0840000010030011c20401000050423800c514004204410408400208804008020300000f1810411420831401000001010400020420860050020821910000810441401c100c0450cd1850c20c30400800050c20421000810000031090800450051c20823010830030440430030410860441c118200100308304e0420400420420820050841030020400020c50421410813022010420010000010c10421401011080810050c11010400c304f0411001010400c40430450001030000030421401400800c10012c80000002000030c20c200004008014000a0420810c00400c000304504228114108304408204338000308104000e0411401420000460c200c08108004000914000a0400400820830821802400041071800401010050590481801010c20400400050440400830490410800c11450430010050c10820430c00832041001410401420031020400800800031440010470401800420000040010800840c10812000800820410002810081020412000800c80400c11403020410400400000820c408d0420000c70810880030000831070020c20820820400420400010821890020000060800420410010421832440041480020010c11030040000000c00010801c20c10800830c71c40c4003082
      (Nat.shiftLeft 0x0821410440410020400c10000430450000800c40020441010811020000840020811020400c10010c000128200100918920e00308b14018008204420020714014008208010008a0451400000452120050472081860021060c20090440420430c02060430810020c40040021030030420c008000900810010500f1020031400810c904600010008b0c10400070000800401c810314104118100b04018020a0432020040430431820c10480c01000091831c10050010c20c308304100100008004118018404f0431c114c0831000410c00090030401800411440010010850910000000400410000021420801000000041452800430450840010040431c20c10c00c00400c10040800000810c00460400000400041410030031c10010c61410c00881800030010440042420c00440810812c30410c60400450030010c00440430c80c00420c10010001400830440c40810800430c20851420000050410c304110100008000208108100118004404204100a2000420401c10410810440c300044004e1032470043810080800870080434411080810010440021881080c23811090410000c70051401800000c02410800400042000c20010c20440011010020400c200208404110608210014904130108700100100200804400004310504010204400a0400000050070c00801000030050411421411870000830000420860050010411110020821010810c01c21450c00431461401410420001800020430810c204100100d2012001000c50030030002421801091011810470021840020400410420830410812030480810421060402000010000020831ca0820c008204b0060821450411860420411011c00c20420040010c518200004200200204300508004200004400404120214604104100008c0440c31851000850010421001810c008204010110100e08000318404000110108910024010600304220310104204e0402420c00420830813000020c00c014b0800470801060400400010120830460050450020430410440021421810c01840000ca0400030040c10c100e04110000418b0801820440830400420491011421000842400080830c524404400010304c0020000010052000800030011420810c10000000404c00c20811000800401c400208020200e0420410420020c50820000040000440421000810c00400c20430421010410440050860802061410000410050800410400080020410400060400c30010801400031000450820c60420c008210400314018400404030404104200c1c20801000010910400020850012450810400890020852044800482820820410000822001440840410402800000410420060850011c60420000040000860830820040820020030080490460800891020c41001400400800411810020442432440c10063811421070810410880000c20ca0810840000c10410950011020000400822c10420160010800810020420440420c420508204104000700808a0400840821050020c10411031000c00c12050410c00001c01c00c004c0430020010020011c33c30020800420060c20800041440021410810021070c40801010c20000001000400840020400890c20430020c12000c20000020400ce0c10010040c10020000841c108014010108108800344000400018100800210100114704000408310700000204000210b1420821420010ce1801002c30031020c91001c50860410820400010010ce04400b10110100014508024008230300700710014118110118314104110100d0810830410441c40c00050c00061c11821400060851420000c204018a00118308b0c00020420850490450020820020840840440032021410020030041491030001410420c024108308118f1010421031401000c02001020400031420c20410c21420001011810401000040460450050c51850842021010000030802811c30030040c00013c10871050800400410c00010400c40000010410850410430c31401000400000020420450840410040410000400830c108f0050400c000204000000404210d0421c00821800841850400c40c300304314b04004100308908908010204000008104904a04200118214208010208210708300d000000080003082185046 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x0030c22400400040421000400820420400020c80010002410820010000c10400000c20ce0420c10812530000850410820c208124008100c0c03800c20810010820000400410030020020481400431000450010460400820060000000c40411c40090010010010020011010021052000410440c008204204a0880c00850c00420800c10410c100314004200310b0820400071802830420022430400810820080000420010871011840820c20411470860c10840c10c00810010060401840440412c70c208300104014b0410862000091010820c10842430010040c00010810001c21801440c01440010c20c004708000010008204310600404b3010400050800501430c40c21440000020c20460861010000440030804410050400420c10c00030490030010803c010300104110510c0410810c90c60443081400000910810000020091812090420411c40010000010063820801021030000031810020810010001470820000401c50050420441400040800000410030800c000504700108014e14000408b0000801480010430c10050460c32c00000470012450051800420820421020001c20420430000020c20421081c20090400440400820000000440081420820c30030c31450420430020400080820011800470800001001410c10400000440850860ce0440000061010440030820840c014020008000a0431430030460080070410821010803020000010450450020410830c10400800011410020823c000104000100810300200000038000b0041000010410410040000000420000c20c00801020020001051000020810400c10401420c20010010000000480860010c00451810441021010040800841050020020000040820810010020010c50420021c40400c40080020010420410410810011dd04a0840871490010030080030402010850400800c00410810c71820410831020440020000c23000870400c20820820451092013030400810800c10c31801cd0000420840831410420c40040c008408100410008200b1080440442401450040410020010880840420420830441408470401411440802420801850810020871000410820831021401c41041480400400800421000050800c30000041401c400000714108100b1050480040802410821c50000431000420430000c40020820000400420c01003010c00060460411490050000420800810432020030c40010010040440c404500400508004010328c1022401000410821000450010400ce1001020000810040810400060c03841042822000441400401420c01020440001090401001040020481011810441041070011031420051410050400441871022c10c11c20431011400400030420800020820800010010c21c80050c80800410400510011420021800021820820400400020460070c00c40000060010411870000420051000010050811421450402490410800490c000004200108120b1810400410000c02030020800020420020810410450440880c02010c200109100200014018700008000504400118604a0850020410020400440800040420870c40c10460820000850000430870c30430c20400420002c10400800420421420050021410000400810061020c40480420430420082020040450410c20410040411400ca0421031800030031021820030030880402020810000c204628210114e1030420810400890021400840400470c30011410c00801000000430030420420c60000c40420000820060450030020850841460430c21800400c30000860040c20470020810c20000051020050800401030c30c20c11c10c10c208108b2021010080040020430402c30000c10c40410820400891010002800430c300e1800433020c20c100e04e0030010810410460041000810c20c00851420014400440431000070c21020440410010c10011011420020c30030050010031c80c20420000c00c20830021001860811430000070c21850051420c00400880420022441001031020c20881000010c00000830810010821810040410010020431410031040430090400070032c21420002011460420400c40430440411030010c40c3045080045002080280002002103002008008041040045080085000
      (Nat.shiftLeft 0x2030021c20410810000c00440410c30820c10010c100200200214614108404504e0041010820841000030400c014200808610404828200608b0810c10c52800890c40030c30450080c200100008110900220914700604204020a00200e0002052030c20460010421132050010400050430410410010810470420430430c00420440430021400410800820c01420590c20070011c70010030c01420411410410010400c60430421800011000c30020030420c20020410040c20440c010000000214108510210004004324108400900600018408014a1040003050010410020402440022cf0400810800410010060431061840800001410000000420c20c00031012420430410821421020410c10c000300420000004000410200100004e04e0020410080410021051000400c50830c110308318100100100208204008300200114110910120010008000400704210e1c11420411841000800400440050400030420080401460c600014d1060000c02010c000004208020b0c10020c40800430811410c20430c10420001050800431800000820410850080820c00480410820842850c10400050001030420030000450c00841401020410500050c00420040000c408604b0420000860481c200104a04404418a2032050020020831421400021440430c20081000002420c10410c104e0441021012051000c50c00810001050020020410422040020821410011400001840050070820470453810110070430420810c508100000c0810011890040810430010410020020400030000410810011000850041000020021030010110420820423800011490441400400810450810001420450c30830000021c20c10c10810821030000400000020030554400442801850040c20400840c10c10c05c10810020060401410800821460c00030021020052c70070440c20440c30010840400000430400022800801020c200208200000020140204204208104a0000801c20800000420420400031050042810052020000420000c30411013000c000400004208a1801431411040800040030020c20000821840400420c40420c01010020990030810800411020400051411010021440c50c20811092420ce0440c00810420450421871000033010c10400000c23410451041440014c11410000021010000860450080400801400030401c110010208100008000e0860400000812c10400020001860050450c00430830080422c510504004200b0850820c21810800030000021010410c40020020060840800810c00010820030081800451000431470420010010410c504238018010208400200410104310200000320000100204104210104008210508408004000404108004010700b0460001001832810000041070010c60830c21810410030030410410c010200b0000421413800810450820021020c30000420420000c014b24300b1021013000031010800c104404205004400004100204414208010500014400208b2040890800821800401030490021090000c01812040010430811040c32001400c10400431c11c00481021080c00021460410c50430031820860060410041050040820c314100004004210108a0400411c004204208118604e0020400c000b0011c00020020820040c00830c53c30c00461041480822040c028804100610a0000401030832c32430800c00c40420440030830440420400c20020800c40410010030800880841401011880020050440400470061820100800441c70c10400800440050410000030c00810050400011c20c008208108c2040400410c10030c52030820010c00421490011021020412c00c00010431420000c61072c20c204010110010110b2480800810010400430460402010070000c00420010001c40860800c30431400810400400840880000c60c60010050010800400012041400460441000021012820421030430410040890410420000050030430400c20800c00801000440850020440430440400821400410041c40000411480c00020450021c018000108104404008210018520114200010104608610100208108418b0000c10c200018e2010430020021031420420400430840410c20440c41c11451020c2046241043382005086 12288))
      (Nat.shiftLeft (Nat.add 0x0400802430020410010810410010840410050020400001810860800400c00450c108120004808018a0c10411050821400000020010c214300008d0000c50441c00400140c70420031010801030060400c91030010400442c014418104200304704004614010810300204110d0070830c21030020412030030010400401131820000050c30010001020400850c50070c210410104300000508b0010030030830020030420800420030010870400860050802c10410030011400000820420801010c00020c11ce00504008204104108024308500200414104010200008b00410414310108b0020027c31c40410800071811c21400421000450001401c00400801020001420400410c70010412c204000210404004118e0420850010020030060c11810010060810c100104110510b30218100d04200100108008a04218004408404110104314200c0402882040453c21c10080400010410c30410010c10c41410400440840050850880430030810c00021470801420c11021820c00420c80450020040470030021000410430c30420000082401450820000801801000021020000830c710f0023800470420c10800411421030440880000400021410c308008330104e10b3080030c40800040c714200108408005304004b04a00000404224200e1030811460c504210000110020014014400204008000200614308200004c1821011042060420030821c408a0020410402c204108000300200408004008214800208f0420010420410440000470c00420c608108204000110210000100708e0000821001450490410060820400ce0400033030060420c010200210b2090c500328a04304304118208f2841000400020810421821400040400c30400042040812440050c10000420800c004600a0c20410031400411012c510300108004508600200010100408d0000810060c00800400820000431000c04040020010830400c01010030002070430400c11c100308b0961000010011411011000000001010020070800020421020c10c10011832420800c30c600020104100518300b0450010800820412400400800000c10442030401062c20420801020830420031470c21c004514200500f0440461470020030800c21010040410800031810450000810c10441801830430460450420000040400430000480400c11021030451c31012c21011c00c100000400304024304004214c08404024008200000118104200400100a1002090401010010010430500000000010850050040460810c300300100b1c60830811000821400c20020c20801010010820001421c000100a0840841040c11020c20050c01010820030001c00890801081010031401820000c00040400042000030801030020940c00490440c30021cf1000050880000420030420440000020800821050c10c50c00050820430c20c40420410c20410400c200218b2800000c61851021420020440090011c31000c304004210a0000800c208a14e0870010820822c10830850010490040021851480412c61410840010c30420811800420000010430060452001421870800011420400020400c41040c108500000d04c0820030820021820430830020010c60410421852810840010400c100208010304805a1440001053450c00040400851011060820420040810830401400830830810440810010411000850420400000020c00011840810800830440810831410c51420c31010400400050450460800020030440002820000830410411810c008200404000020c0030420c404304c0020420040421431001001c700e0000870833020042850830000010c30030410000c518d0410010410423810420420010420c40000c108a0810801420011050420820030080060010451840c00800480451420060410c204200a0072820410430470450011810c11020460c10040061410410402400c10410c10100000400810410430410410050023411032443800000850430050022c00001040041020420440c80810400c00420020c20051440c200e0c11420c50000421020c00831400000800030400c20c208804b14400204110d0010820410020400420400400820020010802010011c00c20090ca0800c11410400410c2000
      (Nat.shiftLeft 0x04a0810452490010c00c01000820420040800841010400460010840010c40011c008028000404010200204700400d0c11810441410400000860071091091801820410010410410081c30830810030c418000204138110110008400a0800452800062010800810411892c11870000030c314408504404408004700008200400310100514008204100b0411040080c40c014108b0c11010400040410000441000870430c000008300004004a0490040020440000050840050430c21c00050800800420040050c30ce0830400011020040c710200014208008310200400e0060451010010400811c22410421800411040860c20010840400420001420850020c51420450c100118c0451050080000490860031000041410000420c20430c60411051010830030050412010020000842810430c600204208204104108304e1400010070010001c32810c50800030000420400820011c00d02000410800011011400012400c10050851010410400841421891010820010420020823000030020021452000410020c50440420c000104630a1010c20421800010020060000400c01420420422432450000480800400090820420c50800020010020410430401c10d100004100210100004004508b14110210214604208104810000211a0400cb0830010400050440000ca1400430c11080020800420c100008500200108a00000704410109008208100100100500200204308004314208204008414408200004008008200504100208118300210d0002030450c12d10c604b08200100610010c0820431020c33020410051010041010480020402021451c12070c80811000411460000840c10852000060020c208600414b10014104000004104004004208304200120124004200d0440c02030000050c00c00c904510020118008404400018014204710204200508b0811860023040420850400480400c90820c20400870030c00820892000021020000410050801800c00431420071000420410c00431011070800811820820031011800430812420000020413410812812c10400850420401401030421870c61400800031010c22c00420c41000020050010420050022820431090453c204c0841450011051410ce0c00820050010000010020c208104100214800204100000e0032020031040c20000810c10c00c00800821040c60411420030011470400010400830830430c520404328104b0c814a00300900310000200000418110400004408108214508220504404100008204120708408004e0022822c010208018108010a0050400090450011000040000c00810041000020030010420c10400410400020010050810c308c0440801c20033000801012421830020841c008008104010100320e1041020c00400001801430410c20010030010013c40420430020010451000c40401860441010441432810040800400021c708108104f14101000b0c00c00820420870850000020400030050440000830040801051020c00840410010800c10412452492870400452020450400410480000420832000030c410000400000d0010450020091c10421020012c114000a3000020010010801001450810010c40030080cb0420830821400000c00c10030020410440820830910851000403820400030c40020010070c10440c51030010422001060020400800810c10860041830c00430402451820820051040400c10051000011022010440420010810410440090420040c30000c00c30470000020000890820c10c428108100300200020004208e0410011420011401410cc1400020410052420c42420890070400010880490461040010840050c71030800810000000821000070400001450c20c10450460801802c53002040c00020800420470410800800080000442410400050441031010422430060c100008010200404e1800c52c21010c41422c22830020041011000420c10400c200000500008000410004400200214004700008408518104128414000e0801430012870c10810831010410411431440460420093071010422400042000c100300000204508504200604214200408004200000410b1001002080c00480430c23800c30401800000090801080010010c4081080042 12288)) 24576)) 49152)) 98304))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 0x1000001031000080c710a0800010c20001810821081820000400c210108000208400104200200004b0080420400431010410000c10810830000810410841402000841430841000830020010451000001060410010420000831010070c10821422050c104000024802514e20b1410890410810c00c210004e0000440070400810410401c00850021400800492440c51431010013840010010020400401432411420c30060432c30840080000801040831020800c91410800040450c20411c40812c30022470c00001820420420c400200200b0440050830c90c00440410010022821c00410400010000c00850850800c000300004408100404004408020100400410404e1800010401060400414c10021000030010801c62c01c50410820000810810420030430c204908000b04108b0020000070020441480000810400450c00021050070800130800450420060000041000c00020c22400850000451040c60000400050041410430051c11010040040063830c008a00210200408d0400450031021000c60810800050c30410400000490030830c10440480020c00440410422880000c20010822000401053010442400820010000c10042002c50430010800430c10410c21001020000431800421c00c50010411000021c000304404000100300018200500400f3013020022420001415400420870440850c11040810440010010031010800430571001051050020411420400800800482870420000801c30091000820442c004208510000004000c18100110108010a00104a0c02c51000420000800c83860820061410020401830020401401000c10010010000830c20090052001000010441c00011001860810821040421410010ca0410810060050840800850010800c40450470841410c204114500004408018404204004200000318224c0400010011820020050405020c300a1010420410c204500000308b00308204b0c00830041424010c11040850410032412000832000400424010000440c00401810c00c40800c01052040451060840020d30402022030810000c00030002020020000420030040020c10011d408210400404030010200010a0450c30410440400410431430800c10040410c52850041420401c201108b1450050412020820c10040410801c20cb0c000005200a1400800410830c70000440c30421010800c10820020010410470430c10020030c01820420460450820c40870410880c33c61090080000c21c404008000214114300704000500310104d0c10400020050420c00010801882450010c004c2010000490c50820c30820041882051510c014708000100904a04104314e0400030010c20410030c30820801800440020020c20c11020420030411820c40000050800c01010430820010040c21040400880800020010401021050001411000050030020040c01450c104004008008008100314408104014318104200100404404104a0002420801030010022cd0420001021010420492c32400010470c408308208100000105f00309108900210010d00004804004118208000508110c00404224004a0040021050401420410420420000000801450070020430410010c00832420420430c20050850810010c70050022011430c00410050401810051400c00010001050061441850ca0400c020304314108800200100004208408708000014a0c004204e0052021010490400400020821020821c50080800802811450880450c20840410041040460410c00830040022420c60850810440030060000812020830410421411400400410c90000800440420800430c20c30060030000420810c110210504110a0401420400ce14404218000d0c404a1060080c11021c50010060400820410800c308308200104608104404f2020020420c400108204500800008404004204420604d0080430420000020000820070000450c21461000030081810440c00011410c210104204000000704004404100004104a00300900100408330100008310200004208514a1000452440011000020860430411c010400204308404004010d1400420850800850402010100912821401440850410810c01810041c304104120100508304c084044100042003042002
      (Nat.shiftLeft 0xa490430c30441030410430c50440403c10c70051420400c200404e0c40030000830400000050830410820c00420820001910050802010800001100c008500d0800840420800810440030c504220505104008910014108208108000200e0020001000800420840021000441c43440881410431431410c71c310100010408500000a0440041021810010840850080c20431020410020830810023861000c504110010304530118b08214010104200d3020820411020000400420061460430c62800440400810040070400c404038500804504b0040000400460821840421000820862840831811420441c110514308008104000400004000104304208118008218d0401000021040c10030000822830841c20020410800c404300204708018000f0020000c210104200b0800c01400c51020850042c10422c11460010800c20850020411010400c50860c11000801c20051821801000050800050410002030001001010432020820820890020020c12000840870420440400450020440c00020c214205a1400060410400451c03401480430861443011400041020020030421821000c108a0400484440820c00822c20411401430400020c01880001030030871c30011020400800c10c30450431400c00c00c10020010000060430000810800000020800c20450410030401010c00420010020092050801020480c40480c104300010304004808614234e1c11411010440010400400820020820011041020020c00410840ce0480010010c21811041410000061020051010401c30c808314000408004304604204100018110508600200f00200018700d0421070820810430490092040033820410810800000010c30000401020821c40010070820431c20440800800880850851410c40020420c30860820800400871030080480000c514208104200304408e0460000440c00020852422020010000000840811040800050091022412800090060440c40470040000430c11000081000000403830001050411011030410440051c50462810030010042410010000010000440410000010412400070400440c00430020402071040430010020810420c52841000810440400001c10c01830050400060010841400031000020410080410c60861011810c50410041061010c60830c90400080411401000060020000440011431c70440470840410420810020020820830820020800404c30020400410030430001051003450841040010082400020050000c00803820c70060422c11400061470050c11401030c000200208404200108018104408108414500100400204500a0420000020c30021400010090c30010831010870c60000402800420c61d12851480400400030410021460041410010c000404a0461831850c10050020850401421000c02030810c40430411040070c00020c00800020c10010c71c02840c004004104e0c70030810000c00480810800030810432c10c10840c51470840c410004100200100100110204810020d0831830c20c20c21810060010820421810011830010420810000010800400810010010020010820410810c004c0c21411440c61840401c32c70841010871130050140040800810051051c90830011010010c00801800040000842404450c50000000820430c11800c10c40820830020c80870410441820460810410060420400000800020420011400811020432c20c80c31070010810041071020c00400810c80050000c004014000a2420030460011421040030480440000410c10002412421051001040400050050001000002400430000452000080800010400c10020451190410481421c10010030020030011031020021001840c60080c21430010020440440020c10c20800d700000000404408404328600104008308d0860041830ce0420c11001000050403c01001800410c104024020608300104008204304004208108010200000000904000404108004208514004100000208210110014000b0000401830001461020410850020020c12460010421430c404314304004204410400108228010314100304004504504110004528000000110004138100500218104a0020c00030440001000850c01030123001020c50000001c4040 12288))
      (Nat.shiftLeft (Nat.add 0x0001430800011040070090000810401432070020430801810020810000440820420830841001851000c01801c00050011412410420400010020840880420820010430400470820402000003060051000811070421021800820000050010810000811822823000830420020412040030c50000451050400400000441000810450000400c11810430410420c23d114304200300014300710008410104700108120200a04024600410c38608714500300004b04000200a1403c20800c90030430811410020000020020401022c00440c008114100908104004100000204004500204c2020400800834031420850070400c21451062820001040c60000400820040410410400880c00040591440c10050c60410420c120b1400010410001000001c808010010a10308200a00700b0070060800420000470840002011c300b0c21470402000c60021050410401021010000000440050000510401020420840c00440400000020401080001440400801400810011021401c00410410000032c04410060811850c20421460400040430c10021090810000000420400c20840811021c104100700300200114e0000440020410020851430800850000030400020421080800841c108438500200208104200000a04204409d0440020800020410c31080071050c30420010010090cb0820070c50410c00821011c40021011400411810841050451001080401010810820060460401400001800430440050001010081c20480c50810830021c400008114000008e0c60450420800000800430480820800000050491000c00000820030000810820411041870000070c20032852010c20010821011831030410020c11440c01080020c20800880451410450042c02030040020041000041400040530460400000410491010402070030822430012420400800010c100e0810c20460400410410c10430810800cc14a2020451030800011011410010c20010431070810020081000020c70030010000820c00030c414618e0031010000000050400410410010051440021090c50001020870811850c00400c11070c33810020440000000422040050830820032440410c400204110004200500004010110124014508600204210008008000204118708600100014100230708d0800430040400400400070010c31070000471461421440441032070440850040020450800800022810140830800020060000000412840410000800442821000410020c504c0410030420010420010000010410800400400c40420000c40420c108014004c18110300100310208400e00c0000820020400c10c50dc1005410010c20440050c304404200500508108514504308114004904108400308110410d0000830010400050810020410810000c914b0830410420010030400800420840000c10c104200944d08408b10000400900510204008200100018610810a00104a0810020430413010441400080050831900420000800010030410040420020c100710200280204114c2021010051000021010801061400010c80430c10c70890c10070000c104008100600010504404308110004000308a0410850050420410420050000420423011040c10400010010c204a0421001020c404318004400004000310300304230410000e08708000004308200408004604908114a1411410c100304114408908f0511420831430620032022030800c10030c20c60ca04108100100208004104004b0411002000093420020010810000810030c10000800420c11040040c70400071810c40420810460c00420070010000083411870810c60c100100200d3035c004900000200110100310000500120508e1020410400431020000810170000010420050410020440410801011800400c10820010811810410cc0050c11002c20001400c10000420c40841021020010011410c22001401020c400204200601a1020400410140801050430020c40863042801c400704e0050010005c11c60c11001c32000410402020420036000400c10851001c10c004100114500308100508408100604600004024a04038104c14114210b1400440441400000401c000e1040c00000810400070cc1840010820800010410000800451810c10c0
      (Nat.shiftLeft 0x0000000820410020011400811c100410d0c008014104100004404820110e0000430c00810421400010440440c31410c50000450030010030000c10472010c10051050030c00010800830040010011000430030810000430420c20850800401890011830460800410860c40031c104100010208214014b0450010430012810451061061cb0801001010810030840050000050c10040840050c70c10012040010821041420420071021000000420c20400472030030c310518104204600114934928000e0010800440cb2821432000c00c500010024100114000710e0c70c01070441001401c50890400820000c00400001010000800020030020c41031c10811c20020832420020840441c20850010c01010050430850010820c50c40400c50c10c10880020810c20421012871cb08100010204408300204414204204700008100024410000518214c1023c11062401020440000c10470040811010400c30410010001441030c21800830021401421040000000080040840880810030090413000820000800020c00020830071840c20800010011400410000c00050010420000023800070820011010000450002410c110b10100000c04200014314554214108604500300400408408a0440422040c30421001420810000430810c100104408c0840800450440420420800400c104108b3820830440420020420850431001821c12c30060010421060820412410810c00000820421850060010460030810450c00450050c300400204104104e0060411c11401400452c304a1000020410030842c00850011830441c00000041460010820813031060810410021401020410002c20400800810030c00c00010800c10020000c408b04018300508310409408100008018018504800010010208004000108010500108004200030404704304b0410020002020000402840421844005c500010404210010420500200908218014200e0460410830061800410c10800420821402800c10c104000208008508204208a10000204014a0c42002410810010400420440c60462010020c11c218318204d0852411430c10421440430020020430c40030830052020050c600d0c80430080801440000410001010820090c10c21841001821411030030450c00862000460400400410400870840c00800801010440840800030860171420401410c10010040081010001070011c00440030830000840820000820010031030045020c20c21c01c304400218314004000000700500000314800108300509c00300304400110304120300204204018508204210200d1010821020010c004000300208020024008504408e0cf0cc0c30010090c00400040c10c10800020800460810021400451400401400020451ca0040c21010c11831c100004c10208b0060450091810c00400050011000001010810420c20400440c41400893410c02c60c40801420410430430420400010001440000010050402841120401430411070400020861ca0050c00020020431800480800011081010050000c604100000300404108010208438018204114204004400404008410008a0000010070450c00413030021053c220010304304418100b0c104030500108210500218308100104b0030400020c00110471002022022440000420810881800430411440050400821800420470020400c00000c30431800820020080810401810033400c70c31850020c40080050000010080420410410401810490110040c40c004300c1420420440420400430400440c72c20c404000104504204024310000210210d0800410000011000010050da10c1030092422c104004104004008800204108110108408e0021c20451000030830820c004b2001830010412450c30c308008308018304e0841421100410400401820430c00410430011410001040441030510010870050030c00020030c10832c01820421400811440010480400c524004104508000e4441442010c40830422800c40403400041040830c40420810432010401000852470010000860000800030820410460462020020820cc0c4003084003040004100042001000100042081044084001002000041044011046001041082040001100000041080002084080340 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x00100304b2420c504508a1030421820010013c12821420021000800030c10c80000c114434610300034100214304104018100508008410018014c08404210204310004118004a0400810890040871440080400420001421020800410401040840820011000c10400c400100205100204500108a0420430571462030440c400004208008234214114008e24000210b2c028104008c0400800030030430c21c108104b0c40430810810090801c00030040c11000030050000410810410c21051850420c108110504408000e1031c00830012041040860000c10830010090050821071001800421002050840000810011011000c02010410410c41040c208100414d2040c108000110204004004700200214404810004304c0401c704000304b0810411020400441030400420032c130034000034200010100100414a0400c00020000410052010030820000c100b04004400e0040400460030400c51060810c21401472050442800802800c40860870870820031801000010473490010c20040050010c11440090810420800830431050410020c11420520c504b0400010130c91851050031440410c30020030032c30410511c10000c00000800010040800440021c51400c104100014c0c50000050c70002800c008300008118004a0c20040440400421040c71020000020c12c20011420801810000050c404304800408108000204101300014104004000010100b0c00800400040c10400010820800430861480800020052040c008108458b00100810400c2840c11423811020000040410000411042410030020c40411820010000411010041010810010c00c30430440422460010410c31410410430000820000400400000820470410070c50420000011000400430440031800020060022c30400844020c20400030420800001481010401c71010001010053c20820c00820000010011811c00c42890012020001020400030420010410080010001050cb0430484400010410000401451c02010420c228008b08610300404010318400204b0051860400400020040c11c00031060811430c104004500208000308100420d0800402830812000c02820440000100400800450c60010000011020400810820c31810811002030d30820841c008a1c60c900028300108200300a08104120004d0010400c110114100408000500e0033870020460000ca0400800c010108e0810022820410010020800420410000c20c30461044030010c00830400020ca0001010c30020002000810820020c01810000430070810810c204e0420c00800421450c10c00010c400414800a04100108200008a4400880c81000c81850410480420020030410000c11c10410010031800820440010c31070c50801c80000c20810001810c00841020830420860030020ce00104304508600204008218a0c20812c40c300418a0ca14308101708004b1803830c30810430410020810c20010410441430070800820001800400420c008304000000214300700c1010030030c10410080001033c00410860020010c61420000450c60420820842c424318028014314500004a0020010410000432800440050821420c01001c40c10c028f0010022020821420030020490815400020820840410c008608400100304d00500204005d0401410800841433050431002420420c00010000810000421400c00820010410420410410c00010030480000401c90c100010100304a0c618100010c1400020002430840020c20464031041000010422c10401410010090051851431400802011010040c61c41020411c40440030031410c30000c40042002010400c31822020021420050011410400420810830410020c20820810462c01030000811840000420401040001800040c11400020421010c00880000830010400c10c41070800050001402000810800400020800011052001050421040430810000000490012c000b1400092420002040040800010411012020010021432450080040444400c10432011430010c00050061430830060831110450405c41040420800010000400471423820900820400c104004420504200d1010c404004200414a007083080104042000087002104004084102045080106081002
      (Nat.shiftLeft 0x1030881570001010420431020450c104000000200114004400100b04010104628238000000138008808414208604000324418c2010450840022810410820851020c10820020470010450401070810450441460812c01001c50021400810460800860030401810000040000041c20c11830850880010040410830c20001800480c500e0801c40050020430400c80450811030871051000031800c40810840c10011050c10011010000020011012431050410030020843800c30050ca1c32000c12810411010c60041020820c500004108608814100d0000820400800410420440400420022cb04200108100010200528000220110210210100208108100114214200600a0800411800010170000800c60810430c80c30010821020000031431040410400c504100014e0431c10820030830430841c404414404104200000108c2060070c60020800430c10412040c00020020c10041000000001c00050040030040040440020850430010030430821c00000880840ca00c0cb0451010410800800020400060050430012002c000514504104300108104000200110114108320600405d0010400c30841041020401010040020402051050001010400420c408004410304204710000200004a04218100610008100114808104304100b0410400460010010011030021450433c01411870400060442842801400020801050021420030020800440021051010030032040c31032c10000010020410440840010051420060000810421010410411020440431401050000811020430001811010800c41820000410040000010030080410451c000410b0801010c834500504008200d0001431020400800400011830051020c11010020010411401010c20432050420c41000401000c30444c10453830c41430820c20800821450440002040800001010810c30830840430842000c004108700500804104010504000e0c20c30011c10010401400890c50801051400441420820020410010510400810c608c0c104210104000400204004318114700400224104d0401840421050c10080430030051000400440c00820020030060410c10840020010011020801020010430012400050022810801c41c20c11400410033420440830420021000040030000841840401011040840420080031441013830c11810c00021031811441020c20030490072040060041401000010420110000011400050440401861810c00410030050060040c428004408000b1810400800440800051002800c008b10a0052c100808324d40008400108004204704004c0c00cd10108200000100308204010108b10000200108308014004508a00300000301000038200100208204018110f0010410420000002851420010c80410843410041420030070800410000c000200020010400310408b00518508b0810800030011030530420800c00000420820000c20c40420c01c30000811060410812011840060060c10400050060c00451000820400810000010422411410880c000108a1820801000c34422440000410410410c104e1870831051001820010001c11830c60000420400830c11400830410412800820050410c30010412001020420c008238900100604008008100d0110060430481021c51000810c50010041430c20c210500000a0c20430050430c008108200a0000080410830010461c108210100004008408204200704004308420308204204018200514a0020020401840411031401050c40c21021810020800810420001030810410410410c02450800001840c100104404104004108410218000a0010c14082010820c00801001000030c61850870051410400421081000410083000490400041010430470420011460440020801400020010460010c15853000040421400840891c80400403c000360000118a0801881020c20c40411010000010001010050000001410c20410030011020820040020440421400440422050050010061020412002000c10040800c00010c000108404b0840c018c0800822400810010811000410840860430800411010400440c100d0401000c60c120100200000000b0010c008408004714210100500008110408600204a101005045081002004001001140100 12288))
      (Nat.shiftLeft (Nat.add 0x0401452c40440810020810091040c40800030c10000022000020800421870030830410800c50461020850400890c10042c604108110204200008404100000c0430440c30c308e38000108104400208200100304234000a0800060041090000021480401000091400c208010104d1040440440c60452010030800850400050401080020050040010440000020070090400400001001400410440c10c814004214000700408004400108a0830861030470031843430c30021c42020820030030412800450820c10421460c33400441c01050810840042c50400400c13890000c81823500870800000020050080400801030890820402440c30040420801421401c42890410050450401030010810c008500200000a0030020830c40040c11840001000c30410c01090851c11000cc08710300a09118028c00008100300a01100020e2881403431001010000010410c20074420440c30430c40811041061410010c20470060811c60810010800c100000c0000010431420c10430051810010c00c30042801460840800070400810820c438008010a0080800840420401c90c10402040400000810080420830800c10051010461880430040040400010030420001d01030010800411060c10c80c90040000c404100208110120410010a0c110004d00004204e0430000450070020850c310008d0400c208008104208528004808300810408414104300d1c10450820401052810040021c300414818228108300708218000408014120304104c0840000c40000020080080001401400440021013450800820021011410402080011880041c10811c00040000c02c00451030000c30400020421021030000820820c00020471400410c20040c004800c0042020030050430410400c41080001053811801020410830033481013820c10012000020400c008204014200110508000104204304100910108000b0401011050420040010800830030000850430041400820c10430c204200500b0060c10030821020010402440420820c10430030c82850000030810c40010000413801011800420450000010400400c60010021850c40400040030410010c308200010700a0430000061800011080020c81d30870001080031421020012c008500308200008704004c08000b0c11051460c00400890010810020c60470804c22000881810010810410010020c400410400d0c700a0c20432800ce1c00011400031820c10020c10090410070800c314000400200108200300000300b10108604400408b10818724004404100210228004114508005c0401010480000840050400061420443c710c08b1010870800010c50443040860430041000030480461800c204508600010e0400431021021011441840430460440c20810820400880c320000d04010300400110000200304324114200004104200108004100a04404410510000e2040031000800010800820420c01050400c60002010030c10080810400440c110c0030432450020c11020821000000400040000421012c01020410800011040020450011000410800420001450c22430050050020420430040000c20091010010c51410c01860411813410c60050000c31821870830460c00410011450440031000021010401400cd0820062020001c70000470030c21001411040c100108500238800704500004000204020b1020810400412000410c40402c00c10c40cb00404200004418004301c0420030421c20001570420840041030440040871450442821000c809120b0800030460c20c50050410401091040432872c52010490020c50010070c30011091000401c10400400020000012c10800431060850421c100808208138004100b2c20840c10061810011c20030000470c210410100008308508504000c0410ce0024001c30812040822000030411820401c41021010010040410c008104308508000e0012c104b0030011130410010c40044000441c404104204304414008e3400040510002000800c50000490420c11060850001420812810020c438100008a04400100010105100a0c100b0c10000020800030870000820030010c30030000420050420c500004008410508308100e0460410c338a0400c2004002047000104
      (Nat.shiftLeft 0x2440020001c70482c01030c20000020000400420830c408034304408104000500110404300414108e0000010400000850000c008000404100108f1811430020030811050063800040430c00421810820020c30040400060460840401000811821c01001011020470c014104228600304100a1040c20c308100214024d0810002460c200014000d1c41020411811030460c010b10300300304210e2000410420401820050840001000410020420800050000c22c100008500b0000051452811000810811030440420c00c700908120600428a08200014104700008318200008008e00308510d10110b0812840460860400861491800051810800531840c10400022c30810831050050450020050c00400800410811020820000031020801440c31480800421c30c20050420011082000040c708438000004200418200034300000e08104000304e0810800400020000430430811c21021c00c41c00c30400c01c11020040400010c21410010011030020420000820830c01440010c00c61920020000c00000c90812430410470040030c11800052400470000000c304a0030840c10400431000020830811430410011000800800080c20440400081430011840c514118001014200300004508000004100200218608314838404904c1400c00400850480c42411490400421c12080830021090c44c00060070800440490820020032412c11110030420400060011023451c600418000c0810c614028210010410010014e0c10c40010031070001810000010c50002431c100218508104504008e2011000480851030801841440820801000040010c104104200208c0000800860841000443401050000400000440450410c02420030880401010010402070820010440400001440890c20410430020c01010050430020420060810000820ca0050030401010020010402c500804310104104108008b08008404700220208004608004800411d0010811020460c514104204204508110300a0000420c60c01880421c000500210100928200b0c00830060800420403440850450400000c60431070000811041450c00cc28300008008114210828008044108b0050401870410420810420810020c504004110000100008208f0820030010040800883510050040860030cb0c21020490001030820820020000050450851c80420800001431430450860040020000c10431800010050820020413c00cb10000408b0011810030030000c11c614e00c1851010080011c10810c01810000040010410840840c20ca04024408700a00508100414600008000018800a04004208244000a0c21000011c12801070000440c30400021010800080833410401020490420c00430470401400030000811c110210204100608110e04110000308c1070ca0410000c30450071401430030000810001c00402c60000020013430050450470820c10421800000800cd0c01c40840010040460400050000030041c10840000811c00060000c10012020804410800011451061420421400480432440402020050401480060420420020c00000420431480010c00850000040820440010c20810450000420052070840c00430400050000441000890841020810040c31000800010800040441420010401420020400400041010800050800411830063810c72810c000200714005300000b02210014100214000100008200508300500218000a0400c500120d0080400010000000420020000410030c50050050c40800420820c80020063820400421402000820c100210000904210500004620000320110004018014110110d2c208004e04210d0c10400441010400000041830821400000810420010420830c604d0cb0010801010400410001c204618508300b0000022010010811050860810400855c21080400410820000cb08000214114100400510414e0812c10050810430030030031810c00c51030800400020400460040480810c70020400c31810c208008e0840000831811820402010012080821c31c30800400410450400050000411040030000421471000020010040800081c00c10850840830c50021c30800841400411110410430881013012051010020c00440000441050820c3007040048000 12288)) 24576)) 49152))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 0x0c51402801041810400000c248704120000000200000104204000204000401608110304000204114200500a0c51040050c100b0402810401812010850840030860011881841420110c00000810400c20000482861421021011c00061401440c31440c10c010204100708014200d0c20400410090801c208208400014205f00500004404e1c300408e0400010c008100b00a10014108d00104100100310300a0001040800490050000000030170000c10041800020000c10400c30020c200010110d0410400412000000870822411c20080430020011030820001c30410c90800850810c21000c118008214604510004c08004a0ca00100c1812c118004210310000404c00214200100a2010010010410831050470c208008004200110500000604200210404000404b0430440410c00000830000c114100008010a0020480840040430870010c004b0030000000800030080800450010400880021431820c104204700620200110010300100208404100a08a0070461431011010071400091c000008004700a0030430c000110204a10304114214008268100100b14c0800050420000031400c808100000108b2091d10c50440c10010040400c30030470010450413480800860c21c00001850800c00440810810020001010400440400401410032061c30011840000410030810030410000070030082010442470810000871031c20c70820400010c71810820c80c50c00850000020421002000030c00000840410840811c30820400480c00410c50080410421012c00d50c308214f0021030401c20030410021050820030012801421010050c008a04008010408300008010200404108108404000d00314508000204b0011060000871420420c30020400802050000820010060011811020020001492001420840000020c208408308014004000004404c0010420451000cb2400851040082010070410410040410c60480000450400400440060000c104204000500b0c200208100210100d0c10050050411812000440470000010482031800481030450421000010470c30c30050010c10c40c10820400800c00830000050020c400610b0440010020430010010890c004004708014008204200404524004008908500100404204002504308208100108004208404000100108200a00108b04110210a08104104420210900300100008000b0011c00801000890010010400020011c100118004008004514410500000904d0430830420001042010800000910010c610e1850800410001c40810c00411822440040050c02c43800c11401010831830010400830c40042401451c80c01020000c90410801c20820421430400010410000061000470030410c43450030000490020010430c90050411c01030c20010000410430c21440800410433420010800c20820450440481062430840c10050c228800100a10d0400070020c30000010430010000410070000000410811012410440810400010400020030c30450c00004c10831010110400c62c50c004000108400404008200a0410830000071460800840050420860011400820000410801040440050001450c40c30801820400800cd08c38408504304220110504b0400840430020010400071c90042411080c11010420402010040c10050c50c00440c00410c408904600600300100014610000004108b0001000430020042060430030420011c500124d1c000008a0050840c40010400081c00820020421410011422880000c40000401c40c210100204a1822012031040c50800420080470040401030060c00450030c10442420000420410851040410c10400400420081431410880050810420010420c200104210504504008208204000400e0001420c40001830800400400000030030820815031050401041410000440854400c00020400c00430c00040021800400410400010810810000040000800060040420400031450010440493c10c21030041410c508024400008100018a0061c00800c31031450021400490801040070820001010c300300a1401810c110d0810020c200204408104004a04200700114e00910600210000200100100118204600000008304408b1020001020400010420c42830400412820c4
      (Nat.shiftLeft 0x1101410000040420820800911003021030020461050401020830020050051430820c100d1420810400410020422800802c10050040c02410011400442020c01c10870400010401010020081800820431c700b7400040c50870410800400010080010080000441800440800890822440820420040812c200100004038000320800a08000400534304000608614900300068c0000020820c40800800c00420030000430011020480821c21800c50040401000020422c40420c20400850404c11810c42430060400420140000440d40020441820430401810060030442801031472401020c000a0880060090020052011c210008010130600204404204304000e0801000470001401430030010402870822000410071010401c40c20000040800410001470401010410833030002000000420840c80850800843820030c30880060501830041000421011040481c308218714100d1000010c00800c008000d1840000410c70420801410850010410000060010450c008018000b0c530a0401801002031500420020830450400440000011c00c70c41c00841000050410800c10090c01020042000020401000421880c80093421c00010030430030050c01c40010c50010001050c00441c42800422c50820c008b0050841048441810420c80c10420070c22010030030800421800022000430c000620104400408004208c0000413420430850000c22040060411430000400c70000000010801c00011040050830800010000412401c014718519010c3420441032060810020020472402020450440c01402000440831c00010450811060033c10040820400020820430c410b0020000000c12031410830820c00800c408300a0c314a1010411400c208d08300a1000080420cb0850400881450410010001400400c700400a0410c00022052030c30000080820800000031c308114014004010508300108000204a0400440820431020810c60400081020470401010070400810411c00030000c01820c608408000100c0010430020010800841030840452c008204024210a1010040c02450141011060801821430460c20810460400400050841030000433080020011c10410010c00021ce1c10460070401410ce0420c214b0400410410800c26010000400050020023c40042042000030010c00030021841821450010020c10020070000410831400010400c100008408104404320428100100300e1c00410401810660851830041020023800c30853c104910004104e1400012480450c80040090451000830450010441c00410000001010c00820071020041021420400020050010930800442c00c00010420051430891030040420000800890c30040450801550411c300400610218334600104004d0811880a61000401c32411010c604738004c0400c20020840441c20860c11070000420800800010020010c70440000c500004608a04300100a10a0020003440000010030820820d00041460021450000000020030c10440c60450420020010410810801c01080020001080080001400c00461400c00010570430820000c018100218014000104400a0800c10802430020000c41430070030030040c10800010880070410930070400440c804400308500010200108004208f0022000000820000490430c01c31830441000c414008a0832840021031c70c30830440820050800621c300118104008310214a2431822861030402c00011080020821051020410c20030420480860420020021480050c30400030040410050020413000010811030400822400040830840040001c40860000c00c70051010c20422410001c11050c00021080001052c200210108200008110004238104e2060c10c20420c30c20820090812803890830440811440812020020800821040410420000031411450010000430020001051080021400010851810000800030c70010020410860c20410000050800400010000000440000060c30400c000204230018704008200100008604b1c20820040830400020440420400853400040442010ce2402010450821480800040030c10890840001030c40410020030c50430800440001820090010110810400811450433400010410080c010000c1020c1284 12288))
      (Nat.shiftLeft (Nat.add 0x1000c30820000000010050881430020c21802830810c000104254010a0c30402400030010401010c70000c50411450440c20841010451020030c10403420472840010440012001440410040011010871c00820830400800440000400400880020000800461470400422040850010022840002000830460051002c40430441830400520440061c11c00010c31c100304400201d0020010400481040c204004104408108124c0410440420c20c20400830470c000a1812c60450000030020430010800422c41011001000480030c00850010080011cb00404504000304308308208608104404204204814a0820400411000850840840030800423830420420400c20000c20c40840400c00040010021000830821020410490001040010001c024008224400a0410c10010800012001041010c00850421830430000450850c10400010050881000850803840000430434c300c04304074000200000a0020c500110014404e0400c10000880410040090410004c21010070040430c20860050440410cb0000820010420830421002410c60440050010891c40000851000820800c10011c50450440400400c50840831020450c20c108120300404400414200b0c00800c004f1050840410420800c004100d0011001820401470080c73001c90820440020010880c50010c20030810810c000414400d2400090030470040c90ce08000b04200908300328108a0800010820400430021000000c10000000c50840440090020c00031060001c100a0000c01c91000810c51880020800410010c014004604004418b0c20400410030410070010411430061c30013803420020000030081400400020020c21040420c20420c00810c10060020c31000c014414204c1010070031c10810010090831000021000030081000c00c200208304108208310b08008a0c700210314010108d0c000414410304a0c10c32820c60040c008d0840001400030c00020831c80040430810092401c500208208104a0800010410450430c00c00420050461000430830830020850440040490850820020010400c10c214804210128204d0000010020012030c00040010400850021011800041800000000c50821010c11001c30050030440420001420c008114100110000100b0840050c50000010450010c10c50800400400c43401420411401020820831420822840040801020440c00810870040100c00c120018514001208308408204100018304008a1c01850010020420041000c204400c0802410450441801040020400080120450800420062890051002c10021820050c400504000620300004504008304210108a0841400000010820410020000490830c21c31820431410c50c40810040032c10030010480400002420420403832400040410430c62440430010020820042020c00010410421450c30411400c404000004000004914300800020008b0443c31010830010111400420041441c24c000304504508700f0010800431073440080001001031c30420810010430070000420c60850810800430060411830430060850030041c20801465c20030020010040010411053410020020070420c10430881c20410820040010002000000050833801410040051040822813420811800411400010071070020000440050850040850051c80840471040400420820800880040c00c10801000c60c50820460040880c12802080400c00a60410830010841010000a000c0820510821c21041c41800880400800420400021830011c80080000040010c10c00410000820411820830c20802080800000040810820480c508028104100108e1490030411030000c60810000431430000850010410800091430c12c420000128004114700000004f0862460040010c00001c00010400851400400880810060000043820430420070030080440810810400430420001040811000450010020430830400051410000021410401000c00020801000c10801c50400040801040040410400c60460453410c104300b08204a0421020440031440c10430021400070410420410011400030c20440000411451850040400070020802410433001830800010440000000420030020c1000000000082282000000040001102
      (Nat.shiftLeft 0x0c004008100000500000d0001003841011030020020450c01001c100204e0010050040c00031041000c00010010c400118200008310010d1c00001c324a04404410108218314200200000404104e10418108a0412c20430030000820001040800020800031850420830c60011011040020c20c01401460c40410420c20432ce0c4041082a410801411030400420430810000030840c30430000410c258114100400200b0c12c11451081060010010020402011c20030032001010811001020420543430090000011010c620b0020001004410050450040030c00c204204008e1c01860090491012481c10460810011020c000208028000418128918000000a2011010c11400420010420420811c208114208000008500800000218240300c0010c11450402c40021040001c40400c20010010c10043871c40000c10420c008a0410020000c41002820c52830000420410c90481c00821033c00400030000410000012c10001420000c00420421810420021030c234e0881030801800401400011c32800810410800041861811001430820410400010000400010c20c10c01040430811020021820c210100d0d60460001010460800020c00841000000440800410410000001071450c70430420440c11010410410820020802040000411000c11001040800410400c00400000c31841c30020810011000021c708100304008108010a00010124014304204000714000218b0020400870860c208104000908100108108c08400204204100008209408400008004108204300010a0481030840010c30000400840010800020000430410021801060000020400011810800000001841801431d00412040471410410010001430011010441470400000041c000200000200210104100100e0c00c40470411820080c00810830840010021010090c00400040440010850410030090530010801800020810400443400c20411000000000050841021020861040400840010420c41000420c11030400801c10c21020010420450010020000470850410c11400000400010830422810440400ce1030841010050820010021400800420800000011000000400820400020840400830c20400c70020451070000470840820820020851851820810c10c108300a0c10400480400002010000420c20431c12051421883810020400402c00420410410831000420c108104100200200104008030100c04d0410410830020010430030400400820011020460c72000080050010451011c208000100134300128318800108118c14100410504008200004900c0011050020410420800050040480420000060cb0400420400010410970440c00000440410020000010841010000850011000c20420420010c304110504300010400204410334108108810200100104004100000300100400420200204508e08400200400014520d0580c400118104104200028700204100014808100038115308004028a04008a1470800c70c708001100b1010820420410020040432800021000c014104900300110100110504110208008b0433080000861c400204000500108404210200408118408004110010008210108104a04008104600420400200700100300114110104b04014508200108500408000104d1800001810001860820820c00012c80820050020840440460060811890400040870440800c31440400000800000000410032410c00822800c20c20810020410400050c230904204110b0840001051401052011011c10012410c008308a0432000411400060401850591c20000000001c41070440001441c70040820001000c104304308000104c1030c200004320400120100918b0030020860000010460071052030810020420420050010400405c600328518010804108a08500310a0800802440450080c048204100520100908100000500001600300804400610714701810100a0490011030011000020cb1c404a10e0000420000001c104300904a0820001020020860430022823410420411810cd1490400401010000090c01400020820020040410022c40020400411030020401030410050040000021441c00010000420840c00840064080420840440822440811030030010020c01400c2007 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x0820030c40410030450c618114004725804e0041011830820440400431040830c01050002820070010400000011070802c10000810450850c700100a0080810410420410000450400c71430810410410c004318d08a0040451010000820010000411c000e0810030010000422c14c30840071040450401900420820050c000810804008214404900c0850c00830c00400440080830411011001061010411820801c400808314104504500784100210210c00404314d1c40401454440020410490800431412820c30430010801040401c00042090410040443400030c22c80800410420914001831810000010851401c20400020800010092440410012070c404008b0401020010020c020d0400010000010412450471c01000c60420010c51c00040421030440030441401010c21cb0001001000850070840820c50022000411440841440411030080030400041450010410020020010800830020800420410410110c30410cc0072830040401040001470c50811040410010850440840450000820000420400092420800402c60010c20880051002051410421044060800440810840421021001c40801030020410c20841850c71010050431400400c00410800400020450400420c700308218104204018210104010100108404b0011803c30420420800440000821400091020091430460850010400820421c00010010850480820050420430051420400410011400c40420800010c10401410016041800c000004304400600b0800810011c108b0010460010820c10470020820c10011421430441c70020c00020430000c00831012c00060050001010400010c13400020000070000000c24031810040401440001431c000210404114108104408200310a0051440000c108104106008000400c0c104010b1c400200104408508b0400800000c10030400401001811420801c504300304c0020810040000020000000001070000850001002070420400460010030440c01430400401c21ce00424c1c10870040821820c308010204024714100004710d0480421021022810000012030812000031c70000830000821850000400440041401040071830040801090010410411810c51411000030c20420420020830c200900100008318118108408220a0c20800050040050420890440000000401c00431401030410450c00041c20480020800041000410931c008108304b1040c300100008304224020400008104508300008a0822880410010401410401010020c01800442c00420010010130090040830480000821c50c20441c50060400401401401070c208a00004504a0010030850c20000820841420030410411420450430810020802c600310218100314b34604004e0000432cd0ca0480040460450811003010014c600200000d0c62c32000440081801840400430400080481460400401831c104e00100100100204014100104604000200f0c10420421421c31040810470801421040840000011041c01840420411831c504004004004d2cb0410401060010831010430400821000410021400050000800810020800810c00020820090861020420040010c00c51822852011401d00c60430440000820020c508300304004b0020c200c0810430420830401800801c204404208418d1c10821c104100008109f0400860021471000c80060000000020030411431070c11000090081002810440001850800450c00400030800050420420020450c11400810470c10011000000040422080411040421030c00010000010012400451840010800411040421c10820080831810410012000810410450470041010d30431044c00c004208718800114004104304200504204a00224204410120600228400310000000104500208110104208108200104104404200008200008000418000118104410010200a00000910100000004000234204408214300700200100300300020520510218b0420810c80042c01430030410020000820040840820170c00002040850000400400011021000030800032900c20420020040854410020011000070421420000010021c30030020412800800010c11000851010010032c21020c10830830051410450820020420040000030040400c5
      (Nat.shiftLeft 0x0800410c204105208404200300710010508408008100d0020020800090c30800050800441060000040430471050401822400800030441830840040840070451031010400c000100214608700410208210200028708c1011000400860010c334900328310000218008004100108010a0022840002060440411c104004004400214a00118208d1850000c00020011041c118204904d0851810812c22000021810850c20c10420c00020852410823041c50000c11015c51c600400b0800510822072c20420051010030001c10820440451010020061000884041001020400810010050810450c000804020b04004000508408204008004600008108324438200204104100004b0490830c110208110004100120300400204608704200008129600110e0c11050000800851030020810400500c00030c104534010504b04408100100000b1850030000040830420050832052030070810c00050430820c21420400020011800000890021430460030010c114204320000100110500b0800800c508108208104200018b1c01401070c004004008220100408004304000124200a04030120004208200a1001431410061442c01800070812801030c10c20460410c10c10820400800010c000d0070000040c60820c21052c104f00508100410008500104f00004508d1420000000800000480020410c204428308200004801100028200d0410402cb0000400000810000121440860412c110808a00404000114100b1030800c000314204200d1091c100130304000d1451c60000481c20422402810802000811410450052080400c10800410850851800820820400440c538000208d08000610108200104b1043031840420420080c32000040430021011410002810030c01c71400060c518800b0043c11410c30c90820010403410400c10000000800430800011420000844400c918608608208808a0831420430810410800800800420410410020c70c20421820410840820420c00000400810820011000400000c108100414a1c300e04138004100d0820000020450010040850800010421400001000810431401040c30c20001400440010c00820820021001830040420801000810cd0420450415c00001421410c40410401451ca1020410001c70010811430450870070c200724500100428108000408204300214100504308604308210000208308104004411108d4c24c00441801c70050000022851000840c10070870090820431000460c200008b00204000108808d0400810e304415000300314000000110e0821440001c30040020000c00421421460061400801430020400001c210504008b00408008d08500104a00100500a0040020070430c20450471001010000410080000440040030420010000800801000400470000443852892062420010030800420441851030c400228104d0000001061040410c00c000308604110600d1050042040c70060400460831c10020ca0430821830811820820000810800020030433c10410020021000c30010420894411441030410460ca00124320500a0000c10040020420030c40082833452810001031431c10811400c224210308208700000800d00008004014114400b0011010800030020430c10081031c00850421041840c00820cc38200204008004300008b0010c20c41cb1000070410861c01c61c020210000e04514008208500d00314a0c010200500408210200000200510204000304200514718b2041400820410820830060840531000411010000800420410040431c30841420010420050410401021000411030001c304300004104114108b0c11c20890800820030000451571404400860031420010400010c014400508b08438010104104800014014200504000300910500004100614b14800200100104004214204010710400000000204410d0040020020020450450431440030450441c90852020400022430430820001010020040401832401040050c408a2410c204f00310804108208114000014104010504000304210b00100008100134114110800400000308a0060c200500104528308c04004008108100200008a0050801010422030410880032022421401000430800420450c01c40410411c10c4082 12288))
      (Nat.shiftLeft (Nat.add 0x0050010801c50011420c70410471061090460841c000000108204610000204208204310210200304204c0c00040c00020420450c00020800003800852811421410441090040403410040400c00440840060420410800450811020ca04114100d0080411021420010031060c20820032830040801803820890c70001000850450030450440801010421031030801410030c50800440820000000440450000440030000420000421010400411010010083060801010041c218200a0400c208314408310a0012000020830800421402c000518b0810800410420071001c20861020c20020c33440810051c100609304f3090810c00c31041030043080000070440820050403040803410010c30450c00010040c10411c10001000410800400810810c40802c000800020a00e20004014000004000a10201500200200128d1021000060450072442420440032811c21000400421800011841450401400021c10830401c00060c00010070851880040430410400000050840880400012820000000410c320d0070000800c01400070c10810400410800410420c01063c20031051c00431060020003400c41020470c218108f1400000843420060030031841000450422000441cb2070412430040030880001041401004400050000c01032820440180c004304310400100100000014904000504100010110108010318638e0060001001830022000001010440441410010c01401010021090850820440c22400810c00850860450880c10050001000800040000010c61001000020810c220210c0070002000800c00013800022401c20020810050c210000204100320504d0010060851c20410c40420420c40410470040c21872c20823440440401c20000420450000410c01c30cf18200004000008500d1820010424041800ce10300234108004104500300004000104a0801021500850440490c20050481400431841c20410060810001c21000410840cb04030d0401021000420420020000c10c424020200108100600b1420c00850400880411840021850460001c000d0425820010420130454010421050800840410002411044c20c30820040c044000510124c04200110204008100f0821430010000051c410000a0840041031440c300504128208114100004028400038000308300104408400014c28004008900200510400020200108424010114004204510104b1c90050041071001841050010001431490010000070400040c20001011c50c20840410080c320204010120100204200a00010000400004104b0c11c00470c01ca1000470c004b1050c21000020460020802411410061840410802450461c70410811c71400010010011800001c40020450840440001061021811800020010040030831021060440000002410000421c20402400860400870080000810820430463820040001020820c51c51411050010810870c10c20410c30812c10441060000070831c10880440000020011c21010010401400430c40820000412060810800431c00400841811000020810c404008204b0002410460800890c004510104504200008204300304704504320d10004400000000004a24600600508414104104110a0c104408308000b0400ca04800210000104f00a0010412041c30040801001020041810001420410450841421002010c20850c004205104804408c0800011c00811c22410052022010c50810c108a0000010810cd0c50011071800441080000050820420420000010021832800400021420040001050c500b08010200000204304008000214b10114000b0040010050c408604000204100308108008d00404134104308200d0020040411812c00810030011c10801020410400010810032000840030c21041070c20c01050400c11440020c40010840420010442020412c008500508e0800c514b1c40810051421000012032411421022800050810020471001030820420410010821c10c300b08200000808204100104008b0021c00c21800032070020431401420810090051c11420c20820420c810318208800020208200310700108904208808100000404328828d0090820871040820401000c0002040381080041007101000081040040180100281682005
      (Nat.shiftLeft 0x2c11870800001400401011ca1000810833400410000410810830070820041030420062804011c60810020c40450471c30801830800c30450010861000840841511c40000841c20020031851021030000010880050030860810410402010011440010403401490040420040831810c410208234f3030470c000818a0820411c100304000708200308000b0c12460050821000840010440830030410430c11c30810430040021c408008c10104214004018c04c1801c21810010080440420050881431021000800041440801440010030413011420010801c300300020004300528600c0800810411450401431410401480861430421020890000810822c23ca00400604b0430080800010040c20041010c10400840410c20000820c10810000800021440050c00431021c000200100100108100214204d0081811800811050451430820800010084800411440822821020820c034318200b2031430400050010830830820421030450802020000410821020000021820040400410063471400450c20010820c01cd04a00e0c43441070430410030430410400040001000842011052400020c11800010020c00c00400491800010821411051020021810850431c90451000400810441040801c70020002051c100034004b04008304004200108110200610d2000c10821c000224a0000020800440060460410c100014004200200c38304454008000f0811843c61040441400410820811401000850c908308200d0400030c01140434c204100004100300c00a00100204000710b14804000804b0410820c108008328008204300024014104c1c00010000800441001050020c40c01801081810042410010020082411072c01c10012810001020890000062422c11020010420030092820410c30000420400000411004c10001c10840010cb14100e00110304700208000a5463000870000020c20410421c11000820010451400830c004100a10708404008304200204004004f0020d304e0800430010030c30420020450030040042cd0000c40040810021840020040402050040c80002450442022c038204210200300104100904200700100f0420011040840cd1451c11c10010000030000020460410020040c000518110104a0850050010000840410091000010030021c00820410430412810820810460831020c40400c814000100100000104204020400200100004014100004514118520308800000108210014100004510018408300100004a0410412050060c20401850c00c10020420050870003812440c000004300010208114204e0dd0051482032c20461420c40020830010040c30020410420010c10400831401010830851020820400080810840c300100300008200404100408404d0090412cb00518a0020401c20001c50470c20410480041030c11451c90021421040871021002020020420020010c300214208b1000050820850c20020070000c10c00080411c11481860011860420870c304308a00000144004724100000000110800308810400200314310200820010610320c04404108304114a1832021410c20420000000c20041d31010420021091430020c30430150010801800030000800820810400010c50071c00410c000408a0820000021821000042450481000040812870070811010410820420001010011001c00c11030560431c01810420801820861040000010450060010800c80400010c00800001c20810c304104304404c0410050c10840840850030c518400000600c00100a1011413800410011011c20420412830c50400800c108014104100400d0030420025430800440013821c708108104b08424018224300318204300100300104a1010030020850040c60400820cc0c41020800c50420010020850000070800410470c20800851400402561c00000020850000851401080c004905200b0840010010012410c01862000010c000110000304010500404a0030810400400030450c228b0810041421021410803400020400020010021000450c000504108304100110800800300800b0020820c22880060430c50420800030000410040410020800041401010050870481880401831430010810400410400c0004045344040181000101 12288)) 24576)) 49152)) 98304)) 196608))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0x00000210404014500100008001c0d70440031c30820410412801801840050401000c10410c120100408304000f0010061800c420604600514220208004b1000030c20000010401420400800410440000081000402c20040020431400420010c008300108034400a0000c31430030c20c004c1020420801011010051c000204300004d1000420020000480c20010000c20440c10830430842800030c60820885c10c100408f1800821010c000010108414600b1c110300200104100114008414408200208d0040c02800011c00041410050420440030420010950440400010870000800080001430800421800020050402040820810400000872850820831420401c10800840810461ca0041810c11010c30420403440112001c014208410014410100b0420411020450800000021420021020c10c30000010430470450080460854421c404334100008004104d08010300500008e20720400204428c0020c114104704100108408208800710218100008300204004b14118205d10108018100304f1010c014100018a0060080400821021020840c40012430050051000040840c10021003400850c80040800410470811010c210400208400c0850003490440400030000040011430810410850051803023811040020400803400000040000c024404400000b1402c208208134200d1080830070041010800c00420010030c00c31013800020000c40411041c00c114d18108820004d00308408100308610200108100004104004000308310100500618708004314010208620000b0c20450420400450010c60020030400081090c11481810451031420800401032410c01870013810400420440420410000021421070820001000460530001c110000200d0081400002c13090470030c21480870461800010800c400800e0841c120000408104128310b0820821431421400800041cc0060422400010040020840020c308400008200400500008104300208108d1050810440c400a1c10421001810020c210b0020090440c100228300200328400000100100918b0410850c00422015450420425440010010011c60030000491840020a000020104200500000834728104500004004b04004a0000910c02830020c01470421040020840840c110030114200210304404000300100100600e04800e0000031443400810410042810400010880030440000441881000410c90821890420400021020481002060860810021430480020840020000400810031410012050810410c11870c00480800010021020010410410031c50040400cb0400810c40851c50010420000400000c00010460400810840060400400411431431050400480811010410020030820420800411400450c12431810c10804c40450033460c80831c00040020430000421020060430020010040c60020840041050800040410032040081c304201600014000110100208b08300100b0810800031890440850413811001060450010c01820020430810000800831021000c20410471010840082c40870c00802020021020420840000031451c00800810051410c21c11001030c718100010600b0013010440410c11890c41010000820020ca08c0020c804220210304b08210300a0860000021c50000830011030000c50010090040031043420c12000800c00002410030011000010020080021450030c108400004004300008300000f1c51410020810800031c01420871881412c50000810431c210100d08a18004200008504208000d0480820440400060483410060891c30c908304308a0870810450800862810083810422400011c00850050050011000020c20040030440425453420c20ca1420020080820c20011810401815800820861042020840400c00401040060160020860c20810c30021490820400050050450000c00452c020004124214200100000408700a00200510214104404000100108300211d0450000820c81441010c10420c20041001031000420c10010c204408a1830c104104404b0842010481c40411500c300200304304614500104b1872810010851400000870c10810c400220204404108600d0c008214804000304118120004108014104a045008042004200081184003045000
      (Nat.shiftLeft 0x0c00c30410c004314600500300108200110428a1091001420010c31810072850850801c60000001810801000080450421401481400032840c304804300e0020450c30010020860031c00005c11800820c104b0830050020c10c00c02801420850010020420800400471000040c40420001c40430400030830430cc1010810820400820c11c110e0800c304e0420800420840001ca0430c40410c40c50860420002030011c10861430c20010820400430800c10410c308600510000600004200420204a0870400040470430000060850c14430041061020c000414410210e0860470410c514000104300300c10104410100c0400850801030821000000830850010010410000400012000490800030c40400400423041800c80800810410810430c108418b0430822840010012c80810ca0020c10040c910204008120000108000a0830420451050451c10c01090400400810820010420810c520010b1c310210800308708a0070c00020c008004004108304404000100000e1c70051020010c10010c10000001801420021010431000800000010070050001c11c10010020030000080cb0001070940410462821442c20830012c70420c00020442461c100220400e0880000860821460441410c51410c20820020c604508004408808018104808004804100100114318200500130a0010421000801041420420820480c00050800050880c41010400421001801480811930c20460420060ca1000411020031c20420470842100c01491000450c10040810c10450400411000001020c00800080420850800050403000461021820010401c10030000830c00020850410c10400020c00c01cb08610000b0030800c50823400400000c40071400c30400400810460040030430070820c130008118108008500404404100200120000214200a0410410440c300204200708200e0880410800471800451020470431430450c108010024200410a0450411841011000466011000410411811800c21010c02000c50000821020421431020450c000100804000504908018318504508104404d0020410410050401001420c10030c11400810000420440470410c42000420420410040c400218200904104200500010104608008100300500208010000500418100220e08a04028100a0010021cb1030020030420000c11c20440020c00801400c20801080030820410c20c00020870421002410020000400031451400000c11c41480840800c000c1c01c200004118204800010300704508408084210000510204100204300310204204e0460830c00020c30000050c43421020400c01870450890411cd08400200008004100108008520018d20a0020000020020440000c30830910412800011000010011001800c000c0420830812011c50000870840880011c10400c000110404004108d1c00870400421c000408410104018004000100014404004b0000081030001c138004110008900010400100010200608100304204114318214104128000310218210008408100204404200200100434a0490c00861020020401400030422010000820001050412821c038e10004010b0420000041c200d0830450803451010822030c30040032c10c114504008d0030031080450800060020400811020003801c40810041400001412000020450840c10030010810c41040420c10870c304808000104005008200004100318010e04708304e0c05c00040010c104200300008d1400ca0020c308004300714a10224104504404014200d0400480470010470020c40021c10400410431c718020600104008a00104b1810820430020050440c400504004404404800300004008100214034b08014204b00210b3c00800020000410081811400071020000c00400891820410030050481020c41400010c10010010840020020060500040000431420000c10820411c50000c30c60040021461840020420410060411c10060400421090810420040850410800c200304008104510418a00608200308300010200104e1422460400101c408010208404004a0070020483021010070400820401000811400400c30c108408408f0040411860411020010012020430061400c50540430c10460c40000c114e000 12288))
      (Nat.shiftLeft (Nat.add 0x0040c00490c31880400081401c104d0400001820c800008000504008e1c204100800100b38200014000004304304a2021010430001c010508004a1c60110c10020421850820041810400451c90c50001010c70410010c604b0110c220008204000200024a0810c708604210b0810c12001032a60050810850400400420000800420821090901c20820800c10810000c10801010c10820c70c10c00411400470c30c110e0010020421410422031850000820c834500028514114204308320008408200010104104000210000009100208404118500d08000004604e2000040450470c000110300308508000108718308300514208104200018010104404204700018500508204308e0401042810020820440c40020c20810480400c600e0042010840c11810031442800c10410000810c40c00430400400c100104008204e0800c00000010c20050000c008300508008104008a0860400850c02401421c208000e0410410c11000420c100500604608d40b0410011450420000000020430c30040840400441c404025320008d1020840410c00441c30840c10000c00000420031410c400304200308510000014100504010108004208700004c2000450c20861030020400c04c104100010530d1000c104314208c1071c41400800800860800420831481010400450021020431810000850001001010050c20c10c11800050100c00812842440450450c600014408004108200508e0410031000440011451c11c00001051c01070c40000c21490c91440000850400021030000850000801451c104d0800000000020830420422450c20021420410c800408010100000010214604200b0422431030410c41801410400840020010010000420020011050421c50400010410800a62890001000041810801c218200608400100000200310100a0c11421c00810000c00040432072c208204004514c2400430010051050031030445c010318224000110104108114230300004000d0821040c60022022410030c01c52000421030800021c50410c40d10c02000410c00820410041c51041430011451c00410020c204030104104204418004018414400210108104504210004204210100028014508400310210400a00200624008100000100910b0d40400810c204018200204300304200104000000104200104004e0010420430040002400420810040041031c204200a0430831c230000808100008204400210210410d00b0001c61880c420200010010000000600310110400400400010104508904200b08014c00500308d14a0051c20820421ce08d2400810c008100000b1400071431c100600228514100408014514108100604e24010500200614004000008104014304000300504218518a3020010000030481400c204008008104a1001c000200704b0401410070442011450400010860480461441481050400802050441450400420081440880812800401401021001c000005304504100104008504008110204000118300504b0010028420410462004430010810800830042800401040050030a610100228b0800460842470800000001800011860810010810430c00410850000000400442800000400030c20850831041810001c00410030050840020801c20051040881800c22030810c00000c20c01844c20822c20030821802080860c610208d0c40040420820840021000000030050c10800c30470420410420000410c80040472c00410020010c10010401401100c20800c20c01c23c30020040420400000010830c318d10004400004114004004120800100418200018c00314504208e0160c004820b0441841420010800400431020030400c104808100400d0000420030000c50c018600b0d41400402441400420811403820810c004f0001c204800104308500204100300a24304d08104000310000504808108220100314210104008700200c0020402000891400460010030030c30440820c00421020411041070800810420c00440412041c50820410430c20400430c01070420030c01c50090041010010412c70080891c70831402030013c20401041c11c30820420041c00051000460022440831020402080450c20020012830420c004110010800208108118a
      (Nat.shiftLeft 0x0411018400c50020451431c804b0440420050410821c10411820c20010000c91011000820000400020090810844870030820410001020c52040450c30801020410470c00050401420020400080420ce2030840020871810040010000042c000204e1412040400d41422c208a3c32820820411441c00030470400430461021010410840821450020410443031041092800821c62810440800030420450481450410400431871c008208108324c0020410420810452020040cd10414800430018a01d00c10e1401c50020c11002810070450020410c340e0490c028100508700000608008d0400880911010c61440421c10810000040420450820020440830800010c30870860020411050090480040002011c80401c00430c40801820001070810c00020420020000001831001c50c010200200308b0000490040420020c40410430403c11460401840800420c100400300200a0050430c90050012070040062410030c00812810031000430440480020011411000451830450430020c42030040c10430020020800010880411410840020410421010020470810420c20800410410540c018308328000200210010218104100204004300600510208210600600110b0440c20c30c30820420420010441c51400441400470c00400800401020010021c60863041410c010500210104204a28008b0000001020400430010030032022020c10440800040081090400050803000813432010c50034021811c04010c600004100a0410403831010841001c22020010040831410400c21450c10481c21440010400430420040420000450020000c41040460c210000008d00404028000110004218218a00400a0c20053c41c21010840400040800810560030030410800030081000410002410020c10450020c20820490050021060020c10090010410410020850450cd1020050411c20860050410800871c30590050891050c808a0800040c404d20800800110200a08700010424a10800328000500000100108000020508108504700000628708e0420480422c00040010460060000000000010011000020882000030400422010011010810840010451410411401c10000860000450401c30411001830870400010410482c00002000020c110924100200300010404300004704018a0c41801840880000850000000031c00030070030070030080820440c31420040400830070c11000410851430431c41021cd0410431811461813450800410050c50020c20020810401020831420400011c400204508000814304f0010800800080401c20420010c00810800431c00020410c400304e00400604300508000408100014504008408408208014300e1010070471021800040450c30450020811422850420430040850060060801440400850840830400c11000811e70841070000411420840450c70030021401050c12450030440500040410420820800090810c20410040020800020830000440c11c50810c100110700800800b0880410c52000001010440840c31801030c41400000820840400800401010002c014310100000d00804018104100104001114008208410004134500410a1c81c41050001001010800810022412010400011000840410430c70c41430010051c10040010850400023810031813870022c11c11020031090cd1041c03841040821000080802c204704500f0040800021403403810010433c40cd08220000b0800000030030010430042060820861060421060400000841051080010023000c30050820c00800820030430810401c50000850c40000020400150010c00c20c20010000010c400500400010108214208108104009014034704b0400400021001840010070040800042000801000081080830040c01011420c210100200404b0400020c00041840c404828a04004208204304c2461861c31010020420420421441cf0070000011cb0000021011c30c500c0c20020d30c61840c40810000420812850401c00011011400880c00411c31840c10c01000842422880810450420870062850401840400000c00c80c504b1c20440821040c01031030410060081012050c51450c21450810820000820c42820410800810022000031420810c00800c2042 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x10808100204200134404100000204014008218308100200000204210204204014a0440010c00c404518224208200210004200200008900208b1000000800430080c10030c310200a2444c204414000404814408005400008500d1800461471800030410430090030060421040c50c41032090c20010810400030041c81800412480001050840870400c11030820040410410020011410c200400d0c41ca0821031400011ca0840c204100108008100204400004200110814208100104d0140c51c10020400440040010861432010020cb0041c01830c30c50011011020010010c01c80c418104908000400a1400810400020010020450031812000040420030851000470010020402451400040030840410000022891440c40001020492cd04114d0402080000421030020440c210200210e04400210300000504104000200a04004108008500008010d04000500204c0851440810461030000c50421c21000812001030000050001880030802020011c10090480c22850030400c50c400408208000204150004204714104104418008000514204004004104000004904d0160421002851000800420c00011012c100114b08704d2820401020860811801050060020821cd2881d304004310004330600100200e1080810850800c11400401820440ce1031020460400810000020480851401802810461001050030410c00440401020000821c80c10001421052c02000410c60800c30c00800c10c00840c30820401000000c30070000010000430410410821022c20810011831c110b0401091840000430010040810020020080410430cf00108000008510004e2020400801c010400200108000510118100008124108008504c08414100b0c80014800c50930821000020020010000020001860431020420061811c10020402840c05cb0081441400000412801021030c00400850400810c60421001410c02400412c40080020001400030020050c10850421050400000c108200c0810420c110104108b0421c01c904a2420410000800010c200200000204704404010300a0000c40840012c20411411c90440010c000304014a1820c018020710300208118008304d0080020410c000900404200200100b2800850c10870801431060420c10c20010c10c20402420471820830810010432000c10010801000011020c000304404b1003851010020061410010400022400420c004314404310100500224310100400000208204000e0400840811c50852420401480c300200718000a1430813cb00509300200204508004408b0010822041c40840000000851001810801c00800001023411460000081440000080813801010c10010c01030001c20c00000c014900004900400e00800220a10204e04404000008e14010108004308438a04a0040840010000810460840001420430c22411830810ce0411021470000051a20411040410000850040831030080d40420424410851001812c10850811400800c228000318110108b00300224b0441020040000823041013841030040411420000020ca0c41060410420470050c20c80430c01040cd0010051c10400400c30820830011410061012020001c61430820420060450010450400821413400050010800c200000704b0402400024010040c51c400c0030030c30840000440590881001070001400c00420041c100104100d0030040820000412841800050820020070811801800400820080050021061440c00850421c31020021c30010430410010010c408504700308e0041400c504020304300104400004400404318308410000104014004814a0000400420401040c00400020840011400010810c510108a0400431020450001421c30000c00810810400421810401000880030c32020831080001460000030c00010421040401c10800410411c20010440410010400820013531400400421400440c02040400410032400012010420c304010004408104e1800431000820400040c20c214a0000850470020400ca0000090010c104b4420470410422850c40d71430000801000400410420410861812081410800800ce0821401c00004000c20c30850030401010000010400c01ca08400104000004000004a001000142044
      (Nat.shiftLeft 0x0880000c11811020c60021c114208004210210a1c41c40010c80c31020400c10441840801020021021c20461c00410050c10000040030810810481401c80000c00000800802d60c20020840420430421001c10020000451040000800420c33400421c614028100000120118300210000000300110004008704000200400008704e08310314a0c001108404100228000040204020000100108308104a0820c100a0810040c21080160800000810c300200000520208e0432460000010060c10820001c10480010420040430061d31400850000420000401010ca1002810c000404808d0021840400020460460840800040800061062421c21c824500000304400600518704000508a1020410041830821c300c0050000014431411011420850070423c00412c31841000001002402c10411001431830440810001070cd0010c800a1011040040401430841810441001c44410c10c408300004c0c90410c20420000c80160401c500008510110108808000020c28e0431c30441840000930421411c21420810040411c30410011410020020450040012480400c204100110200004710004308824000200108504c00320108124104901108d0c01c504204000108314004100300b0040020020000810430800440023420410000c20071440020020400401800821000020c50c20481000090810000020801421440000461c00880030840810c00450430810502412000800c12820030420801c11000481401ca0c30830060045010091410c20830451412020820410c00041c204150200200008014400504704000134004224d0420010421410023011020c30131ca1c40850060060460000820800431000860810801840420850000411430c81410020851800050401c12000011001000001000401480040430803010040430020470800400070051c41040421010470011420011080010040810010820800441030421020030c00c204218000008818104008500a1c110a0821000000460c20411a605308504000204200a08700114724004d0c00050810810011c104a00004a0000800400852401440010440410011c50050411030030410801060051040033400410000401c30c21c10430800800460c100404008100000114a0930811000800030c00c10851c01034000051411000030830050011002800d00c02462480010051000050040030400012010550c20410460840c10446000810020840001450001820821420011c51c60450000410c40000410820000840020c21c700400818004100140200400004008010e24310a1c92030040430841040051821420020812800850413490010400491010010051000802013450c21420c20c00800081033800040420050020440010000011450ca00504010600818008020110004804400004400204110604000304054900300208408500a00000f0050411420000431000c71001800041000840400020010400810441020c10800460c10810410451430820c30140820820000480000011c01451420060ce1d01420420430c00030420080410811021450830020440810020410820860063030430801050020820800031090c10030c81400420822c11832820831021800410400020c00882800000010031030010821471020c108208b00300d0852400000042c01400c00400430c10000051011c00810090000000021440030ce00710408200c0c204024418600418004108224600004b00008300008108118104310400004004010004c1402440050410410400020001091010410c20810c804310208214304044008410008a3000430540801021012400c50860820ca1c00c00010c60820012892400850c11c00041010001040061420800050820411030410020810050000c10c034704200000100500204300210010200e1c11450451152004030030040410430813c30000400020840460011401c200100210100a0401c00020c70011040080080010040800820420021400000000830401450851001020010010000010400c20401c00480881c208210104504400b0021c00c70410000000410820010400800001031011421410420c104208200e0853000020410430020800070422011570881400410041c200e00d344304 12288))
      (Nat.shiftLeft (Nat.add 0x00604020108100b24208014304c0063800c00011070c400018100908004100220308104508608308f05004000110004001020110218500508610204214808608100418008004518b0800430460410040010450010440c60c10831000040802010480000830010010001481d11802070410410001040460800431031040800010010872802041c10000400041c004504300020004400000700a0402410040c004009c0c62061020400430c83401c10010002040040000850050c018620d1c20880c10831470080400811801c44400400c80400010c40830c10431420010400091832030111041420400040400440890812c11c40000800c10010c600538300200700104508424404410300200104200700204004004400824a1020410460843000810491000880041010410430400402c62850810850861420850460050001400841011430c30470410080c10022080431810430420010c00011820030021430010020020001c50040011c10040010000c810128108a0001001c61ca0820400c21c10480060c60c01050071820c110300414300204b1421000c10400c00040040c00000800421011020840000030801430410c10030c92810000870001050411060880821c20850c004400c2420403004011400824820004c61c700800104208104a0800480010c01050830041410c328210000604620a2420420800840030000440c304508908218134204410000100204010004900308d00308208b0000800040c00460001045430000410020400c10810010811c308204200400700114008a0810441c40011411401800000480410401430c30880811030020430800c10c118008430008224400814300024328314200410a3800000070820000c01450480c608014b0030410021840c10800c10c30810400000411430020800430811500400420060400800c00810040170021060030840080001001c20430070041c30061440820060811420440020410c70881811020801491023000420030001471060430071800802416c004204d0020000820421c50481450082000441030021460051c00c00803c00031020450000800c81c41c40010010400410c604200800608204000700404304338220008208104b0c604114e08024408000100004b1011410403841071400c201f04300d1031420851c91430010800430c30970c008204c0420450110401810400400040400c50050460050400010421c400200110604a1c400000014204b1c01020830830820810011070040420820000040480410c40412040c10010c50040c20030420450420020020801840410800c50400040c138304104108100000200710008704a08311604d0400001871c51421050410020410c80040051411011050c00000820000020821420010c12820422811c01860820801400c01070010800c30800431441c010d04108d0000c20042001410050000080042c700200114008204308028204308008c1d104404014004310004200e2040c31022030ca0423c00420011410020c50441c51821020c00080421430811480050460c00410000800080050430011110010010000040040440850410880c410428400000300208208d0c50400820010831810850031c904504808310228008c0c100110118200408a09a0860c110a2421401000001c02440000020810c20890c40030010c00400c20420c60000c01430011040c50c11010881c10820832010000870801421022010012411080570400c10841860c40021410400010c90410cb0430430810000c10040000001c80420021030480050850800021811400410981420810870000410472c10451000420470850850410810810c10140c004500e1000070080400830c10020000c01410401c30020410440461420070400800820840400400840423441000430420000830821830811c00030850850c204d04410404108000010008308008704d0c00410040010050050021431800051c80860820800810840410451010081410440102400030482010432010010400c00003010000840810450800410c408100414404200100524120208a14c0010c10420c108700000300100d2820821043440052802c20401012001490880070000430800820000c0
      (Nat.shiftLeft 0x08104904100f2020051091841010080800800411000020071410042421831021061c00001ca0010002421c00060400c10870c20870821812000441030020830410c00021800401000c20040cb3410830850433032040c71010470413810c00430011841450400801800041411450862031870050010802851472c20401411420421c30400000431c60c104104e00a1c214a0c10410430800001030430420090810800c110008808204018400608214200204400200404a0020400040880811021c81030810c60050c01841c43402001c52820051080c210104510a0820040431011020021460020c200a0400ca04204208408008714300000020001404104208224a0410c00020c20000441010020441801400c11400800440c20400510020030400420420841c31471861010420450800c10420010801000041c30011430050020820430c00020c10000051030010000000411801801420020c00010c20860400c008004118014200114010d0420030021020002c00c80000000032810431c104b00004110a1030c008220014c0c00880c00c30020040c40c13411c004400204220300208500000008104508d04500000214010410c0c054010424804b10e0401c31060000c108414004201020100008004100200718c28204400008404d0000c20013440480910800c100108308114100400204030120004200018000004700600500210334020300514200300244204204500000104004324210408b1001c00420410400420c305404504110104000314304004208009a0850000450830400001811000800800011c30050c00010030020c00c20461401450c40040c40c00970400003021080422841c100b0403420000080170011c22ca1010441050c804100004b1400840000000400420081002000440000810443801050851001c40031c204004e00000020408808210108f0022040c10010411421031421c20810000c200100008008f04210228000300b1040480402c300200218e08b0040411020000000461410400870021011c218010508504e1430880800401010840c10c70452000010051420000402020000050410c00030020400030c20410440850060c20c10022022431400401020c100000600d0801052450430031c30c10051c00000410040000400821400020001c00800822420020811810402410000410401400050820c118309c0c20010022830c10080800c408008310404b0800010470040000c81c30410021c20001870401420420423031440001450c40001410c20810c184800008108400000404d08014004a1810870400030ca1022842450831020881020402030802810050471000470050020000050800c00041410981001c31460810c404600060804108308100000e0010000410002820400010ca00408200100d0430cb00024000410100520300000414010000300000b0cc0430401811441090020810430410020010060410442070c400d1001050c00010420c61820030440c00020000401c40400023011800c310400a0000000c60000041062810cb1041c12810840c000b0810811430423820c400114004024410000408708404e0c90830840c00400420400410c00000861c510100210800628c0820410420800410840430020400000c10820450840011000820030400010030c10c10010070c400004100300500204a0420830d00412170400820830021040450080440000440031820070880400051020440c10810430010410c20471001001c114104418e0c11440440410850425c008204604604108a18000b1851800400001001030801411071840010462850430800000450001020010890481000400812c43810c00020c40000860800000c20040000012010080830470c10400080050400c00800c60420490412470c008304100408320100a0c400b0470860001061410810040831420810010831010012820410012041010050c11000451820813050030011011400000420030411400010410080800010802040420450020920031010482410040c80000070c208200408000000108700918d00a1491c30cb04228004210000b0030400ce0060050800800040821820c0040111042001041182042001080104002000082482 12288)) 24576)) 49152))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 0x0c15c004604018104100000304714214004000a0410c42020c51064040c40440840420c310504e00008400208d0c500a0410c50820c20011800421400021412010422840c610118208208204004518300008104434108200200000310108224f0010060400c41c10840412010080000c01420c20420811014020820001c41050450c11850440821400020821011401430471820010c00000830801c22820010000062080830c11c10800061400450430001810414011030830c50011000460050400800c018304118404300410104004218100110204b10300010000300b0000010c60821010c214100004404104000b2411420041140c00000030c01520810410c134604204308a0820c10c12410011820400000842410420410c20010420c00c00040c20420810480000422840011c20000800010800800880421451010001020830010060400840010801000410050c10800020010090010420400c71010800c40011410c104300008010008800014604208018904a0410010010400481470800421870840c008510704204208400004108408238208000100108000300008014204000e0840001c528010b0400000420010811821420c204e0053420c10c20001070480421080420430870c40c40800010020830020400c00160c20401c40810811030400410012400830080010820880c118300100008510b0000411400430450410c11421020030070010000000811020810040480840420c42830804871020440c20801022401401010000861d10000c21030c00451030811c200110220108011104508304350200008a0840000012840000830821800840851c30010c40000402000041420400810c10010840830050420c208108504400200c0c10020010871911011820851850810821401410440c81000000ce0010c00810480010422422030c100d0000020c114400110000508e1863010020010021050400050820420002870072410420c81050450810890421060000001040870400450060450c214800700124b08200814608600010b0c20030412434420400840010c300024210200208000108514808014208004214208000004000104100324b0070040071050c00420100441000401432c30410460051010020820432850461410812811020081011451001042010402cd0470480c000100510410024b00a0430c31851000c700051c04008338804c0c104020300104100200300100510408000114310304004218e00308200500a00000600004000100c0c40060082000001401804450050c00400810001000801c00880420c00050c11411c40480440810802000051c01000c42800c30c50811400491000802410410010020010420480420480040400020000c00003011200431440010830840c00490c014e0011401ca18124204004304014b10114100a0410870400431480801440c808a24200320a0800410480003820000412830020410091830820820c10010821080c004528408008008328204030900e0841ca0c10831c62c10010441030460000880002c70000060000000400540400c11491020450400050400450812001010c33440030430020000041c528008320204104c0441c030008109c0001a10800831020800001400410430c01040c038414c0020430030890442cb0c40060410021021860030480070800020400802801450c00821010440800020880424030150810c30410020460810011010c214018608208304308108300e04300d00820200704400800208d0430410020c104120058114e1000420800071840061010000460051850c10c22c10420821c004000028100010410834504208634404114308208b0000850070090060801400001082430030440070810830c00040410071c00041c31841c50001050411081020820443020480451400860840401000810031c00830840401400800420470800010ce1040880420000402811840841440010010860810c01000010080000423010030010020400492001021802440c214004e0420030801060850050001010510820870000011450824000000800050531000400c218804000008400618014600200014814100614714010408800000704400c10e045180002048241007
      (Nat.shiftLeft 0x08d08004414108b0c204000510104220104004e10a0011800800020070030030441020c14000410410001060000c20001810000800400c21830420000c20810000800010c104810d0c30880011000c31821410810820082811030810090050820420000460450030030c32c01422c108104008d4c028108100700414001d0010c014e0021070930430460421c00071010031c40410c000218e00610e0c00c10030810420430030031420010400030030090001c20080810080412810cd00504800100010a0000050c00c00020801010c00c41400812070080011440400070010451450010071400020010cd1840021c40012c01821400050c00010403c00040430070000410000000c40070c50401081060431030041010c40000050c21410450d00000850850811c70800400880c00071c00c41041c40890870040c31c80800021460c11400400021493091000490400800c01c10403421000010430401420401c10012802810410410400080c008200124108000118310000108004508c0400c500204008018108408105d0430800000c20451060001823830040030410000010400c200004200009328408000f00020108408b0c31081c40000410800040c00c230a0000160800000001041020810420000420040c209404a0820020021800420050000810020080c20000000c00840c42871031400000c008a0c31020432010000c20800c204030604604054000800714100004208108020100a08b0010000c118508008110104408520210600404514118c0400440031020090c114b1093810004c20020c00540830441411060010c60430022c004010001c0400812450001420441400020430010820000001c004a1000011800400410031020820030c52821040800020411430c00050400000050410000c52061050c200410918508f0841043410460400870431080021481c30800000410801000440c700000204204100108008304300508004018c0c20404c41010001010820860060801c20c618200a0430c10810831050070020c00040881451010001030040020401c00400400422012c10420c00800c21000000420040000c11030002820471424c004d05c04200500010400010000e0801812810420440c018404008410108a1df08014708204d1410411401050410400050010810c02420090822050c308825724008024104814200d20008200014204e04200004404f10000104308600914504104204f0011060460010800820000840870c30400401810400421020070880501800851030040880002840850420c00890030010420010400024023830040c104110404a0800c30820031000830063081020030c610304100118a04c08100520300e0000010841803800830821c104304310224b1c50442420811400430411c41c40874000020010800803800410010061011470c00470400020820c61031400c114308114a0000c40410010510811400820410011c70800010401040431110441c01020810831811820090460440c414a0430021010800000c51030c108500404108018114000a20000b1ca0030420850070011c31020011400031410c01450440860022001431802410430830410410840000801040050410000010010c00c70860c61050810400450810400800411c41840030080020000820c30c90461031410050c01010ca0001410001011031420841400800801410c00400000050000071081440830c50000c10400030410800410c104308400104120000310e1400000410820400011840001400410c20420420830c010000004114200200214204004804104208228c0041420043010000002c904400104b1020411030c00800091c20031010811c00840010410051082820870470c00071050031420441830040000c11400c70400050870c00440420800810470c31820020c20080810410000002c31411400410000040c300514a08d1000870c40c01810843810400010c00480c01420860c018004100300224114d0040811000810450c20c01840c118600a04000304510110a0c30040c704908704420308308118008108508d0410010c30c114204504210020200f0490000040010870832961021c3002084042005140040100081085 12288))
      (Nat.shiftLeft (Nat.add 0x0000400401c00040410c100009400500004404810a0010c12050870020c20870020012002800002810000013440420000810c21001872840001450411010450c20030821c100e0800410401c00041800030801480020881820820170021020461010450040050800011001410450c120010700214b04004a0c11440003430011411000c64042040850020400810830410c50421060861812821400421401011040420810051002810410050400420050020400011432400c21095000840c20411810880830c200504a0420420021050c60011051442010040420421040070c60401041c02400420420841020821000c50840800c11000800411072091111011441820003400042000850430800c30c11030870050011800420c20430813430551411020c03460071800440c004118000204100010004e08a0401c125a1400400840010410421c00022830870000460802c00410403c100104008128404100e0010000010450400c11072830420050400c40000812470c40400400420001401040c108401a0820400421400470021473001cc04318305114a0c21d30432801880000c510118000d0020000040400881042c61810411c50030460010061420801011801410430020050400000c00810860840462800400810421820020080841010811c40c20020411830841430881092dd00104018000124508234408404014204d0010c20820430410450460c80840401811c50423021413000020800801ca1c00133080010001000c23400410000030010c00440800010001040d400304508a08108300d0c10c11861040820811050020420820830801400441010062040001081c01030820401c01050890400820431820400420060020000001400020800020010050000020010021041000801010400c50050471050800040800020402800861040400030000850401800870400422420821c200620000410d00424418c0c018304a0801000850040021c20430400c708108b1000c224600200104000400108008b18104200008c1070011811800810420841490c03020010c60400800c20030c10803430cc0841000890410000000003010420c00000800c32000001422811010024c10081010480431c300314210208000028e0020810c00001880431011810420020800470000402050810010841400010c000504204a0410040810c000b0000400870c10460820c31400860050000460051401c004204024108300118100634100210208210a34304a04400218204008404200b0040421000420050420003041020c30031c124100004100624110000700200008010110600000404a0471850800000800021420800050840041c50c01400c01820000450010c41480000410000c10c00c000204708100410b0d00002c10450021460090c00441c00010810c30c42c10080400440800880410c10400800421000c90c12420450830051c10400020000c22c03810040861010402400011040400c80c20820400000400010400460400c30060420420c010704300228700104900408200304200d00108e10000000208008504304008a0000810840470401c11040010c10800420001041c00800c61030000050c408220d0c10060810c000210008c2401040850040860460403821460440850450430401450423801822010001040430420872040c11000830020050411c00420810801440810441800410c018100200a04008404000e0010010020431440452800411440c41810810441ce00504000a0400001c60420010420c104000344904304314d00010318000008b0000031810810050001000c00040c50022c40c30000060420410c804100018404418018300c00400100d1072c10c140000104e08204a0410c40410420030033410411c12420410430c21420c00040410801060820010c00090c00410000041c20420020852070430420410010ce1440cf1051c11000470840071030000c00821820c008000304214404108908d1000010c40050850450000810001c80890010850830c40400440110830011800021020071801030020000023810442430010010c61020c208110000000204140108004000004400004204510314100000610300e0ca0000c6300102102044
      (Nat.shiftLeft 0x0041041080820001c70802881420400000010403402090020000402480020c00821410830810020c41000470020000460801001cf0c41010c40400401c20820c00050020480c404000108024204000b0820830840c00000401490041410410c11c104700320108034200c0461c710000400110504214200000200104004010000800300860100404300208110208100208204404404a0002410820c80400400811401030d52491012460c11c00460060450020080410c21010440060c30c10840431010c30451c30810400020441000042040d00430800c31020080000021050820400420000850431401801850800001421431c00010031820821442c208400604204d1000400800020471830431420000470870020001420860000400480811051511c01800020410800410000850800c40011020000430800c60460010801430c00450410402401810542000410800800000410c004400d2020c20420400ca08004204804a0010400c60c40810860400c90401021450450800470440c114208a0401400420021470820810461810030040040000880450430051020400800821000851840c60841470000820470001000880410041810803820040400821010410830011c20000420c200100608308108524214904b0430021400431c918000300500e0c21860090010050c214814700a00408204108218a00110000304200420208b1011832470050410470011820831042c81d10041c30800c70011440480020021040410850081022451400410010cd0032400420020810800400001021c208e08900014104404200e2001e908510000010b0021810020020030c304104508204010030b50028b0420c00d02871c210105600d1442821060821c01c50441020451411002010c10012412410061440c01010c30c200420000a0840400040000021410070450400820021c70063032c618000300404600108a0c314c0001000031402421420420021830410090440800840020801c51400020041040011850450050800411460871400802070c30d01040422830020420441020021002810850010811050440820c00400820400811c02430010024011020410040450c20031011c50c10840040400010431c600204608904814100204b0410c10401050441010032450c030208728104d0400c30441000811c10040011450400c10400840430010001cf1c50450c80410002835471430c10800400041c40830010020810401020871010020400892d10004810013411c109340608400904400a3062c00020131010800440000450822420c00001430d20801c00c511300708420510118118834100b04d1820402071801c00071000470450452400881001880850810c91870801020045040c01400840001450420860010020420040411010040020002050c024800404204014810008400d0420400020450001020811c40401823881820c12800020000410020060010c40034010020000400011c01071000c10400880002850840011000420010c40030041c11060411011400c30050820830000480c11c21000401451020400801c00010110802410043c40402802810490020060470830032080000000462050810401810030c31401490080800400c20000423451810400420420c40830410000401030821020510c00410411000830000c11c10450460021010020000010520400000020002020040c808204204118e0000000000000801c10001001c10400851042811c10021810030c10c00010430840001013050030020020011070400c00800440800840081020480000420441c20411010430020850000020440c00010060481430830020c01c318900004108804704f1050060410421440870850410430411450440c00861000400821400840c01870c204b04708008300410e2c31010421001051831011450030060c10d21c70c20040850030020c110018200418610104514424114204b0460c108b08004100614000500000f08200014804000014104104304500600810100014304208008100008a0e20000010801401460000000403831410830800830820800810c800400d0c50811000402800820c2100002040042001043081080081205243080081042010082 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x00300000000100308208010000414200a00000004300104014730004004000104010000310200a1850c104200320308e1821022871010851c10c80c01460810810041063401c00830040000c109000220110a1c228000204908404234d04200404300304100400110024504000008404100404408a04608724200a21314304200a0810c804a10000204104b1c61410420400410841030440011870800050000871010031000410c300500124118b1000840800020041800411450070050000871c20000400800801450c91030412854093800000c30800020471040c40450c01011030000800401080400c10420420030021102080000020800023811862431810c000b04d08008304b1031050450820042040451010090401000460083010c10840c01073410410830020c11850830420c11800800821020441420000800040901440000830011c10820061000030422470000c03c80060440020410410800480001400c00800430c20010982010020010850c40800810043c60400c614204210014204010104a00108004004e08000020400e2421400c300a1810810800410c21000800412410460020420011480412061020530c31831020801c00823041810020010041401010021000810801000820853010800400070020000c01040020450800000840800400400050401831030400002480400810c00800450470410061421831815020c40000410050410c01410040800040400401000400400800434060c50840c20c724d0412170024021000021c01020830800030c10c40c210100004204a0030860020071c11c004204d1850800840000400011c21c20571480082070800cc0823801060c00830c20001862000800c72001c004204108100d0c004008200500800a0810cb1840401058412433c20020000090016c01c40401070c00000411020030010030c50010c03010000820481c10460430430450c10401c008800114b0840000410800001401020420401420410800020c10040842800041cc0c01010020070411011030880450420810411c00001032410410c40c00010050801440810402000c50423030013460440400020840810c00821c108008000308400010204518604800008404208f2870430c00010020010051010c40800801810000000850840000000830440c30c21050c41403001415c10000030850130451401800830820c10000431c004104200e0000831040810010410c21420800413810000400420c90c20010060490012080c615600314604000a04104308a0831910874811400c00020810040c20400cd1410010810c108214218100108324314228508400204124214000004100200c0400001c00020020c50c32c40440c00820820411810800c020309104008708104a00804e1011000870c11460c70c10810020000800480c02010030c004714504908504300904310220700510010004114624100a0421c508208834100200414804108410118a1020c60c00020c01001c10090070c10050440c10432401001050010050460030411c014b0400070412820841060c004204108000f0403c10c10810000020040cf0c020b0020c00c10c10000052421800010470c00c00010440840c904100014308c1820832c12401020021001820870042800430000800400442830410480c50471002850800841010410031010022410410400870421020840010c00040c80830c100300000304128008504500c0010001832031c704104400118100004508014100004010404a0041801401020410400420c00040c00030821420c00004010010050040040c204424704004404018d08000708108018500100100108a18708204404108010114000d0400c500b1420432020c01043440860890400c00c400128004100b0830400810810800410421810c10010420040c008904500238408000204a0440470011021001041020401030cd2840c208414300c1010401000840c00c20c00810000000001041c000010130508418500008300034d08114b0830402800401020432820020000410471420091450410040440030441010c90440460421c004204120310f0410810040c20820800401000040820870030000890c40000471080c3181000080
      (Nat.shiftLeft 0x0810800c304708104a2801002840422800011820000023c00c10c45011480000450c004208520208204d0000000021011000020c010304001300724b2000810c60470000050c004804804000110104300908404028514400314314b0c62c00400420c20451000020c014200108700200004a0c00831000040000471861420020450811c21c51080001c50851030c61800020c11400410401c000800200100808004004504610b0080cb0080c540000008428818108434104d1c400204208500004108a10004100900a0430c10010ca00000000514108624a0491061012531801442410c004108510204400108204209304018a0400420800021450400c71420c008100500104d0400001020c21c40800880010830cb0001010800400c30040810071c10450870031460880400030000411071020400410800811800880030060081c21c21470422440420800c00040400400c10800c11000830880c020108204a0cb0c00c514604300204120100100114004100040a0000433000412800800830830412800400070010021c008000000810804010000008a0c11510020820430430004821020841051422890412400400430440420040041410c30002810810410040412c03013c40830c010208008a00909004210008a0000421800000070820011812410000021400c10c80c40841452010440000811850410020020022820c20c11010440010010410840460051807410452430040840c40000803850400410050400850823461441452010080070c21811020000c10071801810c00c70421000021400810020050842400426800c10400c50031c014000a1001001842570820c31011111430851c01c71440000c10800402831820020c108014200210118510504408208c0c208128300e2850470031040420841070011820870000492438c30000450c00830c01001840412030060c800420010108024000624100108f0000821001040c30c12451031070000c108408204109c0c00011810420401080020400410000871072440040000010070c00020415c50c100404b1042021010402000410c20401050c81030420400460822461800400010450c40010002010400020421810801081800801461060030820420020430810041c404a0401070c200210b0000050020450ca0841c90800570010451801831810420401480410031410001c40820810010c10400c34470461430010c30c40c70c10400060820410c51820840c50812014410420000082151c94000020040810801001021002800015001000010814800000420401850840082410800c018014228508c0860000821410090000c60020451000c11920c10810800450060820420000070410842820420c00031401c108614101a0891831010820c700000704408410004108408110000008100518004308d0420000030410041081050851400412020010800000c00440090040040c50450000450c01c20410470800c50011420810051820832450420040400061451011000030420022c01811c00060433c400a0ca0c328608004308800000000a10e0800c00810413420c20060421400410821410001450031000400020801000012400061001841c024010010214a0811491c50000810ce04004000004f0000c80c30401000010c80000430820422010410411421411010870c00422400c40024c000b24b0004041c40402400c00010010050c70811420000c314e0801051c20c008100024404209d3854c40820881021060c00020001830820420401000810400020422c30010c224108004400308104200000008e0441040040000870470420442400c30800011c00850011400011020830070051010050c21814411812430000421c83040071800860810400410401010440440000871440821000c21070410c11060020400c90020020830c004504000e0040022021400810040c20800900400420810ca0000441842500040c20890870000050021010411420010000410090c60401480c11821970430030451071040050440001050400020031c12450c300114000400004200510118114e0c008209004104208a2020ca0410c3003185000045089084456002004042014000003004042000041041042282 12288))
      (Nat.shiftLeft (Nat.add 0x0001480020040401011ce04218014d18310408a0c200104701c0c00410410800000960800010810810850040400860c00c004004210018110400009120800f1020c21c30040c01c01050010830490411ce0440001800000060461050003860070421c019700b0820c10000c004018504210100008514014810004a10210b00b0840400401010c12c00000c70020801020870400810440c200604800900a00208700104a0460400400010400450820860090450810850c100404100404404404204608000b24300000418008010008b0870820400430440c31870400410010470000820914000440450c104b0401490410400c508008104128408b0c400a1815031441840020451051001010412440000430040010400860491ce0010021000c10481020811050020000410810c50410851801c30410430460410001c21870421071431c20041400431820430490400020801430cd14004008200400104810004308100610204118108200404100a0050030001410c600418904004e1040c110004000010110504000008504454524208100300100304104408204001408400118204100a08100108700c00128300600200e0050000810832461c10c12c02c80081020c20830490890000811080020040010c13440871873c01812411040411011462400c018e0051830021010824041020400080440021070020452400c400110010314110204b2400c22421801c01001401021c400d1801030070020c30000ca0801010430030460470402801c204100120b0800430020440c10430020020010491040c205134504008e0810440c008410110208a00600600404800204040608308104018104c0890800400c50820800400040c508200110140304004138004a0040813050410090031830020c00c10410021851420010020031070420400812020800c00800020830c10010400420c42000480803400c024100008c00000000408404418210008000420104618308220a0002020070810410021c31020450050020c20c424104108500a00504d14804304210434100b0410410022400800c81402800901000010841820411811021802c20050831c11070000871450010110000052000400400020811031090010051440452c11c40420c20800020020404020421020010040050430c600e10204214008208500014204004200708410510004d0440c10c10c00420471c11800c00041000020021810c000e6c20804c40c114a0060c30843450010000454834060085c700100120100224010400b1020482420450000410cb00200008000610314514414104100a04700a1c10060862000431400410440ce0010850810030450000841000021001400c12020420010420020421000c110234b08000414000008008010400d00108114b0020060010c200504e0c91822860880040c200204400208328100018924600200604014104508a1810400011000820000480cb0400c20c508218704b00010414000110118d0000420c01811020820070001830800040c00800841440c20450020c50c414134514104304208800008704000e0000040420410001000c40410010421050062420826000940c31010070000c10812470480021010c004004150100104110008f0400400441400ca0880400ca0010000000000052040032020400051010800870c11810400400090100010800441930030050000010410511020c308208300000a14440b00318a0c00c30c104408524400610124008504004208a0420800860830801431010430c400420000400114104505104000004004000004200104900b18408200e0cd0021430c00810021834000880830001040c41092010810c10010080473010081080020400c40420410c20c81020800050800421020411020402010800000020c02821001c60000c32011001001571810401400810430400050c50421c21031c21420471000400c20010023c00400850c000400a2000020840441c00420810800c00830c10840410410470820850030421000010c00c804a0460040821400420070040411412000081000c20420880841812800801c00481401c00c000910400300808008b0400000c00c00400410020810850c0142102140041090042080
      (Nat.shiftLeft 0x1430441840001450461002460480811c51803070c70040041010c100100100004310101d1830020020c70041c300230110608500018408904100e0510c00470460020831412c514000408f0c000528110014100a0430441061c00023840080400450020440c30070c00011810461010000802801c308008004714224100014108110b0820540441480c40010c22440803801400032401c100a0800810040030800021080c20c804214414004910400321404208004300404404108210808200a0840060c00020020c50010010441c10470440400450c100a0440c00851000401002c31070803c41400080c01412410812c10000c10410c72442040d31431481401c50ce00008100108010200714300608500800120208008c08204e1830800c30870090010c00411c10c214700a08a0060000871052000410060040430010410850830001020420470811800450000020051021430050000030100003010410452c40870052050500430400440400430ce0006420c10410020440402800000431c41c10001021021020891140850040c40040400c80831c20400401011820821010c24041020080000420010020001c40861040002400020010010401c50420041031401410000412422000820841440c21060c14811c20880860081800800410001c31031c50000430040400010c80000401811820880410000410012441030081030c308d0c10031840000490420460850400000090510410c01001820430410c00441010421810400003430040c01400400c70420070002800010420410c008b0870490420020023010420810010460420040040ce0c200008d2000800c10431080841831400c00800851c100200100320208100408200014210008104238310004c0410830440810410401000010010470820080423450050431010800830431020402041ce0042030020480820ca0430c20420c00c10400811001082c00800450020070420400400001821090013c30c40022000c50040820c70040000000030c60410890060831870c01820411000c004000d0c20812070021c608100408524d0c43401461420021060830021810861001c10011c00401440c70820c70000800080070410cc0840050870870000400040881491861c71440c00880400410091802820011000800031000050c718100d0000451820c20c00420401840491020471030410400810c60020831020940821460800c21000400080841411450401040801ce0410812400000030c20800010030880440c01442492c14041820800000c100008418100004100108608208010038e0441c00c20000822c014e04708104710008300d0c00c40810410c008204000100a00b0820080821001000000000ce1040420c23011c504220a0801842460030070470c23030420070010031070c00c004300a0000c21411831841820061050021020c60081000000050420472450c10400820040400811000c20820021810cf0820c30071410000011430821803021002051011430002002020000802400c80030c104108004518510718604720304b0401400010411400000800420000410421c01470c60450431002481011c61c00cb14104008504204404310418404500704100d1000c400e0480400420c71ca2433040020890022450420420000420030822841400000410420400800c32822400010821000c324200104904510204204214200208214608404a0440810800411070030862020000810c61c20c110710020308a0070010850830051c01871010c43420411000020410831050c100200a0060800001000c400108200308601f0430410803801010000400000002001402800410421000020c710800604104008000708200a00204000914004b2020490c10410800800810c10820c10c51440c10010400470440c10410461480402860800c100100000204300010214408904111008244408524824704e10804104828600708408e0820400010c144600404100208804100304004d1420002c134404300e0050420c20000400800800400080022810440431820000c01410c21020400030430c20020800806041810800461410800061c00810c30460810430450400480060031030c11000011c11441c0 12288)) 24576)) 49152)) 98304))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 0x1c010414108108100410918010218e2820050810414410880840471410060812420050800000c00030810c204100200104b0850460870c40012410c02870001c40c104624004818d0430010010080000000c004018004420304804804114418018004104110a00604b04000104b0000014400400ce1000020011810010860840020070020c010a08b0010420000c61412420001021820402000000c01011000000001c61031030480401c70c10440c00001cb0c214008215408500314200204015a0c10820020880850090010491020081440020450032430400c00000010041090cc1820c108008800700238004100004404710c1440400422010040030c014410118218a0413431000090881c810204000014150308104328400214024804a0451010811080010410001051431421400440810401051c01c000308808604300918408011510010404e08508414a18244100538000404004010000018020108108c0070c40041c10020810420810810800c104404c0430010880400800010010420400842010c40440842800c20040c20010820050080810010400420091031400800080480c40052400021c40020d10c00851420c30490400450420070421020c00400040c20400801820061020020481c00011821010801441000010041010420042000050010831c00030c10c00020051840040010c00c40021400801c30ce1410061c00130c10420001022470830800c21410870410c000000a0820421c00000080810421400400c00441000540420802400810051482480c10402021050420c72890100c308b0851461830880820410c220304410000c0890001800081c20c10c00010850040480400050010c30820002060860020820820452800420021012030c22810480010c20041470011000001c04c40410402c20c50400c12c500304504204600300104300120e1400860013030c200010000208208708c0030800020442c404004100418010d0451010130c20480000432820d200410000e0030830440471000400810811420410c010108018a6010c20040010015881032800841c00801420020410020400821091c00000000061c20400410c42c01050400400430430c100a08218818300000910e0411c30881000024831c20860c00050820022440000010811410c22021c319f0430040400460411c30820432440061421000060400400071020c21814400850831c40010811480c50000820401400850c31400010400c10821810090070412804420021c00c02030c00841811c108200300200d00104304200e0821c010408204200000c0040c20040400440c614a0c51400890820c40440820010801c800114201504200400200400110b1800040c00810000020461080401460450045021c00150070800000c300004114200700300008110304d1410820420460420c41820080490830cb10934018100510704508000424000508e1810430420440802821c11870400020010990040001810010400430051000c200204404b0c408000d0861c000308908b0080410c00001c008218004004200300800200b1c218000410f00108004418200000004008104404118100200008200100004b0400470841021030410420020400830800440450440050480801010800c20412820812030031020450090c204a0022830400451021140452401000cd0c710204104504104708008008018508000030718a0812c00811411010430850811840040800400060c10020870820070400800c20001480c104310028a0c40c00400800001021c30c10410c50030c000500010d00804308a0040001420c028304134400000d1060ca1410c20c10011c10440010830c008500200000210504010010014000a0c40410010020860810c400814204204940000004408b10d3401c300108e1031c72450040000850411880050010800850810014020071870010420050810c010124d0011c000208200500100e3820c00400002040021441820c50020802cd0070820841000c21410812000880021810471420000020c40000000000410000051402421071822411002030c100014c0c00c30830070c810210300004208210018710000408108020e280280044082043000002480080
      (Nat.shiftLeft 0x1400410c50400410cb00d1c00881050430400c20040020050102420c31400430001041401540000491010811012000040420000030020c40502001c00002840800430010441031040040053000100000021420401031080410400001451020440490c00040c00840800010820410410800c91820c10830421000810800420021410c500000608304004104c0030021430440400431091440400010450c200908004508a08704110204600500d0000040812060890410802020804420812800c51810801420061c004204200418218234e1021411450000001021010c300100e0c02040022c11810c30470c00040400032013400030c504400308f2c110004404008224820100010014018108210700310e04000018500d0000470040420440ca0421470801c90010400841083c00000000400421c208108804008604024808010310f08204114340314d2070431431400410421c22020001c50420453010c018210a00518208100a08c0840010441000830001413c10042490060c104008d18500018708804d04100514100d0410420010430420c404301408000100100104408400110110200018100104a1050010011850020400810400452c218500108110e0470020480030040000441430801420400440001400c40050400810c61c11051440460821820c04050c00020063830831050010400800811410000c108100a18014110620424010000000000a0800420440c40501080c41c22400020420c10001c010a0430050810860010421070401410470020810821c004a0000811031451020000030080c904004500e1410440450c00840804c104004500004004004118100054a08e08800725b00d0822400012420c30c538200000210108008a0801410c010a0810410c40040501c01031c10c30c30821c00010830042460410041432470800841840050400c10010840c00c40830c30101021820c300150b0010010030430c01c01400020050000810c50421421c200b18419000414008d1010011811410400c21473031010c50c24c20050421810890401c00c50430423000400011430410000870c01000411021020c10801c60840801050802420070801401001080410870400150c80400c40011c30811832010420c20801480c910f0c70471000080410c51061910400011020810040010030401052800020d11421850401400810400000830400412c00411420c004b1000890d10070870841400411850000440810041440974040410c00c40000020420400c42820400440460041c20c209904400010208408e0410070c00451000040000420c01440831010860820c11021420800411933401820050800000400400011000051420c21431c204e14420310024000904f1021020420c10812480010422400421c70180c21000420011c100408414800804308404100408034200010000a0c10000c50000010010810010430010c404804004500508000008c0011410c10c10810800830000080040c20480c10400860010c024e0050c30c00430010080800c50820010040020010870404460800810020410000410410001440411c620014200200204020014200100208410028218700a1c024108a20b0060020430440410020801010010415020c02840030810440850450c40421051c40810440400000040c10541400812c01000010010020400470810040010000840800020c10401c12830420010471060420000040800c72850400000c004508000410018700108400300434400300000100004300114204000034004500204008200120320104404b1470400010000020040c00c81430820410860052440c60050050470040010000841421802410810021420420c02810420830060440801062843410420000030401011830450ce04a0400440420000880410930c000308210100010208210100114a00300004b08000208204110a0070402450000030020010470400c518600210000104400f0010020840400450c010200008d00504208430000a28204610310200000400504608004104200d0800001411020050cb00024008028a10408100208308404004c1040090800c21c100004200200008410e2020010c40c608a0810421c400404008004800a0c2 12288))
      (Nat.shiftLeft (Nat.add 0x04010c0400410000020401c00420820410050400480481410411830c40420800403002870cc0c00020030001430c00820820001852c020804d00334604e0810002c10400031421050060480812000830830c11840040c81001030410011470070400c30051410420000021040061812800040830c520f0420810c004204700100b0c000140008005028000408a00724408108100208800304000108808400b04708100000610a0431801000010020012412020080031c20c100000104420108a04b0000421000c238004d00114204e0400c90453032c00850855810c508104000204008300e1422811012840850870435030410830410053030860420811041011000020031000001451041061440800481030000041001400000c11031031050c300208100c00108800004008408104608104010410404c0420820801861410430421402030cb00040211404104128c0c10010800c40000c20880000822851000000010410060011c00000470430020020820410071c020228318508010204400318414808504b0411010080850440012420843060c304010210a0400010020840432450022450000430050440400402c110d0452430800c00000811c00c20841870020000822800c41080470010400c228320d5410000410810033011000810020820400c20020820800430000c30030c01002800011800c22840030010c10041c00cb00514004800004908001b08208d1041021090000001021011040000c20022800060820410522440000c900110000104214500204310200114224008404c0001404001014010c30010010801401040850420040800010c00830000400050104c30011c508c0840490010c104724004304210014100a0c51410850404010401d120108804000100202100300404b00110108a04004314d0060421400820040050410820830882810810000c300000108e0460c61022401805480c00030840801d710a1400440032430060420c31401000470000001801400cd0960011010840401030021810800062420870820410030070c10010840c11021420810c71c22801c41400c00840803410060020030c01850850402080400c10454000003880c10820401003ca08600420704808220004a2402c01c20060c20870000810000000021c708100104004408414e0010010040c00031023031820000032090810401820421c00872c22020403010800420c50001010021051850080042031020820820850010410c82440c20010050460041040003840000ca0461841c82051000020c00401c10020421001431080c00021402000c104200200b10304214408000108504600110300010104138300200204108400d20214104400008008b04214104100104301b0830051030820010400c10450c70050030471402461010023890412820060040020021041800430840851421c10440411050030010020081451022410800410441090c00c70c224104108918300340004000308714a0420450850800021020011470851030820c000014404110200f0010021140801000820400480810010c00011000410060080011870470c030108d0420010021820011040400c70451040c000300000200a0860020031020020801030040050030c00041000410c008010200108710204610000204900608100204104010500128204100200d00200204e0010810800c20030000430050440020430810810440090003800c80450000810480001000c22000050c10400010000830060c10010c21431403832421811460000000840020c12430021c20410c20400840420810020880020c10451401c100e00002108108000d0021800401440401c504400c1820020410000016c30420c02010820470011ca1400800c00822011cb0c20080030400010c01800482850040440410000810c20810070c00400430410820032840c50831c104520118010d04114200700010604a0040011010810010050010c008014104010e0821c00441400c220e0020850000411c100004400004d1400cb0400831400020c510210518a0c10020020420c60400400c01441060480411020872050880420440c20400830460c70021c20000810c50441482820075c23850010c02430400c2
      (Nat.shiftLeft 0x0861800801000882802401840c00000820011471050831410840010400016c21c100000008b0800010420041010020010410c300300404f0410400412020820420060031c004018204b00b0c03422080420000000810000040000490441010010430c80420460490ca1411410000c10811020011003060c71000060030c20820042000840802870410000941021c30c104400420008d0410410070071022040040c30410c01c20020441000000460011c508204500100108908214104104b0820400400010860820412c00c61c40440440c00400440441000500010c411514100010800104004808008104000304208750018104c10408b1410081810c00830401011034472802871000430421420051c42090c50020800c710000208100018a1421080c110304100008500000404018008104a0801010020400000012480080850461810442800410050020800000060450070850050800400000820c02400001020420050c800308110100200200100204400004004108100208220008a0870811441800860450c210c0441050011811810c22860c50c620818004300304108104200108108a0850cb1442430400c104004520020204004300104108d1c30010c00000031430810091810c40840000c21c31042420021000410420c20c100714404128200000000104b1481400000000c00870014011410810021401080012c500b0422420870031800c20062021400411011800c00400410400c10c200300210714008118208404208000004a00208704200110910224214104128104804514108108508414100100b0802c40420c00840000440c704b20114a0020010450010410871010810420411430c208b1004410021440c01c40860810820002c51001c00001401421c224c0c10810051050c10410ca0460811411010410000861c50010c50c41c800c0c80010030030031010000c02851850000402030011820401080820801041c91030020810451810450430435c00410000830c00020041440414000050420001c00d02800820061840ce00a0440402402031ce0401452810002051030c81401c00000000001822c20080411421001440870480c514118134034904510b0431801010821800880021400430400421031800450810440022c404000000300000108100300400a00108518a1020421c00020800800c00811030c50400050041450411001054861000410c818d0820450011851421411050c41820451400c00c20841030420c11c00c30820440810c20002c10020420440870000810860870c40000410400410431402811430820032020012000840000000420020830c00850050801c514404a0810433ce04b00200600108510000000300e0002440410410c80820450030050450070c904204208200204d3c31c10811410441000020411c10c004e04b1040c10030c01830042010862882c00840020420820000c20c50800040010801420410040d00030c104b0010040411430402821450021c008004220008408404304214150300d04338004404018325134818004000034204d0430c60470c41811880c10030c90020000887400452420010020422401010041411800071c01013850c01810821010430861870020411011c104808000814100108708a0c80860070030010400010060000480900001060840c31c20030400000420c40c500000404424004e0400850040000400c20400011031840400c30021c000a0410061000831020821081021490810041102800000840441410000410020810410010850c00810410450852430813810481000000c100310300118018708204718514404604100318304008d0010430c000b04004004210000410010100220108000000800d24004004604b0800044c100d0420421411000440c00400020402471c02440401400c304000100214200a10004508204000500109120800114110410210224220400108220300608010108200100218004018920204d00d1081440c104410010508410500210200404400000108100108000608604208a1c01410850802000c91050010490c10420800821430521030810810430490020400000010440c00c10100821040c0200005106201011042041048181201001 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x1000020003000c00010821451c01873400000020050842020843841d42890020460010403401871c304a0460000810001441432420400022480420400481400cb04104001c0001011020822c100104b0800410450410440000430000040002820810011431011011020c000510800000904600300a1020c60c11420c10400c304508410b00410104104100200d00410504204b0830c400404310004008a04114008210500504008704004000000000a00e0000430800040420040c10471442420401011020061010860c20470840420441010cb0c604514104b2860040860144400430490010820031c80040c008110c0020040440cb2401430820422c30c20c614704060000004b18008610a0070930020c310200b04120200e0420830c11c80070461c020000204024008a04410a0850440000031820cd10b0860411821430460452c62420081002000811000400450010c10030491410060810043c50460471020c20400000c318109c24520000308004004204028020624c0040051070030012020402800020420c000a08110d1c00000041c22810040031c204110004410800500b1811030400020010802d418008104200d1420c72411031001041411c11c20400c424104224008404a2511812400440011800020812800070430000830831800040810800c114324400418020414200204410400202100004138108100500014a3c41c40831810010051810400810800810430002411440430060070810810c90003442cc0c01090400450850812001c31021010840c10800840c20850802041480411800841011450820c304800014210314110214900430218204d1411020440460430c010410728018004d04210508004000118104204d14108110000704318034210c0020c00440000081460000c90460820001421c308028400114120324004e0010030410c00c20c604408104008a0831020420880431040070420860c01c40c10010020010560860c33c30020822040060012811000410c70c72000000000010481c20002850020000010891000470000400000420c70800820c000110708500200a1c05040830020402800000000c40c100404214020200200000108e04110201c0430801830800064c50c30470021c20c208310218408b0010c20c30850ca08104340118b0011840000881050800420030450820c300404004404c3000860801400012040001430010001020000800020010840430800021020050410811c10031000430001400840010440440030070c51820440430830050c200b0820000870040481041400413000421021410c31480420400c108500304e00104f2860c02080020021c614004200034300100204000210c0011061060831010460001031c00020400420c00031000440001853450831410811c20482431020050000040c00c50430830010011411000003010c60810000080c108700d08014004308000004400730210804008504118f0040470810800441000041000001800070000412c21020c51041061840442000031ca00114304608d1020420c60000001452001411031420400410420090450470c02c50440c00821811420430010c00000850c20400c30010c01810021000421400c20481012440421c00040880012800070052820020470010400060800c20030c614105408110918310008108200400400120810304300a08300200304218920100a0081030400860030810440c304e1061490830010c20821041400012020422820831041c50480851c004000d00218900300410d0412420420c33830401810015010813410070410c50870c70050010ca1431040000050c00020000030401c20c300004000408430304704000254d0c60050440410090830006850c21031842010430c00001c10011800430810c00020010024060c10021450071000c118120804408418000510504204100410110004b24504208508800b08120b0401c00400430c018100300508d04100014404000200204600304140e04800200005008100000400d0020430030002842c51022841010401820400860841c410004100808300d00215714000800000100404010304d18208d00a040008083000147181084140000040100108006005
      (Nat.shiftLeft 0x18300714548010400d0030c014b1070050821000410c208000410400700000d0020010c04830822820000c20410c82400900092c10082c31030401c40480860412c500b08004104e0c61020053450030800000410040400000c40470470110810400021831420030450470400450010420870c01410020810d70020862820001020413450c10402870820011842c00400821440810431420021c00410051810010c00820010840810032812450850011030010053890ce0010c604d08304100114000514204000008504724020300104100810508310104300a0000440041070800820400c40422050880400c504204264008504210400a0820451051401020852c10411c30401420c00831000810c21001070802c814810000804410000110010000518024400000008010000300010108000114800000104700008004200e0400501042411010021c32020010c30820400040400020400051421842011400c30811c70440823020c314200b0820000404400c100408104700308308500108100118000000419204124104104604300b04008108004814100238000804004500200108208300600c0c204d1c10c00481c310e0860440000c60811460100020000cf0c10050810440c00032030070000800811430000031c10c30000c01830400030400800c21810820011434400c211000200f0c60800070c20000800c10440000430430c100314a28114a0460421410001410441c00401422020010820830452080860021410011000c10062420401042011001800870041c10041c014200100400504a0400010c010008110b0850841c00c00810422481410080000810410020030451070440830031020c720004404c1051c40400c20410421841410052031000c00461850832090800450420412410c20410400c21c10400001000020810841400442820410410460812030020000c40040e914b0010470400400400c104404520f18310010004200110008114014308938608408a1483000c10401010071050010001030822000851465020820840410040810c70c404708208804604a0080c20810010800001040010010020410810c000300114d0811c00421c20800830400430810c01001427c110d14104100104200014a0cd0080020050450812400040190400030402440c004a0430400010070446420c41800410400000430420410040410420001810031010810410401c20021410810021820c00420050c800100904020219100504a0041410c10012140010c20c10c10030820812041010421840820420850000420800c110e1860850440800800060051c214400204114124400208400804808120404b1c10400440070420c000108224a0401011411c804004420404c1400410c40801012800881ca0c50001010001831021000c01012820c31420000411052441020c504508c0022411070c004210000500200304200500a2812400020090000020402080010010400cb00018004014710908510a0430c40000050410870460860c32810400c80410830801010420842840834c330105114b1450421050440850842060000010010040010000012820400020810000c220c00500010518e0c02c50031811010830800052850801020412c020008004204c2801421010840001c20000460c10c010400030100a0403080001400010801030000410c404300a1800050880000000c108000208400540200020014404908408010b0012851400120851481c30400c80850d44432c10060471c32c208200324518d0c00c018d0800811c43420c114704214318110500000308300008024108008200118208604004a0020450030810820c10840020001032000810c00444010040c104218404000100008418000b0000820001401400450041820c008408214104010008210348404000000814a2060430c000524d08118004110004118500004104314100004310300704014000508204314308104104108104010a00020510604a2020011000030010420c40c00450820470130470020050502001050840c10020410020020850400812c00046001850400040800431440440040040421434c500004300244004304610700004200100310418128100008410800c080081 12288))
      (Nat.shiftLeft (Nat.add 0x0450010440400010030080870420020820030001030870061040420440000070062410001802430c20800460020000411020010400800c20c02411c31420020081400c21401420020c10410041422860460c20c40c02020c100400200000900100504108804200100808508004104110028014220004e2c30021401030c11800830051803c20420010010401842c20050000002031020000c50010401480020060850070010040001c21870021812820440420000022010400410c008200204104100308408204110400305120001004100000500b1040451890c91c21810811050024c01830830c204204b08610e0060830010c00830421430c40442440032c200814218a0040000861810420c00470020410940000412820470880450010031460060810010400801020021410c40c10c00c004208108310108004e0070c11411001041c80821c00404c10800020004c31002810c004014500804304704004200e1c10810110020440800530411021c00470820040000030400450803840c104004108400910304e0810041040002841c70011c328008104418100505a0410820c10023c010304404008410200008408208305404200004208204104200120300100300100a1000050400010880840411011540c31011020440410010880c40c008404008004418008208100000004000d0072480830c21410c13450400c10410000030400850020831c50010800051c00470c710008808e1450032810460430c11000421162400043800810820400460810000ce0c004100d1430550c21c014500004b08104e0880c00863431800001030010c81c42801013020850460801c840010000528f08a1820801801830832c20810801400441470020c300f10204000a14000220004a00200104508200814510528300500114110000a1401440070011cb0850410811010801014400021010440111030040001801020400c90400861c70840420c20121440c008214400200000564504400010100104008200210700b00210200018200e1c30000431c01410021010011411000010041800412810831822052860820021010c10431410002820410000801420c00c71430c40020900051813070410820c40c90000c80491830040021410810440452ca0041021020030861440001840c10c10810010420030830c20080000510050800161802410810822450010840470810002800c11491c11400c31072020840810421410400801420510042420010830420411810830400800410430820c104d0020810461010401c80401460411423410810400010030020031c200704100e0c00c30480020c00c80800c50450420c400004010740400418508a0000c22420830820080050490c20401010432c008018405300604604204020a0421c40c22432400021c808714108704010210504204d00e38e0840040810412822c50060050410040010800801410000451852410800c10800c10c508108930000004304100508000a0090420040061400880040c310400205104004220004328008000010208d0070420001040410080030030401040830c10450412060020400c42001030c30022011870440832020412831c20440c50420011800060420044830401410400050c000b1810401430402810450441000c01040850490400024000420400840841011010082c00c21020410870020470410820c10010c70000081840810410000400031011460c12472014010420000881452400810c50c508000b0c10840c53432420c11420412872840890410c000218a08d0401082912440420400c80930040450c40411430012c11801051000460040000422410020c30010c10431440401000511482000020430802c00013420000470810040c00c10020400000010c80890000850050800431021401800cb0430421012c05800c10041c51091052c20420410441c00020820020840010052020000841c400100110008400005608014504908014200200100714b0040900c308520804808a1c11470420400020402060c30440810044411871810040c50c620008d0422863430c40420800080012010c40400c000100008204108030004b08008014204314d0c7004480182001181003001083080
      (Nat.shiftLeft 0x10010300005318b0000420c80820400450c000310d0000c128518310108200204208204010400004000800104508c04114008100b0810cb0070441022821032000531c00440430413022450410c01c81010442810070c50450c000120620308204200014114804304500510114010210b00900910600304300518504110100004710300114200b0801000050050410001040c120324500d2001c21004c10400000021451c004610010100540004a0490822881c000400204104224b10804c0401410030050010081460410440010020431800c40c31811421850000010c000200510400f0400401854010050c31841810850820840010c000104a0442421011810c00840012450001440000031061020c60c51000c40001400060480822c51c50830441412091061441400870c51000402820000450c40010000052401040012c80410071430c02801841010c51c30400010840040851c200100208500100408114b0400c50cb0041811420011010c408008a0cb08410010004008c0000c40000041851460431010c108004320100500604500608a1010c415100400b1440010052c118210004108004800410d0c22020450012420000440062020800801011022810c01c51041430c11440071880000803130050400c00890c30420410430020000010840000810c904000404404600118200114008404104208404218010110410004a0c30810020870020082041c008200240400004108004400200000109000e14100800318508304408d08114000604300100100110020110010604010d0051420c604400900504308104700520204a0411491441410490041010071000c00c92840870820400400451001053010020411403c00000000c90070851030811000000010c000004118500204010100100104a0420800411410c90010040c00802400400820011821010000871010020060400c30001420004020052411c02c11010860020c01440430c200100a0c028210104c0070050000820810480010470002421013810000c71010020810001040510000821820000001040423001800891810010050800802061036040c10830440050cb0810c00471860000810c70000051021c00410040840820c00400000811810c00000021050090c03041020c00c50c00010410110440000450000c100a1c02001834c40452000841c40c10c00c32451011020810c10410110c81840041070480812040c70c30432440050441c400714300018010108008210410004304010304104000000030a0c00073461011810000c00840050c100d2050091020420070c00401882400c50010400050041061842c00880471000820400840410c00050810c00001840c00420420c00c11801840050450000030c11c00810400050460821400010800860820421c00c100618004524020308104104100004210010510300000a0030001020440c14440090020c50020000820001041420410870c80060400c30861020471c008025600604608018b5405c10850470800001050011810c32810820c20030401831010424c004210300104000000400204204108218d1401030410832000c70800440071c400e60508004700200004b38000024b20404104200204208004108604a0c20090010020450400c00810c11c00010c000450700204128004224508300018d1040010c40810850471000051810441800c50400810820400411020400420540050830472000490101810020871c144520024010208208a0403820000d614c00050000208100a0020001820000030860c41010031000c00c10020400432040810800040000410850010c108e0033440c50000871012811010012400811002020410c12420c31460870c11060000820110440803030015440c10c30413843012010800c30000c00010060410402031401401001021083800020040870413841c10802000050440420410400010030090081001c10081411801030050c208908404d00400120104004200a0000050400432411d40800011070410070810040420021c000204100000104418900b0c20010800c70492c21020420800850480440451c11810440c61860ce00004004304000308d087041088200002104106002084081040 12288)) 24576)) 49152))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 0x0840810051400c020000304710744510508300700400104a0070c70460450441000471ca0000c22840830001c000004004008110008100114b0002440801850830cc2c00c11410470c30010c000a04004e0c600808e0060470050040072420c00820080022801421030c40040410400843400040001011030810011871c12020060410440000461890440030433810002c01430450c01060c10000800490c140000014010100114400414b0830c10030400420c00820c000200b0c00810460060000813c010500a1001c03440011c210104400000000108214d0c20440400c11012411c300010218b0c400d00218318a00010d0c31010c108320404e14308018014214240104100110008308b0010000080870010090850800400422000050000c70000470c218514528b1410c10000071020002800801820401c42441030802410800801400040020020c00420010000430411810410c52810c20811040020830880c408514130a0c50020010c10482431c70450c40c11c104804a0430800450850001170050410000021030800010c42430450cb08404508800000304200014200b0c10910041810c00050801810480450000000841c83050410c01450840410c00801002051410010811801040800c60010870420870810c22430422c03440c108128900800024304008900b0050032440c01420451802020820071000053470400845ca1830801450400400c024500204214e0810030810820810c70ce0880820c00c30c01070491011830c000008400d0430010080800c00410800031822800c60ce0c10020010803050c704308b0041030090c300628350d4401c40820803000810000410800020031820020440c10000800010020850070030470860030020453400000cb0020540800420010421400c30001811880c10440061050c31401410c10450070c10020002030480c20c00800030421000c804018400428104108204120100138104104700000e00d2010410023400451c14010041000030003cd0822020030060c20020403420000031010c518804508000200104720200004d0011021510000c804010608109600710304200008a0000c204400510000204520508401f0c10c00010000050081013070800041c20cd0011491060830820001801415441000010800550c000610120308430014204108300100a0430410c300008108124110638028a0c200320134000508b1c30021010020800062810452400420400440030401800420c408310808024b0500c214604c0011020410820010c10020011810400401030850450810020010420421401022010450410450450430431030000070000080050c50400040011030410440810421c30090400840c000d28408508000318500200000208010204510504004b0040c10401010030440060050000c10400000842801000c50400870800840c70090880410c21420c21cb0020480961800000c208720314408110400d0802022010410c40071c11020000810422011060000880800811c318708808518604304a0432c70010400000400810000880000020400c12c51000811c02000000000411c20050c40cc34700204400308014100a0430010c10010010c40800411c80c20400032810830060060400420010002030c508009200110d0030410070450cb10108004830118000404540a00000200004200500004a0411101040091410c80841060830440000020000804000010831032071400413c21000000431850420410060c40051c008308401004008204b1020c00010010061000810402440440081000480c00410430030420c004800010504f1cf0810820c50c10410c11c91c00810843411020030c20c408100408008104134a0850011021c51410551030400480473030420421050431083050080011010420010050c30c124020428000314910024228500210d00500800a0813850810400050811ca0010c10c10070031010c50c30080c000008124610208b0000040c00841460c20810001010c30410430431010c308200000508a0010030440850010cd0050001041000010880021c120014308000010130104e14300110b04110300008200a04300400024c1410403020c20c008508a181057040
      (Nat.shiftLeft 0x04000204210104210500034220008100004800014a04208018a0001051c104038200b1000451020511c004110704a0021c708e04410800205500708010304b00a0040c304500204218b00404128504418504110264b0452010810001850000c40801401834800820412050470c004540108408000300018104e0822c010004210a00000404008704d14c18004108a0020491061090810421430000450800c80021091020c00811830421c10020400000421410050010412440000840011410024c41071000c10811013852571420401800400420910c400b0820823011520450c00020d508204404304704200000220118300b1010010440410430050c50821c608004904004400010405300510500410f0c30408041800040800410c02050470880c410a08100108d08a0830411000c20050410c10030020c20030480020c11400480410000801011410430440090441c304300659b0001430840084c10010032c00011822050420821412c01850030041800401020840c00010041040421010c71010840c31000410440010c70820440c20002020430c30851c40010c11000c12810811811460421820901810401441000470423c41090010c008401910108000100000808114404300008708000a3c108124208400000305110400e0410030430040830070401801844820c410220810600a0040010000000c07c21000080440430c110514808000620004a08000210014900718000a0c00020840430430c000e0030c20070410c01c634d1040011011441810410040050800060400002040c70c008800c1800800801c10201450c00800450000001060410040070c00880d01411050420c20c20400432440420463000051c804010100f0010c13030800c15411001460c010a04304300110828208724204714500008610200104b04110400014304200004000d20104800304300204000300304104100000230204508110108414204008504800c08b14500108a0400830400c21810c500d0800022422c11410000430c20400421000810810000401020400030842810c500104204200010100808210504700a0400803083020410050050c014c44500410200414e00000108108108004d1010030440400050c01400020420400470840400000871410471410000c20470031c500018610035110400a04f08508718100020208b24000510814008004000440e1810c00810432000410060c32010810811050800851411040050430460004030440013030080030041c00461810020000890012010001020000040040400010010442890c50400840050871030c80830462850070c00890c10012c70001020400000c22850400410020810021060c10450001402051841020021c20030400020810403801020021010030001400c50800050840010400c40850010030430430430020450800510420840011801811030800810010821000012011c00000460032000040c100508a0060400400800810830c308204104910900d3000450420401530444800830c01820070040c20870840000021000c30040c00020c004100210200004200518214108000200500100400100004e0030010800411c01820002c400000508508204a00b1040c70430c01030010020430040c110308b04020030504e2800020420c208700200100200014014008c0440061c80810411450800411480c11000070841820801812830c40042412cd0830040400021410c00c35020041001c10430c50810420820030450420c000600004a0030c40520415820420800d30c20820800010420046c92830811000811401c214e0c10c10000c00040c600b1c008500a0840cf0020420010430450c50430c00000021420020000800450420ca0c02810001000c10420844c100208114301004d0052430410841451150840000820022820410400003440000071420c231c0020420040890c308000404904c0060020000000c038000408a0810800800490092830410430421040c00032420820460880c01000003401051431812441c50440411090820010c10c10060440020010c20811810410041011800c22401412411020811411001411c00030810030020400003040052c11841020402060401051c90011c0 12288))
      (Nat.shiftLeft (Nat.add 0x0c218a0800014022850c40cb04004904804400b0000401121121020840c20000000840c110b0001010040850010c10011410c000218204000b0c80100400c91410000441010420000400400040020000420400870000030003410c40410c000204914100704100240e1050001400800010840061040811050430400090c40430440011d41011034010010031c41060420021100800450855400031811c11080440090c00401050020880c40400400820c20020842010840010000c60010c10040810420040410820c10442c20081410831c32c700100204204024008608028130338804014000300500100104210104220704114010b1431000820820c12800400010070c02840460411c50850070c20c10800c61830040421080430441020831c33c10402421021422882c308a2810c41830400801000c524200134700f28104210010e0850010011042040c02c51830410830c100600108010304208a0001c00000800810074c00840010420c00440820830001c110d0480c70430022c20402010003c60c40830881010423c61c00020510011010121410850420420450051930c20451400010013420031840c00074430400c024414410520504110018200008300608104000c0480420830c10410420010012003410c300208700200104d14318114010000414a1c30420401802470420841410471040800042020840080810820c138200c18114010104300104304408404100708204404218250900d04008404108004410110108b0c204000208020114300410000104118008100820a5d40410020460030812854c10800c010100308114a0832461411841410071021440810440020000022400040800020041420020c21060420481090821070000441400811430c50060c20030010030030012810ce04004000108000100508010214100104104b0000c10813400070ca0841c408700020114a18004204818004e0460032480020c318500a0c000114208304718d08c08714008000504048018104e0c00010c10802820050061080000480c20cd0030400020c214200001209c1872c20471800820001c104100000b1050800440420022400400420c20000000c20810030470810801420062400860081020870850800c40441400020420c20010c31060800404441060070000013c200d00e00000500404100100a0000430430c01440c10801010020001013400450c008a10004008e0400040000c23821c80801d50c20021040011042420811020c20415c204310e00204204004a1030801001001830c80c00020001400410012030080010030020c12c804700208304d0880001041001400801430050080420811c10800c30c114004104504100004114700800200008b0042c50840d02001c42001420810011090c41452000401401c30021d82420450802021460030c41000820010000c30022000010000410420825032450c00012411000020800020870000821c11800800440801010060c10400010861020c00c11c01400120010021820811810050060011400c70020400424401c10421020050002040c21820c00c20021c51462010400c50020010071000410050400020c20400c000000d0c30440800c00c208108004404300108900f0420420070c30841800410c80020471050c10030820405800080c00400820820000800862c020024000004300f08b0010840c00042410000c43010820410010c600b4003400002011861c01010000800030880000000410000420c314b0c01020d61c00040420000800c62412c104000301d00a1422010080400400c10861830010c008408e0030c300f0841420471010800870040c30cb0c30c30410410850501821000000410040802820411420440891830002430001402050060000000c40c00870020020060400021011010420430020810c208400308518200a1840461401420010c020700208310014200000100104104018100308a0810010c10411c008210004400008204d2840440400400450030842850c704400004200300210210c0410c00442462011830040000c10413401400860442000010040030050800551040c80ce10204418230d00100304008318b1c30c02431080400870410000c30c10cf003
      (Nat.shiftLeft 0x6c60814010800cc0011c00830c11c80c80800050001000420040810410060010400410da3440c308b1410823400840080810061010030452830051091010071000430c41050422002001024021460420c008c04104208021404204010500200604600d0000c11020c02c00421c00440012010000c424408015c2400010421801020860420801c22000c50c10010c70005c11440400c40442800820000030021c300208c18314118600119700004a0011813410413400c804104108714e0401021420800421c52c40000040000c10420000c20c714004504300404100420304c0000071020010830412031830830c20020401841870021421c01420c304500000b1401811820000000852010810420c81400c40000430021430000080c00c81810010010031030001030c40401420010c50000c800100024204500800200108404308000104108224100200b0c50810000c204720b0c00000040400c12030433030000c30c010b0020000420450862000410800c20000c904b14318000428010000e0040c30020090400001840003000140c300100110100300104104104300404008200004508a0000590030820400c20400842020010000400810810400051810420010070420461013860090820010c00c00c004238308700500304200504210200408700808204204d0c41411001841410010802031421000030cb0000400000461841040000040c70c01810090400010d11030000052c01802c20001831020410822810801410030042000c90c20820c20010c104a2020440024030451ce0031010040430020420c30420000060030410003001c000300204a0820000012011010810830400c40c00050410000441410432460c20000c21000820001450c01020150c50400401010c20051820940c20000410c20040c20410890810430410c50400880880010c40452c01c304404404104100a0040052450000040002400000800081420401021810c410d0c500a2010820411c30801473421c31c020000a0020010402420010071000011871880492800c204010004500100304310204a10d0010070820410000c41800810c01090420452881ce0850c81431020470031490890060c20c018004100400104008404210a08018600000128c2051c910d0c00800810400820002c60040030c61820410090c20c318200508710124030400300b1012401440c20830010420020813830c400200a08020a0c01821400020d70811410021000020420000830040420082401cc20a08500000010010010018608000028600410104720024400028000104704008408104414e0851800400c00840821820c12481c40400031410800000010400050481820c30410c00420810c10011c200108600308308508508008000810410324808704014400808d4860020011030410421ca2810cb0c70011850810c10c20400050800000010401c90c70860c00c20850c20011030400842002c80000ce0080c40c000d1000410c10c10021003411000810420400c50c000b0450030811022c22810422c00040000c304a0061020031080020440070c10831870800831c10051050040000010051401002431c100e0000c014715c04c04205c0450000821020030020c104340100108010204110104608204104d0020010000830421c10c10420401050440440040051021810420c00c104c0441000030431420430c10032c524408204220204300704600104908304008000b0800821000c604a0000000011881000882400070c304604704104404004308518409d0412081490400430801420c00470450c50053050c10431470c70c20420050c114210308218214100800a54708310104b0410c00000020c01091c40440400820000010050480862dd1012801402010410ca0080820410011800881470c00820400450000404800100021800451061420412803900400c800514206c0831000040000000c80030042030090890030800410c83890450000400010071090800000080c200e0800420010440411c70410010800050810c734034104a0030800010c23441016871000410c02ca0810050800c01830010082001000440010820411470000400c50070416435c000b0c00440040870c1042043 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x0440c21c40032420430400800042c530030410000114008118404c04100500704510a00931508414100200204000d0467431811072020080041442000840000404170401821811850400072010411c91840020430c30480021401440020443001050c71010c10400831011c20c70800020450c10810420000020c21020071411400840844860420c71830000030032810020462000c00060c204408a0030410812010090800852420843010600070c00420440c00420c11040030420811050cd1010010810403800840100010070460860041850c11031001440442000c20422451010c01c31c40030440820000451835c00800c30c30800800c008228218110004108008108700804600200310005404000400d14104000408900708500210104100000104510114424104820b0082ca0080421400060440802400020820c804b2000020410c314600100704104d2490c10451001410530000800800881010c40c01400401050000041000420024c61010020010010411402000440c11ce0800800c00040810430000400530c02020411480020030c20801431810c02040010800004020c10890841401c00183010c10870000000410840831440802c110010638104000408408400004200600104b2812050421813801001010000030820c01c70871c010204400304e0573c10c01c000208200804300408024010220220010914c18024a08500610800e0432430011c00820413800440162020421402c02c30060010002420410020401840810480400030010010060052440c20010430000c22810421010810420ce0093451d70c72010c000410b2031000c00080800c10860c01860c01040000001020812490041410460000050010c22c40420820400c00810020070810420803440021c50090442c20030422401850820000c40071c00012400c90820500020410020010cd1160430020011010c90040c11010030051021800c00441012820c204304800434300204204800400014b08300400b3090060400030c30020410422020422812c10010441000800800801000421831451806c00c00450850000411030c20920830820840042450002000030411000c11811050820020810cb1440811001012080800c200f0c00430cb1820c42520021431471050411820001041420c20010c008208534208010a0040041852401832410c10850044043420410430801c20040050c70c51c00061c40000020400c004808400414014a0450820472810c71480010411040402c61030140c51410071000831570400400030c300200304300004300a0421010c700e0040000010002010c11000400460c00410041220800000420410c008108000218104600100538900414000008014d0430c120000400224510208208d0801410050810080012c510218000004118b0410000c20401010c800301054108700408210a1071060492420440020430cd0040802c30004420ce3041ce0010420c20420003422402012011080020020052043440410860001880c20041851000c14020060411c21000460cb0060822070000020900810400020821020440c114c20710108204808205004410a0ce0450030010411440000cb0000442040801851410401031880011480830010c408008014b0050030020420800410020400031c218708008100504408008300100a0410430020000841020410020080000820000830030470850440c410528210208104314d0c03401011430d81c204700300430718408634100710d14000510100420200a4830c004204400120104c0030821850000461832800440011070000c20430420400400050c50080411050c30c504000000408028108010100a20000200708214208a08e0c104a00a04204a00400600000200010008314220500020208414a0020010011820810401850440402830040860010000000010020800050440850000800440011060801000040420011c30023c010a0821050c208610014a0c10020c408200600e0020401432400840830050820411421030c00070000c20c12430411400031040810082830860031c10021010c10000c01460420411c10001040051811000430400c30432882000030410c214004200508400e001484044
      (Nat.shiftLeft 0x0820421400ce0c10c11020450c41020020010c118104108004b0821031012c01c31851041c51441031020421411c105004300324010304504604600c0400002c300b0002840400031800010000830020002061410840000041400420411020051060020800410410090410000460c00030410070030400400850c22420000410432040400c11001c15861040841003430c608530108b0c31811031470051c60c108200000420204504a1001ca0430c800224100054220104400000404c0c61822450830c23440400001810000110420801470001000840002410040c11800020470040810430410061000030021801020421021040c308234f04004220b04d10304500404014120b0030852460000c00011000800000450040161000001010c000804308004000e1000020090840c00000492801c304004518014000010204514000b28418100e1010450000030c40800020421000c00c00042010810010841c11000000410020820431100000053050010c33050821411010010083060450c60430822050ce0000400010050c20010022880821810020012c00401800020830470840c10802001401010421020c000204218408704a0430050030860000050c60000800050430450c04410c600004204e0c40c20c00840424040c22830401050401030440c30000490461040800850041030c80830c11400400c81010401420061430470460810430c00810c70471002423c00430810c00420c10430c208310104e0c20810840471001c00010430822420c00860010800410420c61010042400000831411000812400010801c20811440c00841031430820035421030010410c41c21820420c014000601344704200004100301300208710d14900130b1000500ca14404200514208c0400450011400800c12084821820c20011411820810000020020820050cc20208b04008304208114700314310300104504104610224104a0150410070c20000c30861061842052010410400820c01002860c70841821020c40821800000410c108000108508010100408008300004310010704010218000008a0014c00c11c21040000c20060891010800581051040c00060870471440872880000800040450001020020410020050c10c600d1402010000432c41850040440821002010020090c214104210104508300a14618100e00100008100218004504a0030820420c61480033462020810c40800420411020070004020412840020020480082820030c01c22420400081821450091820022410c008010400114a2010002c80020c00061c704204908e0010c40c614204700100200318c08328014e1460000410460400482420021cb0042000070020481c11031451040410400401841800401c00450020400400c01c10810810011820021070450f808010108300000c0c300100624d0c11810060c40050010860401431820020470431000030470c120c2061800040021050020403850030001000010000c00060041010c11032050421410c10c00401030820802091c30430400c43020c10850040010c04000881422404000c80020c10022810490030450000c70030c60050811410451030410c01410420c01022900410090c20c01000410031211034040050490010030420000440000011c10830c20000410021001c10040400431410c00420002c018304104300304c4431820c100100220000110004b1810574010842400c03c10010480801010011430030420c104408008018100d0051c50400080021040401030cb0000c00001020030800022440050000820c210100310200010904300a1820420020430420c00000400440840c10cd1030480c22060051403000421002074c41c204300508100204a0010440950844082400012080400000831410440420461451831410c00040040411c40810401001c524000704b0010050080020c50c51010010022420010030c50410471410c03012420cb0c31410401c30030420070050441010000000c00010c10080000420420000c210204234c0410012030010000400400823820c40c700164304404504200204000a0840010050800c40c800000004020608104010000300510910014a0001080010001852c0006000181046043 12288))
      (Nat.shiftLeft (Nat.add 0x0470021800c10000001430020400021030420000c30040810081081080060ce0c00871813061850480000440830c20421810400021851050403050861022480c00020000810411400821000880041441011400400050050852000020040860420470490020800800c008d0631020410430c60c510700a0810c00820040c13070c200110104008018100404808400000d08004720004400f00a00408000200b2c800101308304f0400020010810c30031000860810420c40030c204c10300308004a0c11c200500404214608108200104010100004008000114420500008018204e0c41011420410010400820860c004310b00100000400e0821420000001020440420c000a0801430090430050010060830011402000c20c00420c20400410c21010070c11400ca0452c00821c200c0c00000010000050420c124400308214d0400050c50c50c40410032051020000c400200414320e00000804810118124008004000208020c0442050080803c60c00001002810470080c41080c018204204600124200400408214200300014000204304104d0471831010c514104b20b14008305004210400d04000008308000208104414004114200310110124528a0820810820400050450c61000441001801400410411c20012851000c71830c20010460401010c20010c00490c00082000c70460450cb08704700008220408a0810001420000840c10c31000400431010800070450021431c108a0810400040860431010000450010830020410002c20050460c300200404100b0000c40401010820410040080000410c00001000030111004410c520000114628008708d0c21893470460400800420c40971800800c00000012000c30c71020801911421010840010030c30000015c10810820400c20c40830430030840c00870c10491800800820c41010081c108900b0460400021400870000c00800820c208200518014d0c00c62020420400820821820c90410420000015c310104600c08000704100620a1c20c40000400c00021831c23490c00000020020c32452070420450020410c90442881462460823880000c40800450141010011000c41420410051800410c00c20031020800451082c50020050000012422c90840c118218404000704514200300208100408600b0012c30400410440800c60000400400401801c01c00401412442820c80c130a2000010011450030812811410455c004900204300200509b0010031071d71c80841021010400830804470081010040410051040800002050000c70450410060420c514604508d00004808408718314204000204900000428300d10004300204210104028104a1000810c004208400018a0050810050400040030021001000400c20410421c008a0410811470000460c11c00433c21401441011400030450400400c54890810020020860031430410003850060400030050800830450060401850040c00010060420460410811060c20c028014005524000d00400d00f1021850000000810430010420c30001011841c00800c01840c00c02010431022c30020051c314b09a38404800004424028a0030000430820050c02c420118b0412841010051440464410490421000010c61440051411420002420420110c500000004b00600004a2010c00001000450cb0442020c60050c51081420851c31060070040000810401010021000410441c00410002820c71840021410430410831840400801810040814000800c41480411c90480c61830800020431800081890801832010000c50801801801091840ca1040840850400c70411800830c40410c30400c20c30450c10000450070031440c40c200a04004108e0430020010410c000904224410b0020000c800014038b10009000e1000040010c00c00000000453450850020400c10400400050411440410440441012831000062831000830800c10800810c11410840420cb0c20030c50030010074810800840840422010c00431010000010420020460800440c10002c104d0400440810062c21830430c020000204018008d0402880c00850800860830820130811020803400820000451541021030000010110812401000400c70060420411481041020453420000040c6001
      (Nat.shiftLeft 0x0450400820830431450010406420000800800412c21402440000030410810c32400400cd1810430400800020010882002070c32011040410010491c80401400410071400cd0061890802020002020031800010000411410c204514c0800021800410c00801090020012c21051050411800000010870020410010c30861010421400191450c70c11022c01030010020040c110108004430200400118150b04200100118e0801470410832810440c00c01181020431040050451500450420c004100208030210905704a0401422c12043000000020d100110220d2000000c30040100010061411c10c41020000801831001030800841802450010c90420c204500e04410108410010000b0063400440420000050c90c000600210014104128a00210508124824d0020010050c00410832420c05003c400004a0401020130c008000a0c704b0c10cd0420020402810800402401040000010050001092801040800801460cf28808210700000608100418304104d08110a20308200508604408308400910000400d0890451840822801440004812010810450410470400041461410030c01085820040c50c30400870440c10802000440440c02460810403c104b0431840412810860000081030893440410410000030440832d21020451041000801091010471462410030400020412800450000500810440020070020004000060c40022000070c604108c0430832420470000c20040810400050831450021c30430810036050810410860500410010860000c403d04120100214104400000e0c310100004004108404804400c18704200600000400210d0020801400cb1020001cd0000413c10021010000021420c00821410400830010060818080420420400c10810040010490c000010009008710010108e0400051c00860030820000820080000032840400401000830000490c00c70ce0850840850430850430000800000802030c20490083000020420420010422020860050072011820410000c200010400210a2000810081840040ca10200204210e0001412c00430840011000020411470001c10020840010021c30041011102041431021000400c30802831c700108904120420108b0c20410891ca0410460812460400400020400830c018104504d04400400114000320720108124104000508200a10204e0000c10010080411030010000410c510000200904010304414500000200300000204304604104c0012000020410420021c60ca0c20800001c00410420420802ca1001420021420820420440c00010840042c00c30420c308224304728508024400300808604000148408000300c0c00412426020c00052055070130470c20d00022431410830400000070001480001000020830c01840020800810ca14f04200208200100310d0030463881852440810870432031021010c01c10442420c00400c11c00033020800470840000010824000010430820c11021020c00800404400c00420800070020421450c30c210004818208724418009410214600100000b4090440400830400d42001010854010020031040010410410400c00020c40840880050410050810820c12020830420040800c11830431401050421000430040440410860080410000c00450423c604004004100204000b0451401402471010000830492420010c204300c0c20030060080821840c408020100308400d3401030090050800c20850411c10820000010c01420000411080c21410830001400c610a1020400c10010000c62810850051010480c60040022821811020520090050000c00460c00010840061800411421814100040021423064420c20010040c00011430422011000c90801830c11050c50810022000c234101500708a04200110110220110608300308b0c42420c40030040070020850c10001050831010410090010420082000430431030420c10410850041400041c10050c30810401421040400470440040000000022c10c21000041860000020001840801030000410840c400128400008308010300000008800104804d1042010432850c21030431c504200300204008610f1400840860010811823010010400410000c10000420450421020850801060c9040280083 12288)) 24576)) 49152)) 98304)) 196608)) 393216))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0x0420042820c40860812490801c30802c418a0820464040840812420803020010000822872c028420000304000104004200510000e08104014504420b0410401891080442402060c31821020440c10ca28104214404010800208404200d4520000440861c60002c31440420011001001820450ce0430850421020822000020c70050400812030400000000021000c01810830c208310a2451040010811041020c230204108000008008300228100304404d0c51424810c11430c10c10000020812810830020800830000422c008008e0812440022430010c30830090430c01c20010c70440800060490010c708300004704220004918108600200400038614208208018000000408800000408400000704d1040830080c00c108000000410b0410421c20c304010534404210e1000000400800c140a1002421440071c10052020800c00c10430051021cb0070400020480841c20810c90011070050840020401860411440430811410020010011080020892400402c100500104204118200c0cb0c50410402c20841c30051811000040c53001420430ca10410104120004000708720108210100108510000200004e0420c70050030050420c30c14020000800480470081000400830c71c10000000801060050464400470850c20092051010880020c00060060000441020000c02010010010450020020010421c01415810410000030491c10c50495800c10040820420402000030480810430c40862010020800410430c00000851010410000010801c00030000480414040c50420d00030080010c21410c00cd1440050c110110400200005410e08118304804a0c10422021000c334704110200108300004010400a00104008400008200708720004314000a0450010800400c30800020060451050020830c500a0801051420820c80830802411000021000050ca0001071020032000000020001000000420420821810050440800411020810410c41411000000445ce04408200308d1850840851818830451060073020040800090800480c20400800411491820c10010420040400802c208a2c000210904504a1000033060040c12560023c13080040400870820001c00003822811000c00030010c40850801400460ca3092450420001020410c30400010400400c40c204d1030020010420401000020c21440810c10c63020c300100110010210400508a0060031800400421040400c21080800822000412040000050010020801800011440440042410040420801800420444000080000451820c10431421000c50472401800420060410c70120c90440c008b20608408018b08100604718000208b0010060420430c00420801020401815000040c01400441430821010850402430002412410860410410002011060853030020862c00010410860c01810802020400810c10802070c01410c00080c40851400800410c40ca0010c118018508a1830420422c10800042020d104204908a0c00030000040010d40450414c104508204b00104100204008308400110108100438000108608008428008114200500710204500600300200b0001c00c300418700218d08a3080060020050430020040000821010820012830000410030824c10c33880420031421870c10430080031010c31040c20c21c21841c23450011011000800021090810c60c204000410110504a00100304308504828a04004b0401011800c01c100104a1870c50470000011810400040830020c30010003050080410850ce0811410c000128604400000204000704408600100018118114608a1400c40010030022400800400471411c50000430820810430831800812020c10001400003010880030010530c028508004500a0401cb08708b0c40000040471464440021010400841400831490c30800c00041040050800c30813450c90432041011820c00801050001410ca0803000461000440541820950010c200524220400028834304004200410004e2400071801020041020431050400410000c10020010cc1421400800800861521401000820040070820410c711108000200a1460810400c10020841000420811820400c80000430420882850040470432060430831101071410cd0c30c00400c02c3
      (Nat.shiftLeft 0x0400000460040070c71841060450411491ca0040c304300104838c14f1c00023041401051011020050010c00051000880420040810830810820440450802c00831810003412880800040870004400c010104148208304130714408110208410000704404a0c51400822c008308004404a0000410011010400050c11071c008104008000f0430c10010c100018100000914510b0020420090421400800460011010810840c40010c11040041850420450020430c70811810420000870140800050021830832440800450420c01000c10420c101920408114d0411470c200118610608628104600400100a1001810421c210218410404204514000100308040c0843010002801000030c00001020060c11020800821470022000030450c40c50010c51040060431830820030450400833050820871420c20c80440022c008004000a1c40490410400421420c21020800040420c40430420c00440880c51442420831460400c150210500424204d0000010040410411421812010800c01c71430c40070011030050023010540420010810000800491021003420010400c00020030431800011830820432932870062000810403400010c71011051c31c600210004e0460060c02420890400c700309714010104700a08a1461040040430450801811400c04020010002080c10011802831061020040400450011430830030050003820400830421891000c408a3400461040421410000c00430000490431441c228b20700301000504108904700414004010e1010430c100208010324000504604a1000400c00c800d0011011410400040000420030c30c52801400020410010410011010020c204200218204200810000c00b0422031021460500440880901c01860400090011c21ca1012450420811420441800011c504104540210814a10320408104b0800400811011070810861000c000228c0430073811440010c30c00010431440821031430481010402430010000450820400800420010450820c50040400811c00000c20060450c810208018100104824220414640508808210f0820800c12400420000c10050c004a2010800441070021020810800821430870000450011c10050c20c10cc0850001050c02050010480830481400070430c600018010d1430870071000010c80450c90440890861470c11400411010002080c908028410010000300000434000000b0040800013c40470410001840c12050801400022032030801461410410c00401023401001821c10801c308205100504108310328200404604024404308d0010070c40000410411031c20420800800020400c40c00461000401411420040420c10440020010001000010001c00cc0040081cd0020800c71021c20c000524000a3c310000000100104c0010010810000420c10c204104204100b0c20800030060411000010820580010c20470033010800c10c31080000400860822422420821873022461070c31023410080c03001c510200400000804a00008714028f0840840413005450410801820502c00430840450011c20810c31430410c00420491400010010c21820c71010420c22810050020460830020800c200504704208510308410b0000440831041c00420841852040843900020820821000c20430002c00410010441c10401021002400420020030401c218520000418b1800c300704000000004108600004410404b0810020050c90040440c418600200408800008c04a1011c240114600d0000420021010020000821c11000870430452c304900314204110218d28308224008b0070030812821c01812420412810810040411470020400c408508010010108b0070900052801010880441033020841420471010c50060001010002052810850002440411480440011c10031800810811080020430470000800800404d10003413020020013801401410660822c90c00002021001080400420450030821052080810020010460001c61440440000040410c20040423040c04c10810010010400c10810420440020080092000c00830081c41050020c13010c00460010c12820840010051820020c504b0440430820060c304320e1000c10421410c10422011021400010050c22470400cd003 12288))
      (Nat.shiftLeft (Nat.add 0x1400003400440050c01c01842020040000411421492810012c804900e0c10c00030830010400842402c20430831422091030c20c500a00b0022c20440800440c504000c0040010040422c00000430c000008504e04104120100010708210700500000008d0c408205308400104104204500210004c0820820c004204100314510108618c1010452c00811001810000800830081020c024104300200004304310100a0020000800020400030881011000011070800011061070810440000411c30c40820442040c20001000051020020000800030000830d20440012010831400c41410052c30861840050400800490412030c50400820810810030480850830c20420130420012081025c21000060c30002800c21021800850030020830c00040c00c00c11091030420c40870040010000000401400400400000010012020410090010451000800c00081000011001070850822c404000100100100e2400450820c10410401031470850022870141411460c00060830c00850421852c00021001001021000c51890041000cd0820032071c000010204504008004014004108314210110d00300000548004600000000c0811810400410020420460430811420801831c10c408100104400114200008a0c11410050450010833820842420830010020410830c10000851040421432082422440032480450810c30850000c52451410c21020c004200204300d0460431c04051460020830800c40000020040021120c000104010404008a0412020050040820051801440480005c10410471480420c50c101a0001440821000c010e1420460c21401020430450013410821820802ca04104118434020400400400c0c010104000208104108000314200704104108500300000108004100500400438030200108200610100b00020404a04208600900a2470000000010012020011021060474001000c20020010c00c034300504300504024100418100508200600200650044308125000200a00a0400430410c11000021420051c41010010820062840820c00020040410c808404314101200120450b0c10c104000014004004800218e08400308a0450011831811020810410c20030000c10c604504500108114104008334108108408214b0450c40431021020800001480060810010050012410820001910c11000c10c00010c60815410800450860410c20040020020040440410810430080802000091470000410850450451830410041d008101c1020002040020800440070810c20011020442031420020870400011811020440c52813011050411010022020401011000c000000a0020440011800060411460130063ca00224104140108010c0011c60010021c30c20c200600308b0830810c50ca00100a0080c30800430880c10000810470020041851470400020840430c200704300930318200700018300300304a0410040c60870820810401c32c50820401401881020873040c12011420412810050c804130010000844c0c00020010840400000441c20440410600010402001000450c20040800801840400c30011001880090010040000050410d00811820400020c20c20480011cb0c10c10460480842820000820190800420800810400c21400800420c100400120100304e1800030050021070820090830ce00508110104200108204000a0c310600004110008301b3450c02000c00440c20c118000210000600514a08c1810820810060440043000470010000c80820000850030c60420810400810c20441011440821070401880030041410852430410014c600204114200138104334a1000800441002462450400031001050430013830000400400440470c00c60881019c00060ca0871062410022012800400441030880c60050862820000410840432820020001420010820811411010810002c51c30431010021810400c10400441010001830d01110c20001c13080c30840001c10800c40000820840432c80010050050000420c61040c20440000850841000000020c00060460041c10421100c73ce28b0401800c30803040c00860c600120d0032000471400020800401010c91841400010440031802c00c900400e04a2c80400400c108e1c0040048103008002
      (Nat.shiftLeft 0x34500920c0400400400840421c00810800c20000420810480c410004200a0c21000410c14814000911820000430830050c00040c00c20020022030810000420c004d1820c41420820c10031800040010c420800a6841000460821010430440010c51c10030810020480440404841810843800c60824003030801031850050400491c70822022000c300700308c0010c02cc10304309200010204511400300b0410c02000c05c65030800400430042040830860071170040c20430020070430463810030c90000830001870410831816422011401040030c604034008400100d0041441461023030c22001c410004108904120700138804408100904000d00410308014200404518808900610010000d0451090c008210108e00a00904010d0030400800820422821410c10470c20400800c100010100804a04320118400e0020810000c02001c21010470010850c10413860000c22840800030000090011801420070001000801000c40881c30d50470450440c91403040910410400020890810400001c01cc0131033040c004f1020040820c50400850420821400830410470001c304900004208214204100104c0c10010402042570040001401012421030030c300404810504204314004318a0c10430021c30421850c43051880410c20c10002010401450830420490400450432c80020c20030000c000704308104404000a0870411030820420000c02800442400450010032c00881c200104208408000410b0000414060000002000872820420840001840450c10060431400000410850820562c10c01800c00c11842840020c004100320b10308104608318200304740304a0000443430012853430c20c000100608000420f0411400030040c00000411000810c32020000840470000430c40410020c02400411801402020c40000031020c31c300430114708300110308730504a0031400000cd1050400c200100408108728704e0c200a14204324008014204200000108100600004114118000105704114524620300000e0821400420c21090011401c20400cc00a0442020c30850800410413430850452010031c61030c10001010080070c30020c12091831800031090411c214008a0c60c30450000040440c214104104000604800214208b18a0cb0400802c40c108210100e08018418008a0800401820c20030001061030010030810841840c40841020010800440cd0040000400402040020c00410051c21c20801000440820430c00000831410025c00800c10480810030800480020410c200700100018600100414908204200a1021c104000308110310e0090010c00820810440c50810011812830822071840412810040011410420061801412020410020040010800081010810431021020001c500504400110208000208210404604900000004504008a00208308200404704500200d3840010000002020801040c50024010000020871802c20030831010451800ca0100010c10810051830450000000430030010c00440c10421810032c62050c21c70c20410440011432c11842c40002801800080480030013000461041430040800410040060480000000010801840020810430000420400420c10490dd1420060852430014040000402920405800450820001463000440c308b0c00400420020010431400011023040441800820090440020051410020c01051030100430870c318a0430020070820401c30010030064000560000420d008f0811820000810022c62c10420491020c00020871812810c00480c00020c20021420400040030462401c104004a0843440020060020450431c02040420450821820000c32020040400c60001830020411410440800c40c104204218024330100310000100224100900d20110000108a04300e0020052002000c20430420400400011440c01d404004008904204b00020418300a0010c308d0040410401011c604c04320c1c004608a1821420030011032034461140091470400840410c50820c004241004000228a00374000200300010e0420011080050051090001430021400442c000c1c20420c500200234110408004b1c70480410c21040c70430050c00410400020410820853420c3040405086000081243 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x0040021010401420051020030801026410000461c10420020850c80830412420050830402030c204000400004308d0c31010430400020011420020031430050420460cb30004910c0830401c51c40000822800010820410014030430001c120004110218004414d0c32831820000c11820c50051850c400108204104300104008300400020500100c18704f04508d0050060c24030c10070020540020440021811441000c900c10504304210000314720008004d08a08114e0460440070130c01440800443020840400c00020460040414060c72061450420830020c00420cd0810450030431043410050410c30420034030050001421534c20820c810258214c1000030800000400010090530c230000a1000410040020463030c008908000a0411050000471030400820440410840420401851c20030011800c708014b00128204004000108109014210a0c80400410440030c60020090041031021021031011070850400000400440800c41430030ca0810c20c11470c41060000810c51090040040ca04004300100810b04b00118d0540450c10413440c40c01831020401421400440030020800c20440840c00401000452473000c21821021471c30450031030430410000034090410014050000050433410800410470400020810470000810000010c00440811010400042491080420850072440000051820100c21800420400050c310004014a04104110d04a0030c31831420011430800810090c100a0800040811010460c70c024e2400810403010440000410401010820000000841010430840800861810040c20ca0d800504804000b0000431480010800c00002420810490800880020012c104610004d0012410c10c10050010400401440820810440050410800c508310008700328100720a18b0511021c00c10021440842000000c41450041010471410821410020c01490000410800400c804204330018304d0020001830c21010420021c10412c018318300014a0090800010010851841424c200128004024220a00b1031810000c30000020c104308304104300014000200710404304a08300108b0401021410820c20070012060420c25000090870052021022c21820081001c02410801450403031450410080401061040000090400891000810850810002cd0040012400003420030051000c10830020010810861c804100100000118000621a08505000008200304409504a0810010c30410061441020000c00040950440000410011001c00440042030061400422041043c30462010030040001010440c330404400304000208200110030220504118008400008010710b2801842090410400001c61400c00850032400401010810010c62400440070010ca0000070020420410000010410800000430821840060000c01120420400010030c20420800c21810c10461012461ce1080c118418100000000000108120508420100b04110208500a2020460461060000420c204308900b00510300828d0400800000812c00c30c014508a2c25c20040800041450030003850010410800040420423000c00000c208108510000118008410614200100000400c2411432032cb0010450821810810833420c00431880810410ce1000010820811510840010810020000040c20081470050071c11c728104004504402330c0815031001420890400420420020c008108004204c1820401051c11400070471430c10001401411860c10420400800030c128100100a0040ce1420420030c108200000100108104000138b28800000814d0000410c50400c00c11020080841430c00801c81472051080874013c214300000904a0810000400040031801410c22c03040440880021420800170450020090800801046000450050491820020040000482020c300000708104208900d1420400820020001401000461c00430420c51c00010530013400840ca10204308110440008004714500614b0410c304008204524408605714400404e1040101c218110e1040822c00010400000411020410411030410020402030c404100204718000024b1840001c028920a0810820421040060460021000010010400010040c00c240d0460c1001044086440004044001042180085284
      (Nat.shiftLeft 0x0420464000000441400050401c208604b0410400840073020410021862822021051080c13420000c00821811430c40803490431cc0000881010c50040411860c10811450811800c000400010110404704000e0c62020c114208310a10404400000508a00108210100004204200304204500b0011800460860411410800440c70030420070800400080061813420030800000c30c204204410a0c004000704300004518018208108e1030011410820c00c70801440c200000d0040000040480c000b0030810030c618204100114a1800491420c00021020c50800800031850810010010401c33080c30430420862430400000460831861040002040c21030c01030060020010032c01012871030010020040020440830800410410410442000880011013000440430c104b0080011401001400ce0420e714000404100a1010010840000002021060450024430031050045d720610300200418008704b00004408000228a0820c10460800c10c30410000c40c400120408d1c00800440460420421050010410032c02453021080451400810040810091011440011401440000002420010110820420021050410870c00020440c200d1060871800441032000430830830011c00c11450021021ca0ac1810400010421040410081000030c30c20401030421860050020c10420000401020040401020850880c41050122010830010010020420820410400080012091011010800400813410c20c22c20000c60040010820020c20050031890000850400430850411411000810411131c404514610100408000430314100d1420415801821871d60c40c308b0021810420030031000803880880470460840050c32072450420001c510014300400300310010210628030300400404100124200900404108108d0040800040800820480cc10804114300008214c0c00420cd0484800460400020050070c50c200418700200104708510508008010a0d00070c30040c00c20061821400020421452c00020851461481010c10c200010018100104310100d00504534110b30300014b1820031410030c40400cc0c41c310108410804e00a04118118018000000220120000110214b0800451060010841c21040451c01051c300614900300104108300008200400a0810070830c50400401080800010800410420410000450440481800ca0870400821820081810c60030470010800c24020840013c904128000004a10700110210100d60300800204e0000001440031461442031000c80010490001001020431000c10440810800021033c300408110008304010500168000008110111808000204100701208208108e0010c108304010004900b0010c00010401430000c33010c114d0410421064c80c60431c204b0461810000c10000000030830800c80403c718c1010440420090410410831830010400010451c418300000404108e1800c04c404200500510004204010d0c014408124108d0020830460421480c20410001810440020010c40830432020020412800840840414400020170011091c03060071000410000c40482431461020020800410810c21c60420400410801810420441052401811820402c504618508a0420450000811411810010800082030400040040010000400010000435c10810c018100018e1800460090cd0402c00840001055800000010410c01420000412030c00880040400040801000050002400011462030410010060c20020010800803010850001400050440c90050400480071010410011030821c40c910d0c11c200230100410b0400420400081070c00820c60000024420000440050410c408114a0010810c210a0080020920c50401850000c50020041810001001400004000820060ce0011c204204724260308108400004100810000210204504a1802050041421403040c10400420010400c20420051800540c02810c504014008200308229d0400c50000c31400c42450423480000080420c114508104014530508900e00008388114a0c00030490025c70060010830c110100204114000600200214308a00a0900010012c20480822020c30400001411030820040460c70433810830c40030c00c51030c100304114108104004a082001100044 12288))
      (Nat.shiftLeft (Nat.add 0x0400c318100304b0852020801050c50000400c00020030c908300004b0841810810430821c80491030450821010470800412821820401020c118008300230204004100104200120004400210104008210010014504304410708620300a18308304000708a1810c80011100012c10800031010c20016400000020800c50840010420000430070c34c13060490d20413410411010010080451072000850c00020c304204408015408200518200b0c40430c41411800041043430950001040c50811000050000c00c12820430033c00820070820865010002470410002080c114530a1010490000810422000000801820022c23410030c11451400420046412c108020200404305300204715004c04100c0403060021c00050410021c40c10450c50c30041010840400000881411000c30c01000c40050810430810410050870061430012421871020400070410c07030850010460000030430032460c10860020100030001c404805200004508900704614110f1c128610210a1000c10830c610000220100404d0000810070830c21405800040830460822c30410410400421c000000020000804320510300210804010338225120400104000a1840410850450422000810400400030801832440012420410c600504128c0040c40070420c42020002040420430090c41090060440422840810444050001011cb0430840850401830c23c31030c01031040040040c20d25c00021c10410420420001031026060830052820002c20400833410500411001040820c000c18420220e0c00870420000820030430ce0420c50ca0800c100108101b08410e0d70070c115208600804110204110100f20108908000104008a00b10204200d1c100414214108408c0870400c004308008c04204504210010308700d1410000040c10c50c01030840806c12c70400831480030070400c108100110110500608000800418004100400108204c10000008104300f0800000440424c000008b1c018a0050c42040c01030420480c42811400401080c10062071050400420c400204304e0011401401031c40870c31c11c20430c32c21820421002000040c20861010030002400421050000801452421426804420020800070c11812810001010000400c304000a0030080423054440410801422040400420400c70890050450010070460420c708038c0020010420070430c201300b3841020411010421410440c018108208d3420420440020030850000410820420490c00010040c908204c00124e0551480031000c60010810820400c30c80800810830433800421410911420c000424a0420c70c11830040840010402470010400410000452420421000c10800400003010800022012000012c610800214018804b0000401c40412020841000020450000420411424000840400040010001041420401c30001811820002042800022010493400401440450420410000860c01940400050050422092c500004620500004000700000208304a08a1020a11830050401c00403010c11020000440860010040c00020840c210a0c00000410831801400800482400490cb00134e2432422010070400800041061431c10001020010431030421c00461400412030440c20510840820010810000c11480ca0450081010c10c40010820050040840810050851410c00c21c218918a00204108610410010004018604710008c0c119700f14200900114400018105108b1020010c10040c10032022460013010040ca0020400060450062472020052800431060c02030411410850c30800c01430041400490410410010410011c20000010810041c03420450c40441890000410c03450001820040041420c004104108e0870111840011020410410421801c90820040000050010c22430830430c110100208110004f00308100000300308001710120104504100340010e1c00820420440010420502420031060420c20400041c40800020402020c20400040c20c11800040020430ca09804608304d0c000424600010700108000414028404604404518204304000408104124310508500408108a04d00200210e00101b2020434411440062430400001070051012400060030400800c0044002002041001189002
      (Nat.shiftLeft 0x2471c108d04028224104004008200600104204019411808004f0c00431000420000470410c50c208600200200d0c50021420020460040c00400010010842000011850410822860011c01010830461050002c414d0c014214410134124805414510500140a18200118508000110204700020018004214d28930010408100d1000021c71820c50000830400040c200400308100b00520614208108100504510600a1400020c10000020830810000830051021800851c118000408020518030a0001c41011001c41c10c420010008218a18400214a00a28d0c41001400440000400040050c01851891430c10c208100224021004300208020110404200f08300108e3c31481cc00300210104b44e0040c20c30022811800400010411401020c82c10420031030c10030420411000c70441411064c50010430410c308108504010e3800420ca1010820802410000c01840011860800060c01015c80c000521700a04000014204000204118200b0010800012001803020020840422420820580822850422560001c90001030c204904b0470410050040451080ca00a0830000c20010401440003830820804481c01070821c01841020c10850400441051000410811000c10450441014c10020060040881431411010441010c10c00820410011830820010411c200004108304800510104708300014200014704604404814600a00004e04d0c218418208110000000404000304304400110214e0820870460800c30ce04000008104118210130308004b0020800812071020042c01061800c608d0c30421830880001440010830000020040cd0420451811030010c00440030410040023850020061010030c000628e0421080450c40830051410050080410010c21861820090800010010030c40c704108104404205900000004c1820412020410424c30013001000040402c20810c81470010491820040400812450450c21021001850461832861800860050000001450800800800020c01450c90850812000030880400811420010460460430210420c50400050470410070001001c008408128100c1031000500c10001020011000000042440840810810020400024030c01c70021014020c40000c30400c40000021041400800800080020000c30003470c00040800101820411001810412032830410c40470031c30050c00c20880060001c308100204100020118200205400008404004000300308a0010051840020c01490410040c02480450430041410410010420420000810030410070001843800823060450c41c624908300104210710810200b08304a0481c10c00830440080400401430023802031c31051c00840c21002800c20c40430420012420452430000841400400c03400c100200300a00308800a0820c00850c028900204214110008304200200000e28200206304104e1820440801000804c418200b00004304515d0020061000050010841480030c10400400c008010800000b0000442020481c02800830400090881440002c60420c200404204114300b0840410c03451040400000c40000000000821020440410c200910724200000730d0411800050c20842430030000c800300404700f0020810070010832850000061400020000431000020020840410420050c404010104000200818100b0803871020400cb08018048a08208900114204108200200100004a1440c05801011410440014400482c20430020010001810060c10c00000c00c41416c104a1010471c10012801810401420010440c00000801000800010000063430510452c020444e00008410210504409400400500100200130320000004330300400110020400d2400460011850c71040000400031431400032430400420430441020c60090810442001d00800031001010c80420810070030450410860810430812803010450831ce0020450c80801001801420440010401001840021c50060821090800030430030010001831410c02051070c410818d0c50c308200108104018100304b0000820810800c00821810c00090071400400c30c104004100018a1842492821c10c32400031020c50001400850820001800450c10c40031830040c10890810450c60821031040c11001d0042102 12288)) 24576)) 49152))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 0x08400320208d1c210b0452c008104421328004108010b1050810821802850060021071820030400421003050850930030450400000450810411c21021030820010000030454c80000810c21410c00010020000030400040460c10032450010410400800130800840071c30801470800460040420011000041460421830000c00020070c22c20040470c50800021071c42800410c10040c51460010451000400421890850400800401010c120300608000700108804204a0080cd0031c42420400c31421040020480c41c00052c01081400010c80010020011030031820400803010c91822c04850810831030451400000c11020000c00c118100100024000b0120050c02440021020420821c114005a0c81850410410411800030050c20840830840410c300e0400c80810c94412850002880000861040c01060420001891c10013410030800420071001000410040c01061cb4000070c10403050482c610800204c0020400040450411020402800810c20450861810002010001880050400080071052010052440821800c33c11001070811020c00c04840020440c10410510430c40044cd08108818f0400081800820040c62040c21031041021861031001000c000110210108010200400a4c00010000c11041400430444040040c20081040410071400030c30880471423400420c01431840c100328204308900800d0030441000092011020030810820c40810070404012800010841800821060822000031000860c11810010800c200204008004008254008024100b0450050000020c20060440c30cc0811c10481001000940411860cd0020c10040810410820411421870800013440860400430810401800402410870000020441450020800c00c00421841880c004b2400470050450cd0c00c20c10000841001810090020010420c50010c50c51040420850460451060010430030000850810000061910430c000114108d04b0410100c40c104504a0800020c108008004d0800841423015823020400820010440012cb0021420c50c00422821400011430810423450810811810800400851040010450c040808010508418000a0400031011800c10440042001820452000c12840040802401410401430406c320604d0410080031070810010c20c00c300100604448510602510504b0462c000a0431030400c22c20421c60840430000c31c108008004900210400d2cd1840820440440c01800010892410411820022020003080800420450010412c10040051c61411c10c10800030000420450c00800000420010410800443050050c10001010c31070000420c51001060400891010000c508100104600200508d1c308710214008908104c08100a10120210000120a0012434001420830462010441847401502830420000821100432030800820c00c91030c01010060820010491401802090810021440c50030cd3040831020000400c30c220704e0810800c325108d14400304110204110100014b08400418000600a0c00c700c0000820000000440011000420410870050441014473020452c00410400410c81010451000442401022800400830890020090010423020823c00030011410c00030040421421411011030001010030011810010420811031c21800801021800441010020020820c05810810800030820c60510080001000001871012040c100214008308204200314c04404110200200404a00000044320008014108000010320a08508404000808200604020418200104318100b0000410030000472c10810081c50050400820880402060462810400000c30c40490000010c20091020000850440cb1423461001080020001cb04008004018000308304004004704100304700708210210104700004a0c110318300904c0014061480400840511c20461021010091040c01030040830c51c00820400060010410430440001c710534814208100610208004d0080403450c00020060842040c52c20800421820800c42011830c208404218010420100b00001320310300d1030451c11000140430800c00482021450020041000410c50410800810c10c204018002118228630014000004200c14d1c20430820c20440011040051821c40421050001440c4
      (Nat.shiftLeft 0x2820840400c500600304100a0040420040c120700104100118600d1410400800c200a00304904b0020000c00000820850c300204100208400b0400000421040c30c11400820403820c218a0820410410410830020020010010020810041031840c70000410050c13020422ca0470050400c00801030c01050440821010c00530870800412884c10021060070010c10c21881082020010411811451822c21430810800010cb0011050021880400552010430061430031420430ca0810c104118c00a0830022410830c000a2c01872420040820420050c50430430430010cf0801041400c50490001882801422841010450030410850470c10820811c008008104008110c00c2400440011c40010c00040020c20001022801430011411020440800400070410080021c10c20841430020440440831c80421420020c52050070434000c00420404001071900422420020042012001810c114d1452032021c10000840820020010410000010480890a00400010002851c00813824c00491810c304310218508200004130010d10510504304200014108300d1081c008c1000020c00c01400c01160000870c11800421c704114300b0850c00080020032041000c000300300208e0010411860091482030431040021842c018d1010c20011810400c31020010c51042410050020470020810453421c10800440400430040040461410420401820063021810400400060810c00440420821c004210e0421c10820800810810000c11840000c11000804801060840002410160053472800c214704a1011801820850c204508014208a2800041811440c90041060421470022410020010050841003411870030000020412440c40850420461411026822060000021420001cb1430800031451c104908800400404014434120004e20004800400900610314304010020d0c11050880804c20842010400020430830080830040c21410811821022800450870411070850410811030000810000c210200f0400020c00030c40470810c20820810020013400450020400c50c11420471800400822431000020030c100e0051400c50c90010420032031031060810820810021000430420180830c30420c100404600320400a0010810400410c23000821c00024c044a2402440070040000420410070c00010c01030001800811c104608210608524c0c12020000c21012810c04c20450033040040010000042011413440c50000450430c40c508500004200018118004b0820453c20010c400a0810081c00c11470c53410400010000030c110200d08d0002000c004104114114b0432000091810400880010c00810481002420471800032030800490090810810401000010020800801c50470400c61471400041450090840c40000820460440450c20c114d0c70410451811040c900008d0840c10000020940020c80400010c40021410410c70040430400000021440821430c00430862c22801801070041001c12800400492030470c00080090454c000210200000130110340a0460480001030810c20010c110e0040000850800010040021450010c51420010000800862401031410c204100e48318010534504a0402400c604004a0430cb0810c400500208100424308118100200438100714014004708e1080400811c00410040000c21071090010812840060022c200104005004000208000104200808504008400000108308518a04104410104001510404304200220100110108a0420050c100d0892040861890030450430421c12c10002411801400060030000cd2012030450000020410060401011021020c70024ca0002430820c54011032010530040060014832400040c30ce0c20480822410c50830011431410c01424810040030060401800110c00402005800430c12c60c004d0c008c00500100218528300d0c104004d0081400c11011033c00812810010431ca0c02410000420450000420460022450010410400060410400410401020c10002411c20031021401010401030020410800440860c31060050c10430090030c10401012c214415500500008008124000710004018104300304e0022c20430820010051851420961000840400c2080104180042083245181082085080 12288))
      (Nat.shiftLeft (Nat.add 0x00200818008518034208604000008304500000104400204004114b0011c11431860c41032c31000021840040400c00820430870000cd0400062470000080010442010050001420810c108018500530010114008004a1005850c605a0c51030c104e1410000000c12460401d30421410020050010840861810810010c61830c10461010013812421c004108104008400100000c04234d0823451400430422090c30c30840441041810c00001040c53c308320800218204a10504204304214028514114a04100b1022c50400830042410800070c20c104220b0020890000801060432400830c01400c20011811860420425c00480c01090020000410032090010040820410490020c20540490442430000050821001820033010810c10020800430070431400010000000041001801001c00800450c10c408008128110a0030411050820c00c50450401c00411011c30400051c22810c11001c31000c30810870440840420401c004004200108000204200004810148000008b0450030171411420430c41000000c21011850411c01800ca0410810460810082000060020450400050450031000002040071401810800880421890400010850832040010450430c80021810c80030c31820420430830050420000c12800420400010042c70c308300a1850400420c21c100504438308a00014810000024b0410020040802420022030802850420410821800021000820801040011820410800482043cb3012410021401020401031810440041400010004000040010490c000200604518008304428000a0821030821040800021000c40c31410c00011000400010021001960c208208d08010308204304300218004204a2100c40c00010400c60441841010050820000000022070810800c10453c20400440410420080121480800411011882490420011020030861800c00020430c900800200108114714014500014d0001050420020c31c20000442020440c500500d1000010010021c211600710418704204108104600310204114700a3430021842800400830891452400810c008920008104000008800708a0061040810401860c00153031411030040030820020c40010410c00050820420420850832820012823400030820c30003c22010050060020801090020040c30011400000860c02c20470c618100104a0c00810802431050811040810820000c814a0800c10430c50c30c10412820440401811c01050000051430c53432020c20000011800010400411c30450021010441000430481430080411400000020440c02421020831000c414708108210300304200a1021460430080820c02010401440420012840421040430010831841070810040420400831050010020433800810011cf0802c71002003040400060410461c00c10010010002450800021c20021800452071850010c61410400891802802420001870080851080020c22c10420820420060830811451400472400450c31840446c00000003011441430c508104308a08218100910210404a0840430823000040010c62c40000000460401063400400010420c20030440c10410800830453000c000804000d0c10020012cb28a0c10421800010410032060841400830c00000800420000401050820051080c20ca0420c000e0020810410431061410540000020000411c300200104508200014010a1000810850420c20401403440070400420401803850040c00000450810c50080800000812871001000010820130800400481000c30440ce0040140020c204004600300404b0832000050c71490020c30000011020c40850430450c00820800821050020000c00002c20800010810010480050c01420020020800401c10c318210510404a1420401030040c20000020011021460820000000000c104514a0020cc0c30091050450810440810030011400010834c71810473000c20030cb0810020030000021030011061410952040810430411010032442020460020100cb1cb0400013400801c30c000008400a00d0010802011c600208200514010d1c70440401021000041c10011c118114d00800004015708508000a1410830441c54c20851400470451000410c200000420110e0c01c40c5041005107
      (Nat.shiftLeft 0x0020830420c304108e08604100600018310b4080041000001010010031442400000800000c20c10c32c10420820020800000821c02480060080401050010010c00cb0410850430000400010830042400001850000840820001020820000c00420811410400000830810800c41400830543400430801021c10c108608018238000100a00104e0401400010421ca10200274301310a1850400030810c10020020c008008234614101300204e0c00431c50413000410050080400000010471000432890050060cd0420000c200d0100c320410000810508128408000010004110004d0841c434420210200000010314610610804b0020041880d358108208308408210600328000220104040100d0c00001430410820c61020440000021051040c700000010504004210014d0410c52410002830010044420c608300a2400d810a10204720608118020200230a08101028004a0050010c41450820081c50060010022ce04204824300210810108a0440470c30030023411410c40c000038150101a0c11010000800c00880c50c12440001042020c02462000820c21850020a700104b20100500400108168008400100300134c6c20881020800410c80011830410420861042470480040430420020010030081061c108020205f04404000008008100004004208304208314400a20500010408401704a0830401510c40820c00432c30400400801c50000810020400800c200600030010104304208708800100110524214a1c020804000200c00308014208238200120008b2410021800400410ca1430060001500c03401010c30810820010801000401410470000021810ce01404010008020c0c20841001880470411c00000011021020051000c00022840860822810000020801c00051020060c504708000a08108200e0420420010420c10820430060080030120831c02410061810043000412412020c00c20000000120430013800820003c300400e1870422850440870413410021810810400813020420800c00002820021010000801800850420820810400801010031800030011800c508200200000308008920008224105104a0c700000068210100714014000314500100204020210b1401401c40810c41460020030440000c40830c20040820001401800465840140400050831492830c00030800050030412d83800071456060401410c10011421441c54061410091802071c808404e0460020490020cd0000830820800430420410850830020c10022875020020820060010430820c41400450021020c20c400000100300204a00918120010400a10a18318828404000934600a0400010000000041400000000050450820000020410810030500820400c31111020030070030880c000304208118500004b04004004304020e0440020450820c11040020c01441800870c40810440ca1c10480010422412032c010a0c308100100034014000104204c0820022c504010c0470450022000870472c50012440010430412440400823431c60070c02802002401040c20021432c01000400020c00c20010010000450410861c21010410010000c21090c30090450030801820851810420821400450082420c40c30803800430c200500324410500000d0020410c30020810030850040c20410020010450410011c50471451480c100404918320208a08714610200a10000700408008204008320200a0021140851080020c20830812030000860420411800022011810c414b0811c10010010110020440800c204404500200028004100020310b30700110a04e10320004700028200210020a0810431420010c400204504000000204200524d1c00030450811420420410c30000c31010470020470020401c10050c60020022001011092040000841420c10840010c30000440421040c80800010020401800001040821c100000610000b2020412000860000041810041810851470000830840820c10020420810400000c400320200624004a0020c30820c108108a0c00090020400870473010401810830410010411040070020010820c51810c30000853400831c104b0831800c21c10020452440c30860870000862420001411830c71002440c6085040049014044101001042 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x0062860021400420c500504508108100200704a0440800830022c10c408000404200104904008110000f0c11803440010021010810000800850011420030021431030000801450411001000870c61000061410431800011c20c00c00c52871450090c80041020001011033000030031800c304b0430020c10810c11030821020020422444c22400031821410020854401c430104118004018120200e2000401870c20470810c40cd0000020810420042020421c10c00020810081001000840050020410041430430c808000a0453020c40420410400450010420420030400400820410441c81050022c000200520b1400c00001051873012010481831020420070020020800040080000c044200518000300b10504e18018200e0820410460c104410710508200e00134100114108300710004d0810430000820401402010005420002060433400020430452442800091812440c700110204220000b0820000040020000490411800830450440430c50400820000400c000308010e0421c60030460c710804114a0000000011c10c30010c508b1001402010400801026011421452800821850420822430810421010030400412000040570051010020420842062c00050410433441461400c004a1800020000c11010000460c00010021030013420002051c000300b00000a0c10010480c50130c40021c41020030420400481031070040451010c31410820c30c924419118400404004408010100228c24814a0400c418134a04300300e1420800420420410020410403000c80410881000410821050400010020060440c10040000410c304308a2000031402453010820011c110014100b10400230108308428108108018008601b10010a1010450821010c200400108400254108400020a0410420020830010c70ca0c400f3410431020420450400860053010020c00410400820070030841451020411000840820411040820830c100a0420ca0410040c32820815050500052000c40000821451820030040c22840050030c314108a1411c200204200204000708010408214a14004a0430040410800c11060060410030001011000424c90013400050020c20050871851030400420011011012c00400452460812400441810040440402402830430870801400860c80830041012410851031882040011020c014008010400100a0001030000c108104000a0462870c30411c30c900418d00510300114a2c40810c504238200700038608100004000b0000420001470c204400a0413010411000011440c50c00800412000010480021c50820000c404200104308004204500404214008000400528c0000c00021060800030011031440400810441c00400400400c80010c500308204024304000a0410040800c11421420440c11021410010c200904400330f0810c30011030440c70401c204200104100038008a2c300314100a1800c51400840c30460440400400800420040800c10000820420c00022c11430020c01820482440010800c11c10012422801941800430c30934c60040040800050451010474c51c128110300310014814d0871800440040c504004e1030841800c008200408a0400810871412120c44c40020810000800050070420450c10422480810030090010820470430820830016830853410c12420820810011090450880023860430080c10810040c51420000842002014400001430001800c408000608204114008230508100024200804700304204300d0042810810880020400010c014204000208208318a04324008304100008004a1070010044c00820020430c30020060400410400010000c228108c0cb00004124008a1440821020030020422c010208304904100218204e00004211c0800440c200704100120024000110210910b0800402010981470020c000200308014100014028414208400e0060c60401c41020071880421411820013430400c308010a0c30400021000400022010c11400410030440440020000cb0801421810850020861820012051800c50881071021c004600208120020700c0140480000432431c010c0840410c00424420010c01c20422530040811040c204108420220908204709b1080010811840051000c8187100
      (Nat.shiftLeft 0x1030c41020400410410032030000c01830051810c40070c30811000890801441c50440c80010811000c308314110c0000000012031c20000c20080801860031031010000810040460050c00460430012820411cb0420800080c30041000cd1410424020030c500300404d0421810410c02800440070010001000811050c318610300510040104a0812c10030410040c71011002401c30421c20000c20000802830420c004b0053c40410c230a0c10030430810821080000011010400120450420c808508140510204108404110234210710a0100861801410001011430c618410a0060000860081021410030c00010461c108d1800450c42400060410010440410010010c300404100028110314508108200200430004204210304304304118200508d00900800408100018008510124118100004400311a1070411032440011001463830840c81001012010081422420002010010820450831020821020c208c04104218204708014000010204604104010210b0840c40c018508400110008408400234110f00408310108a0800060841050000c010010108410104200e0400850c50411030000431400010c11812021c00c108600500310400000008310108504400004d08114008c0c51400021810002031020020051440810801870020000400822c018e1090441480c21400c00420030010c00400530421021090000400870031030c00400423866c00880c310400908114400514204500000508224008c0031080440850901d63402400800452011c30032cc0461000c208008c0410010802010402800410810810810c10c10c70010030c20050850541840430c30030c22820490010880470410420c20400061820444002010430400c50011400c61420410001810c218208308000110110404c08408000108a04300f08008100b1010821422840401000000400000800070400420080020c00820490030430840020840c10012c80050c31800050460021013412021011010451011c20c20470c00050850000000431450010c70000061030410000c514418314d0060450020080030c00850410830c10c10001032c400b3020410420c00800000422400c00831c20c004205008b0071010c01cb0020ca0890c300300204204e0430460c20400470800010400440400400400080001080430050c20820c504a08118300b04100008304204200008024105d0c41000420840031811033011420c000004b0c02001082404840811c10000400011460401030c00040870431010040030c214004a0c210a0800431430070011820030c40430000c60001871000822040030430070412000901820420000c20800041820420403420400040c61001421810810810410880040041004c00c20820800810c01410021010001400040040811c10c20003060011c20020880050430831010420010020c004300118820a0851010010080800020040040010c104310140024210214610c2900c00013830c80081400421050430cd2850030471002020c304028c0430c11090021c00c70880020450c00022010001830021c008334210018614500124000520b0c41c31802061580831412c22451020002030851450c420008f0060420020441810400801420050800022040400050430c50002040000810030c60010830820000412420081012c21020420800430810021831431022420020480401010800000c004110800d0410010820450010030450c72d00c70050820c61411830000022810070870840010401c00800430810452830040cd0010830450012020018810c60420430570000440840cb08608200700448000004504020538008d0000001410cb1000410401070811c200210b0420000820c318000100f1808031440401450c41010c11c004b00110120a18108c0450c50400840960440461430470051c30811021820060430411400031000100461860020420810c70c008400118024604200204314100118200208104a0c00440011030010481c20800050c11001c00080042000030010821060401001400423020c000218004d0400023412c118e10b00220330e0810051450c314000208100408604200208410104000c08200f1820c21860c2082082000109096080044 12288))
      (Nat.shiftLeft (Nat.add 0x0810001570440c70450500031000c10000450440031830c500404400308108a0c20c41c80040001451810420800470000880842052840160431440c01030041c11820000033020040800c30431401420ca2410090c200110200300d0c10082430881440c80410000471420400c80801041420001020c90400450001060880c210019b0c004304104a1010880020c00801010000030030421830850c004100134100200000118434504510a05f0001030821c60811c510108d0400060cb28804b08000904214a00d0c10413870420000421031470021454801010c70020801070400c11811020401010420510400800c00021020050404c408e0800c30c014c0000831810c00400040c10001800020401800401000420800800052040030030080ca1440801420431810410400c20450840000400c31020011480450030872800820040811001031410c10420420000440412c20000c00012812c40c11070800010820811400801c30424cc00200008410618e0401c108c1040000400800c500508a0010072000020c20013400500411040853000820031451430400010041413051c004e0410c808028300010418510000034000300200108c0c01440d40c00410840850c400224308308204220000e2881013401c82010821010c214a04308000218e1900c00800030810080800410051060001050010020030c00481000800450050c30840410011020810430020420830461051050040096840402880800010411420c60160000820c10411570410c50400440851430c00860430c100000108300504008100234014400200300c1c50820450050411441c508800408108e14200204210304701604704014208100800208100000000314008108510014108101504100228000200504405000008100000e24308500b1010c20040401450c700604200708238d20200628b7422002c13800805530050c20c20c80400010800840451c90800c40400c210200108100d5c40c108500c10000910c1c30800c71431800011810c624b18110004004018308204408100b1020021050800840c008208808308004804000a1020010002000002440410c014a2002050450c22831000020810830802c10063d22480000441800800010040c10c00800820841440c920000a14104600a1c00402c110200100104200b0830071500451800410091810830850000010420430820441800480c20800461011003801070800c10420820800c40430410c70000011810410040451423881830462402841c10800050c20001430411c40020010880820451020821010470410802020853800400460062811000830810010400010421020030000c31430000020880c42000092400820810470070c414308118318c14500320200408500008108210518000218004200620100100114404508000c0020420430010c808204b10828008e2060c504610901f0c40030450801c90030421430000440802480c304710418220304718808028100b0030001404830400830c00c00c00141421c60412020841040040010850821040020851020800451410010c10420430821421020001820050400421022831461050882c704314004000001a0c31001400810c01850002030801401481010c30c28001811001c10801050440c204014300304000e2022022820031012540800040430c50022480811820040020410840000821450070861821030c30c60c200d1081870812011412c72410400021020050031840812400420061c23481000050440442c72051800870020011431811010460420c41820020410490000010830831090420020001403441000410050802400090c10c32810060802d10020001530c38c01c21821800c20000c100808208208b00004208800400b1810840000021010420800052002021010c11051c22090880c308104210100808534600d0831021010050050030800420020430c204100400008110a1041400803cc0032c24c50c00041400020c60440001811030920080040450000c20051012011420c01030011c30070440c31020400c30040c200400514100b0040834c120004114108000c0410802810020890010010040c50410810000c7081143006344284083006045007
      (Nat.shiftLeft 0x0c20830080c10002c52031810410000820400001830840442040430040840000c40040830c10412021462830050891c908200108508000f0020441804c00040411470060010851801090c50411840400013440050420c10011020410000030420881860400030010c308600e0003420030c60013432c61020420011440431841401000010000080840400091090021030810040410871050c10410841821540850481440470402060860860450822094000451440830c21042000c30820420c624300600b0400410440440c21040010830850c004218718400d0411410c00040c10840c010404114c0414830892010412440c904000008408a00004204a0080430020002051820c31c610204208000208b0001800060811021020001450020060062000003c01821c11840821010001030010001810450c20c40000401d000004e00804000208100300318408208a0020000410060c40460801420082880042000000410c304400128c1000880c424200a0c71800040401800840421c808200110108204211404008008328000404b0000400012030030460812400c338318904400a0020ce0400810900000000881c208b04100614000c00004114400648508208200200a6830080020c10420080810070412413c000a0432820020050430080050c404b00618110004140a0000451050ce0c100200a18000400204900b00700500010108218300b04b14800104000014304104304a00030210000200005000100044000910d10000010210204220818804100104015608414218100010104014404a0850000cb0001821020020840451410000c21000880800091420431820801010c008001408004308114000b2426810420471010453440070440840480c10040040040043010c01070000010021100403021800410c410100008300310004b00504b0011810030030400820101c50010410180c104110400508a0811404051050400011820840810400410400130010400030100124c308300114024808d0060430010001032012c30040810c10021020061050530c41401420c00401810c20c308100004004508518004508220e10008300d04a0c50411400061022c508304300311440104600010324b0420430c50800490c00820410c704000100508200400520008000308005800104204008104008408b0432801020450420530081190001561880041082c21400044052851c30c23800430880400c62c51010000c024310c4c90800060c52030421430420810020c10002453000430c104a10314514a10210800200104024308010008200010208e04211d08608704214000c0880440093433470801810000810591421450c60000000000050002080071c208220a0020c004000408c1000010820411c11400070c41821050400090421c31070020810c20451010040c010504200504404800504300800010509304e0000460000400010840402822c50420040810830c40811010000010420810c10010820020400910020060c308210104400014118000018304b0420050010000810800c31470801010c200508300000004210504220018605800610008604108408208b0c108a04004304718904108700e1000c30011041c10411070412821c30040040411420480011400c120200410a0840c60405c70440460800c308704015504608204a1c00040000021c31000000400800020010420400000020000c610608200800700014114308e0c11c004600604d0012011831020800810c00020420080800800000021c10c10c104614200304a0810011480022402061400030400812070c11190c80001c00c21021411041040c20090430090460c10430420110020422090414000011061421041020871010810441c41450c108104000318140500218405000010a08014500500000014300514600004718a04c0010400011450800c60c508500010318d1800830070420441430010000010030800051080800410c005308000b0800842800450450800030420020401031480c000a1c80050802010020c01cd08610800310b18110018014104010b1090010020050460090410400840420460420c210218004204008b1420010c10860c014300404300208308a0c00c704b 12288)) 24576)) 49152)) 98304))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 0x14100408100300201a08020504004604204000408210e0060c20030070c30810012440000400000010060870c200a0801c60c210028a1040c004d1010c21420030c10840410000401020060801841432500c418414000114a1021801400020401431460c204300410120200000500700204200004200108114000118020a0000c000000d04208a0400040820400481400001c224e0401810010401431891811430810030c00010401010430000470400822000c71812041831020811030010440c00810001c208110a2023ce0440002432c11000810841440090010c30400040450001c81c608104000408418b0040411420424821810421411401900400c300008404004508100510110c0030840450021080430400c418404b0870c32421020030840c10c00001403841040851010c10831860890020045020c80800c40080430050411000c10c00440030c21820020000010430cc1430c62c60890400000012820020461410810c104a18005304408b0831480470030db0ca0041800050461030c30030050900c20410c208508300c0411820420810800410c10000400010401481090821493000850030050c80840400090000800480091420870020c61c10460460050810410c51001031410400020012831c12110c418500d0c200710415404001014c0011c108014108110424014408a1800091052c40c20420020421030010420421830810c01420400c704614128700204308b10c0c70451820440400850420c20010450000801421861410010851420801130402c00491002c608204004100b0022840020800c44881c268700100114b0021461810410430070c20030400c100304224500c0010820020060020422000820000450800470820440000000420c30481010881071041c10451800020c02c90c61001050c00000010410820c50810c21400800090030c009224508b0471c60041000001410870d100b0801004810001881c20c22040072004412c20040410420420020c70430020020420440400820420040820012830820470414c22822000824010020823020010400c00420c40000020430000074413460001460021000420810020c30cb0810853dd0400c20c73052c20450010821000030421020490400831060800050401001010020060860020401040430412472410041c71810850420430c41410830020c70842800420c21810810000024c800608320200320400408804310214104100000000328c3400400441010820452800021850000040430420c11021861810010800800010012c00820053430c220100810908104110200004214a0450c000304304100a1850020411010442052c10070011c31021420c11880042003441021050400881000800911440000051011410860c00860880000001c62c51000c030304a0020021800010c300000404a0423411000050140090011422810870810813040c60842020830c404808520800004300a0420460021030010401030020000050020440c11c41000420080810020880010c50412870810810491030000802011481c80410c50811c21010021000cd00b0410840420841c404211904534504d1860010010000800410820090810c10800012800410c31890820401061c00410001813832420842450020011030c310408d14e0c22040400432870c50414c808a0c80880810001800010001411420000060892c50400411c000610b0c00490440420001400400880010c20070410040410c10430030012070c210a00208000010324200204308020210110200210600408000600700000010424a0000040831030400d404004220210110100118408608c0ca10000820100208200008308a1c110000400334414500304320d0830020070010ca0042c11020890000010030850800c20480023020020451060c400e0c014104304004015d00804310504e0811c800804010514200000a0450842410c22000c10050410850041000c20c60821020001010400c52070c11142400422c800308e0841010441410030000c030508010a1020c20c31090021060000010820800030c00820811040801ca0410431c00810c24030410800001080c338110410101d0440000431450041440832c4182202082
      (Nat.shiftLeft 0x08100028400b0c20c104004208a2142400410251010891c00071050050050c800314500a0840c310500300814100200218204104e3410010c018a1020800c90030840820051044490820440401030820400430421010030c01420c10411012420420850c00420930050010083430400861c01420080073001000051820ca1400810440000082400040851033ce08600408000b0430000c304b0030470411820411010020010c20860020812810000410022070873140421820430450010422820000c41410810071820062022470850400c70430c02011c00460810400c81801010c40041410100040011410c01890451c10050070011020440401410080480410471030020840411cf2400800040875c01080022070050430800821421470430001030450010410010400013c00c20441c10801000430040c10081011430851850011831800850890c10011450440080431040431400801c21870401070450000030030031850411c20842801c70820820c10400040413400800480810c104c04604700210500b0040080450c504308228b0010c108008300a1460000860840050410000420100000000400c11c00830c14c20402941820470000c214208508000508524008d0010000000050040870c10411460131000840020040820400c50400ce2800063000440811810850422044400430411002010832030020000011801020061022ca0000030420c40400c008c0060000430050480011030c31810430060420c208004408404b10f0830820010430c010300310108300300100208808a1041060c000a0000150075420c20420820820040000020c00840850030000040010021c50800010820880001da1072c40810470100090490001002c100004200500108108604118208708004e0020420030411c100508200010504008a0422020020c00012800003050880011400c20852410060800412820802c50080030420010c31010501840041c100c0830820421021c304218504510e0820010c514718200000328304100418108010204d3430450020420460411020470850800c004014124000008030104a0c70810cb1020430001093400020060010440410c818100104010a1420c40020810031030c10000840c40000020c20800400481800420870c20020421000851000420410850001030401472430010c20810c20050c41470000820450c220000100308000148100000b10000204b04100b0042c60010040000810ce0832400860030000810811880011860860001c90050c12420830460040c20023030040c70c208500330204100408115060118000014210305315f0840c11072002ce0820470001830c510310500228c1050c010808724408400000700208a00604d0810400000411490c50060531460c01050c10c40c20900c11820c00040432cb0021470010000000040030800811810890800010000cb20200100f04a0400010000411010402050800411001040000070c20401c004000310308308000200504510000308400208c0072434000460440080c40800c70070802c01430010420000090001440420c21480401800812840c10430091c11001c300100a04804a0c200214714504404438208128504100204429220618108108104a0cb1030811ca0801c41c200a4420000071492410040c114004230824c0c10841030c00c008300000810b2c01420cd0420010050050001800000040431191483841032031010440c800904200510d10304204e00604100700000210118018400200c0000c21c00ca08114200a04208600010104208504500000404200a0022450422460531821000800001c20440053401020c40031410012800481070802040c00c10070050023020422c00c404010a10000200000b0090c10010821011021c00420c104108010200108d04224708000400204410400210604004004018b0430010090c40010402400413810030c300604110b0090880810050400460440900412820c60040002c00831800821020c200304a0cb1060040c00830420802001470400410090000820420840020420400c01410010c10831470cc0462461c20411050c00c00010470520c014214010a002000000084141084000045200103181005 12288))
      (Nat.shiftLeft (Nat.add 0x0410011410072460521440021040010400c204000d1c21001850010810010423060001832c10cd0c40c20c00820430090412420010040000011011c40c63c50410040420430440001020410800420431820c11060000850820000ca1400020001020c51031c00020440441402090480800450840c11423020810c30450810800000801800430000420110431561800411440d40810811040451c21810030451010040820000071010510000c30420402060000862c01c90000420001021072c20000801060000401861c304000100e3072c00400011421000890013000070010810481540c10020800432021c00ca0c004a14214104a0c80410000020421800010000c408034424214e0061010c20040020010c81022011031030450810000420020890871800c50ce0410040460040830c108708624524908100b1010400c014100210334508230604d0400c00880403400001050810cb10d0811491411c10430001c00c10c000004100d10100018104910c20200204118824e30404718138000404314018118000010b0454c80800410800821000c10850430070440860023090010c10011120c13401c13470071040400800410470052820821020800c50020811402430010c31020041813040000050c40420862450800450c10011420c41820412820440030001830810480400400d404005011510c0841831832000813011400020062040131020830ca1043001010c20023460411050061020810971420430021000090451d500915700000008210908300b1040850c21c40832c80401051403010010823020cb10104c0801801430c23c40020031020050040cb0c20411000c32020400c10071011030c004000808a18414014308700204214500110418a0000400862020010000001481c81020c51010000410811410401470c40090811810040841c104100b0447431410c00810c20400820cb0c40411021020060020810051c010024d0061830c01001001431481850010420402001c500008010420100200108134000e0010011010c200210b0010810430811001020c108300108e00218014000b1c00420c01cd1411820c50c104a0000c20020c90c408b00300620120218004104b3010840040000c20810c20410020430c00810c20c00c900204200900108318218204a1040840040400560450000401000430440c20c40c30410810040010861010800031000410031430011890411441061050810440490410002000521c22002400c20c204c0010420460ce3440c00000430450800861010010010420450030011030030000400460870400050412066030820810840400063c13000410c02442c30c00000400800400c20083840810080420001c00800400c014230008800300c04210104d1430031001820c30480401c108208400a0c70040020c30800830910c224118a0000c10810080040034430000801051400820000c30400001c30060000023810021010000c20000400840c80911c110104100108800c04a10f1c11830000030c10832c00851820c00c00820022c11cd4432470820400c10800020000c90801072010c00850400812c31020040c72001420000c11c10430080011020013470020850000440010812020030042460830821811c11800851440422410d41050060000450411000090400050820030c10461430021031850000c20461820c50840400452c11040010c25402040011001010811c608c0072400051440041c008324404900024000d0c62020010030830c00431c20440050800420052021000011870900425c00cd1421c300400d34810000220b0400010030001c30810021800410c00012001080c104008310104114400118210e14100104208000100100214c2030013400452001802521800850420140451020021400402430011080c30840c008104314e0811451401840011821010420410010030844c03c71001060400031010061001461010811021c11000030c40040010000001440c30410401501420420c008b0000820850422cb0000050800410420020011811430010401840c21020c00420c104000224809708920a0c00801c80080000c20400110010444830880070060440020042800470c90c41400c2142040
      (Nat.shiftLeft 0x00515104a00020328d0040440010c10420010470c208204400008608000e0032000801c128510008310000104101304d18010030100008210100114105004108110b3850000800450001002400431013420c20842013592080420050010820c40080030c000b08200324304b0c60000800481820080821052840021010840430000420473c20830080470c30801c314018208b0000840030031880400c10c50840090c52080451000400070c608604104114004134714700a1800010400c30021d10044010470010c01010401405010820433c00451c108108000228004010300700a08210210318b0420061830000c228008004920400200008724d0820420c10420001140430000020850021880400470050c30840030441470411410000c30411011000470c20932012001420010821060400c11c21010c01c504b0421820ca5860000c30010011820020420c20882010001c11450c40cd0051010830c60c01410820000090171c50800810420450840800044801043802810810440450830c10010820451831841820050850420000800010080c30021032014800040400010050c11460100000800421881040800000031001081c03812830800440060800460800400054c10422c11c20c70c10001010841423050911000900013c00c10010020010810c300204000114a04508410300c0821020031841030041000030850031000053030030450030430491820430c61c010208304814104f2080801d108200004312c0401856c30c20c51422430801090860400410080870840c20411032070401c204005f0000420401810c32c100210200014110a08200304200028318208000204010518000020c0441c30042420c02030431402830800850c100401b08010104310100014a0440000c200b0451c70c90c408404600330504104204000008200304a3c20450020810001c05c11470c30001034820430820020470410020000421c10000440840400011850400830800470410830021421c300310c3c10001c30440440030010020431090410420991010000420420901892c200200804510d0060031471802010430c12440800050402002420820442420410410401840020400430811040020440420011c70800440400810411810010430480023c21c53020020010401060400010810420081850400800040c50811400852c70040452500810a60c60400410430820460451800431052090010c10431030011052c60000440c80840020814060830c20413011010070050c124300e0833491820011410401d30013831c00050011c71910840c10050091040020000070810060c100100104600630800018000100804408004300118108400300700110500204010530348224a0060420010010002880031830021840022841030000402c20401410411801060000c30c61430000040002c03040001090030010031020050830030811400c50830400520021001051030000470400800c00040c40062001440421032100880401040cf0040401c02c000325a1030400450000c92421840c21480400c30c10881001c90410480800402810c200120c1080c00440840c00041880800c000018000500104200d0c008401318708010000420000100000008114804038008020108004100204004000100118308020a28008110004b0020850420021420800030030430820400000011410820441000420001840021820c100d1000c00c12040011062400480010001020ce0800813850020020820010031c00410440060010071820500010820000420c42450910010c00c604414300000818804204300400000000000a0406081000c204114200358304314b2c204b0410473c30810860c01400831400051023810831010882020c10020800040010860811450811830880490010c20810000440051812070420821000810020810030410060c30405421811c10433800c32021410420430c10400441c408b1080010010440400491003481030c100d0801002010020031570000c02430820800021020c00860001810c00012800020810410cb04108004d0415c40820450050410031421010800802800420430440421410030860820400c400e041002140003043000208000 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x08d04000204010910c0440c10c31870c60810420c10813c808034218a04008f00034504404d0400c200714304200200020a0090801800c10420040820c60020010013021410400000820c90840810411483010830420430400801400400c000024300200208200000504211400100c10314900104404118618208a0820470080410000c70410000c10031c10410040830821001810040800400490c20410400450c10001050430052431800020400010010431020ca0412080c51c224213b0ca0840c108314000104308008a00508710a10200400104604f0451461421010860420c10800820c82830420850444002c40410050031000022800410480c10800821071c00c010510504600500000b08a0040002480840860131030ca1c104100b0000052460070492080870010040c71801020cd0000c41820470011420580c00050024850410410400000011c108510004914400008b0025c024020a0001042420420c40800030c40010072020820840440441800871031800010410840010c33821010820450870000400010420830810041020050421c20030431520870403411230481401020c40001c308c0810000861841480451860801c81472010800090010020800840c22030890000041001422000051440c218028000204010a0c11011820400400c21000c00401400000411070800c000004c00010700224004608d0423051420810411c810710000208108210004110b0010410830870010401422420450421050c65530081830810001430021c200800a04004300b0400410400460020800410400011040051050010001820020461c01c41400c11c10030021020460830810c300010400c0480c20811420010810014c600008318a0c61400820400414401010820021460031010000810060040400050800400421000000830010040014450812411c224000104008600c0820820080010001040c000400d1020070410800840030010021c10c00420820cf0c11400442431400400032001010840c514008814724308104320220a0061010d40001c00800040010460842011c02871431810021020810c30020810060420100460870020441c000d0050431c210b08104010004000224410f0021820091010850430010440450470081032441820c20800020041011020881060c20430440408800c200300110104100100020104604400018618200200118404b0091400030030441011820401850050c30c110108f0060010410440431420440800880050440020810060830810c00800430800011c22800800811840851d20c400604e1420820000410c20140c10451040c00020011c10800000810cd0831040820410050c10000820010460011400440c004228304508104b1000010440861031420c50840c20001121061c308200b1030c41420021070800060400c21420420c12850c00450c10861020c10c20011500000c01410c01410c200008504d2020020840042850470430033001040080c01000000c31c20441c20080430820070820030441080844c200400008514e0811852400c430408008408104e0010410012061861041852082400810c24c01000c11041480080c704100118c1020421031490010012000000410401000c11000c10021400481050c00411420850001020820c20001400800800844000040000080c40010021490860001401000c00850800000061c208008200120e05008010000b10b08704410600200208100400100c1810460011050c404118000708208308308114810c24024e00714030004a18c0cf10400110910018e2400c020008328100c0020011032010130450010810010006831831c00010000401040c10001442822102801ce0c400a18400504030d04e4050400c10420030020020802001000430810042c30412090c20410020490880cb0420030480c00411410441800020000400040040022400000020800810466421433820020400030c20000400022c21840400c400104e00904601d0824c100304200000610b00204b0410801020000010011010c00422c008930300001308b1431c00010830000800410c02920c10c300800120110404908104110c040146007040042242042041100000004000007188
      (Nat.shiftLeft 0x1c20820010000c00c21010070812070400000882000c01102441801000410c008208910208408000144008018410234300804d0c02400440011000032010c11400020820c01030020001423c00880010800c30c418208a0414000030000c00040000460050022400000821020520890820490410410021800020040810400050030000431420020410c31001000040000810032c12020410c61431c30070051101031410070800820880032c008100300014e0010841c01c000210300608720104008008004614324100204100900204004000124208204210004d1400c00051011421030050011460c20030c80831020c110308120300004d04008004104200608200210010b2c20812c00041430830420030061021c05402c70420c60000800c90420050010021c110220214144f0420030010020500001800440401c00400c20010000000c70c90420080000430471070000c504628019119400500204004300100254400110115004a0000813800050c11410c004104424008000a0401441840c50070910422840c30042c004100110700000108000009000010c04a0482040011400830400820d50841862440810820011c00000420831c21020081850070800040463020420c11410060000470020001c16820032c20020800011440410863050800040000401890050070cc0421840840c00002800cf14b18000900a10104500610010604104108804310700010704300010000100e0451801800ca0010440060810030410000c20450c10400000540011401440110820872410c544200108a0000010c200204a08000210e0820070400c720004110104704400200000e0071c220000100410818210310014b1c001c44e0030422060400801c718814110300304200410308000404304000a00900418a4441051080440440c01c60010c00c60020800000070c40803c100008318004b0470430801000040421010810015400400400cb0100400440442020030090c10c21c500200204204008448000008100c0442c208204010004004200000208800200d0010820830830071051073820481020440412030420010441813400022400000c12401800050401000c70490401490401820401400c014c0411440040013451810001c000b14315c0840422010010412801020010c00c210008000214504504518004a0020830830840c10402c608404108b00710404000a1400031c300008c0432801040020852870011400040c00850010000831000010c404000e3050083080831020831420022020821803033000401040041ca04010008b0010840051010010040800430c30080430820020411831860080020010c10840031030422430570c010d0830c110304a24c0002020440000400c01031052060401c00020020c000d0861460c60430001c118000008014000e1830030400c00401020060410810c014308504508014305318108204104208800304100404128b0401000010040810011010001c114904708014018b1440820030410420020030c000a0070450840400010c210214010810118600718300030410408d0400841000d11080430c11851c60420c20400021000c20830041040074c41800c01510c00021000050430010070441c51430401c10093010040400000471010460820460c11482410000820022c40000c408704008008418500320404704900200c0841440490080440c42450020001480040400440000030040011010090c520010800004104408604a0410c908200208004020100800900618604408000604400400100208200b1000c40000cc4010c00050430cb0060010431000481100c40410440c01071000400800430460000061430000c500120110a0404c718c24210004000408104008e00300430300110418300105b0063800020420001020120021026000000400c00852031c61070c81801021830921010000c20801070000850000451800480050800820030020001811c00000031c21cf0000851030c318300010300000310000400200004110a08304808504214d0451400020cb0840d20c200d28400120814108218418800000704a0841020420051010020800450031811821c50d400508518000220000408608000404400a 12288))
      (Nat.shiftLeft (Nat.add 0x04104104500208010104104400208e0000090440001000000010040030830010800441431100c12410000850051093490400020851410430811020450830022001400000412410406040020401030480410801401c20800010840412000430000831021811060050800c40c010a0020050c00c10040032460c11090060400440800810421061033830411c10001400000401430040010011491420831c11030410c00000851000010410050800401471c41850460800c40480470440022c004500110500000800014304d1430410401c20450040832041c20000430470c10000861c11000420801490c11c110224304a1430461000cb04504110a0040000840810000010000012411870030c60010420c70d42c40941440401431070050400441c40441851030022451012050c20400011030c310008110000408100200800200100520208310000a10e0002c00405c104004008100410400d1030801c41810411400835c504700308108210204230420004010200110000104504108f0021c810a0841411000000c21434c14810031800000061890830810050c61451c208610d0450c43c20450020401460802400840880030020821820421c00801800c10871000581000010030840c01010831000460400810041801c00c20c10470420031851022821820040071c000004004208134d0020000871021000070822410c104824008004408820e04210000010c0895c508c0580013c50420001801420020050460010000820490400440c000110030d00434618300208400710208408600a0000000401800840050c32820401000800000021030021000c00c23000c10800011060040800050010040422430440410420851c40010010460031021c00800060070850410050c31c10851c90022000040430030c40810821020000c31041410c00c10801440820472140c01001030020460840051420440801800880850850420410024c214204604104204104000b1c108508204000108104308320014108610904008408034d0c71482460880021060420413810c008000601014d4080c004020448218100408100200008210400510b0010432000030810410430c20c20820420c210304d0031821030822170430820020830020c608308700008004100230300604208300304400020308b0021450c21012c30c300f0440c30420430000020010411400031020000000c10430c000e0820c00820000440c40440011840410410c50410091030420020010402820000000431c50420c10820c20900000c21c10420010840442050951820001440010840c10081012000002c20c90021011c414004110414118b1080050c10c210108000000304204310208300004500b1811020040880040400430041020010c14c000100904118008610105000204304304100004030000408000404004500a1000c10c51031470070001402481c90040061040850830c90001410860420c000b0041c00420410001831421860810811812800020030410400010c000800010100100000108310410108808314208118310210100400618d00b10400414308000704900508208300210600c1420400421031140000860430080400c20400800830411470890040800c20800c104008110010f0400830c50000850c52400410055d10011000421c80410800980400010800c01420c010208010310208228d14510618d2024c10401c300d0c30811430400830810803421c20400041040c40c40c10020801c00400850900020421070020400850c40460051401430430010820010422800830802080800010410450440d12440010010810c00001043030801030c004618a6451810401032031450400412820080032800890011050410c508008100a08208508024700418104e3400400442000c63c40820020411c004058514200800104100a04f0001c90832882870013830c20050410c00000c10841802032020470041c20430940870830c40400020040c00401041400811c10031100c40420430070860040861881420070410831030400032031c100804808400620100300408000300200e2830810013010001072031800c40441820401840c00410010c81410400031c2100004000253182002
      (Nat.shiftLeft 0x1c31c40820c004208010700200404a0c00cb0800070000800020060800011080082400010882c00010020011810400052400010840000050811480030410030410010800c90031c304310310001c0020800c30051050810840040020063411010400410050c40022452050c30810061410c80001020400490400020050050c20490400430440010c10830410402c10c41032011021800810013024041c00c21870000851000402c71c018710100120000100210304920214020100004304304408000114e1000c10c31410820c00480010021001830070c20010c02020010470c00071c02c104108600104000508630210200404b0c020418104104024118b0400810860410020800850831820c00052090000022800050c00010423440440020400000800420430410c11030880480c02003060081020840051050000050040020880401401c700180610410008100414f18120504000e0012000820430c500504014000104408004200118c0011800c504b0c01c010100304000104014120500504000104d0400431450451c00411431080400c00860020840c00c10400041031420c300f20208d0802800061051000000002000820c300018200408204600100008804108700410300510f04114020a08108104200700604410010110220100400e0400c104400238310704114108100108000118c0c52020011c00c71411020810041403012061000100c024b14e0c10020031020410830000850030030140480cd0c208308308a0003860411c40061041c30930040060410850851402850010410431491c00c508d1870c80010000010050810811840040031070411080480050850571453430010041090430c61480010400810c10802000c018b0c500b08600128008004200308a0830c104504308c04200118030310118004114014000f0420860030c00810ce0c30011810812820410011440060420002420420850c258024200200600c0800061010041450461020401050840490460401010c000714404c0c608300214d00208004c0420451411090841010431870540000c70021020c504108d1410020800010420120000c004200100508008418204b1850020c61400400413051c30091410800cc04e0c11840430402c30010810440500000000010430003c50430400c21010800041c504610118310204400308124610a00510b0c21420830430120040440800400821c818700720604200d1000800013000820451c00c01420450800830051811800400032060020c51400810c11033400410c03800491000051050c21430c10000450450000c00021c00430820c208110124318200a0411c21022800030451051502840000c21c104204800538008208108104314814608004500120a0800800020864c40c00041800421c50c41810042430800160020020c30004440402000022000810440440821060c01c00c00820000460821401010850811021401450c210010808200120220000008a0020c814008008200104500b08004100e1011030410c008a1050080050400010c21411862c018300128114304004218005d00500000008018804600508130800128108000100600018910a04414f0090c43cd0012c10811400030411081c31000413431000400830081811001800cb0c30020530424420040030020040410031841010060500400000010050420041012870c20400c104b0c21430261041400841841040850400040021c30851c20401000420410020050800c21050020811050430414c21060010070400420c018000300e0003431840800480c12401c304611400e2030403011451843820420821021430010400880410400850c044208818004020008028301804300200110318118400104100500000200718600401518408220800004428408008f0410c21010c110500a0810c20c004118a0061450401031480800430060092450040c308400708300204b0040040040800c508310c0040c04430821820481030cf0c000e0441450400400402c404300218210d0041000800c00020441800450810413800c12800060000800000c10810010c20811080811011ca04238200904004700108a2401040011420030c2043083000004001042241007085 12288)) 24576)) 49152))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 0x0040460001410801c40400400870c20001840010430460010040400430040c41430010822020490c100504308514c0420000c80420031420c20000c62810c320118418338800e0400010050810400410860890831c10c310a1411420010442001800840000c30010831441002000040421020880410c034424408700b1c000f14d0400840840030480040000400013881440430812050430410020800411841050000890401c00c300d0400c219420300404808408c0051800420030423081810420400ce3800000c00c31c50c30080051001020911081410840420010030c00043441050051010850400430411c60c00400010811420410020980030010c300310009a1400430452010811040010991842010060810840c338104210414804010008218610518624114830414010500608400018718434208724a0031c70c12000861464891011050c00090c00020c008100208204204004220300004104228d1420480c00001010410810c00831020020830010c304800008509108700128000700034204a0420410c10092c110300100d0c00012861450050851450050c01410032440450401090451420050430010000440012021020800601082421520c40042c30052001031870830080c20000012c20400431430431420051802042800040c41c00830001000023400020c31400851800801820c80841018420090420002460090011c204b10018208000304108e0411830840500040021860800420101000c00411021c40001450450c10060020c30c01800400cd00204004104038408124d0c00420c70c31400052420410800000810801450c10810070880c12450830440000890c10831c20003032c00030051011000010010081820014c40040420000001430051060010c304104d1810c00021c208206000e30b30104c0000400820800470430020cd0812030c10860400800d10c14c33090c12470410c20070000002064c70970022c20430060c204410a0420872800501801030050010400821410450c010100410304310328408004a0000c00800030021820c30092400420824000c70430050010821000420410420800002cb00200100314100024e0491c20043c23800401431830820411401c40020012c41001030410c31860810000c00060000480410060800c00860410810420020c10002401830000420470c404200a1c00000050000842420410000c61c20400850411403020810c00c00050050011012061400d100500d08e0401450851c01821410c44c400110100434120008234408210108a0400410800420423811422c43021440c304d20004400100204508604204104000110d0c10013480050412410050c10023060842401081c00c308108224004200000c0440880c41030d06c40c80416802410821831010420590882830031471410000c50801412850c600004104018008614010104420b08e0010010000041040000003c40421ca00c0810421021020840410050000445460c11000880501c818b0080810422800411470c21000010870401400410410820001810470020012470c004010308a0030410430141410442c00810811032870024c00010420420441440c01cf00500110504400304018308610204104820210008124000108204528004008308a0412c200010008b1010c50840921c40c110a00a0080000860c608304210700e0811000810030001170c90010421010c300c0431020860410800020c714211b0861010050092851020400401850003430850020020c00420430400041000430021440051002001050000040400810850c23852410810821020891420c80821002c50400440041000051410860480040411c34410c30000c40410010820c52430cd0c70451c004c18604500210200b0c30000000864c40870420c30c30820810c404304600d1911cc1830040852800070030410003410c000d0000041040000040022c00010410441442010460c23020030410c00820410890440c70010820821ce28a00e0070410c20022451c01021010832800cd1040081001c30443870060c10050830020400c34801830421041840011023c60c610518314238210a0c80440491c50c12001c408410044200004200c148140042
      (Nat.shiftLeft 0x1810800850430050850042011d02c42050041800470110c21022830800060021441cc1901400410000461c00010811445c21012420c020408004c0471000c20410040080440820450030070cb0c104404300a0cf0c10040430840042020001040010040400050852c819900208004644734204108100000210610400004b2011c104404204a2c01410400041020801c02400400000c20021500842410440031030800831002070000c20820070010041020830840010010404c12470000400c00c204200134118604308e0423421800410490040451830401850050c50800c00030832040800410002ca0461400446072c40010422c60032020841000000060044c208c0411400800c52cd0031430070010852c61420c80000c00811030060050430480c10800000420c204c0010401000c30411850850440420402801400c01030071000431c40c40830c20880432c800704208418014a0010000c10830004c00451800c510000004e0830031820800470800421412830420411800800020c11030000810030424010420070030852000400012812431c300200204004e0400c104d04000100f1c10410c00410030050410c000908010018400005c1012410c42030410811420420000141c010208b0870010010020450560000420070413030040020c820818108000004200100d0030820040050c80821021c204120604004108000808d0c100a2890401480431c01410c30050ca18204004104300200610504104108900604408408300211010a0c004208000c0c11810840020c10031c30801861012c600040014c0400020c00031000430000c11020000430410c00080000c100010200218110008800104200708a1003830090020d500000804004504014108c28310200000a0c11512020811001800012010c004100504004120400614a11108300304e2894c408300008004e24300200b0800c000824318200518b0830000090840c404700600110304510700300c00200100928100108010700300014d00604a0030831430c108200000d1400c10c260918024808301d0041800080460ca4c30041410c00d700900210b0040880840030451810081021010000c008574408204110700400b2010030001400820c40810000050400c314e0410461000010011420c10c10c31090000010431c00ce00024c0041850070820832050000031040140060c424720018105c1000820062061810411000010020400c00062411810060c40cd18004000c00238408008200520900508210000a00020408200400d0050440013400401ce00a0800420861040022410c41051400411040410030050410000410c008804214a0c30000800001041840010421800400401470c10400d44c80460050010801811851453420812c00830410010400050ca1020040001160800030410c11c200920500a0400431010c21800961000440040440c10400472442821440c10c10470810891471c40c610a0431840420000000801411431c41050800c104e00404a0000011020c02892100801c00021c12000000c400b0832c004501124304204100324208400f0410840402850400001c108800208d14410400e00a00104a10204324b0c00800420051872420001000401063030001401820010400c00830010c00470c50462840cf1851030020800030011cd3cd09400408304108620808114128108500a08600220008104608b10b1c80450000c52400033901000400850431001080400c40c008504200200134c0023040c410e14808014104224b00120d0450810842041842431851040c80410400420820820400010453431c42010070420021c10001032c800108500214310014508310400314004814344504218724100a0020081810000c010210610204004004a0811822412400470022420020840870000450010c838410200614011104128204600004118b0004c50800c20cb0470c00020c424204508318630100418300404910300100104000300318500300210008000000300400500a04020004700108304004004b1871c21160000020090c11ca00a2c02000001010c40090150c00820840010421cb00810e0410911400050070c12c50020893040850c004000a084082045102200 12288))
      (Nat.shiftLeft (Nat.add 0x0401471020c20820070410cb08604c0000820010420410040011000032050000011811c11c12410810000022423010430020450001000000081000430400430440020450000820010230413810830000090820002000cb0070c404108610a0150410000070071400c100010c04308304428254318500504100408a18200704500e2010ca1850400410410c60020440420826c12c40420c40c104b0000821d00010440000460811892401050840010c00000830061850870860c70012c000600238118000620004e0023432442800400c30c31830441050820c11800031800471400c424000110500104600a0ca0042c50471400401c40860040040c42460430800030010831040420843441000842080420420000051000810860004480040c70461030420001060c31040001040032c614410d0000440c00c20400011042c51422000470820451860031021002080021c000108208100304308b0871480801c31010010da0411440070c004600c04004008020620308218c1430490020450801871010000c20020820010012020441812810000020442020c00070c000100414220404000208404100204200a2440400431c21c40830020420c40000000060092cb04a08d04318b08110000a1c10073c51002070402c30830c80422441c80040043c61830830001c21010c40440400810001021401432c10000410840040c210104b14004404a0842800830422021050850000c00410430850021c10ca1c304208d04604108005d0020022410c10800023400400860040000020010c010128504414609104b1850c10c204330804410304428804104500104000118210024010404034a00d0430002002060000480800020410800050810c12c00420060020830c20420410d00811000421040810401020020c02c200420800228300308408404310408a0811020830c41010831810031020460c00040c208b04100b10300008320c0590030020400c000a1180460020020845c308500218000200404400e1011c018200218004208204111600008414000204004804008014314a0540820422c10010000561400032020450060811881c20004850010800870421060c30c10810050000031820442880810c01000441012020820800031070410c00c634014210214220304514308408218b0420000400430041010020800801010043040500800000010010401400400010401400030020c50060080831831021010431050001c004104e7810000021000400010c81930c83010840031c100804b0060c010e0811071830841420c01811c60420451800802c70000070420cd14610004210510000004004218d0040c310010504008710604814419b00400024018504004608810100c1c30803400014c008a1013201410050c108000218300000218100708000410714014405700104308000008d0000010880410010910050005400820020c50c114304100d2c40400010401411000820811030031000000801830820810861002412871810010080130401c30c01810431070440022420411852820410400401c53001420410460032c51030410830c00420c114004b0491420040800062452000841041070c20c00c710000300708710528a0800861000c50800870030c30000000020030051011c31850450421420c208504400110f0400423c000118200000c0030c11820450410400030440c60430020020070844011420010c10091812010030440010441021c100410420b0801c30000c00001430020480030020441800021c20020452000910000070002811182412011802040841800830440052030411800410040c01040013440840c500104508d0030411420040c10410030830000042400410882cb10200208400008308c0820800451000030001c51810800000400c30441020c50482050c504d18404000f0c00420451430020000013031420402060c60401c03411c108f1d318200e2821830020800020810420000810850c308310404010104a0011401c204104100600410024510d00a1030c30000c828110c0090800800460030053020412c51021440400801ca3430070070402460050031870800c014214008020004000304310304134b5011c1204001001004
      (Nat.shiftLeft 0x6c00c10421800843011041021c01043001030cb0021c51840c11041000000800ca0450021810040432c20010020c12860420410010432c10c50c30800801040060420020051c200311904d1420040420010012401813020880840410020041c704004008a0050c01010432883461810403470830c80c40c21090000c01011020c40461020020020400431860810820861840800412800c30030020810c20c008114118038a2490142850471852000030411080c02020c004510604b04104400338400200900108004c10114a1840000460440000001061800000830410060490440080c50410821100443010000030431000010070800001c009400c0000054420410810040400000050400020800001083020453400480c10800811c008e1000030050442470401c808104500304200a0000840832c000c10400120308b18300704d0480c204204508208f0c41020821800c100708104104511308004e1880020c408208100000004304304400100118504030414000100000304404408004004010914210a0050460030420401c11c92831831414411cb1441800820c40c304224004008204700e1860051c304814000014304108d0000820402481c300508204118050304508604208000704810100410028c3430c10860020030020401820013040060c000608608300201704208300804404a0420410441821c10010000c034010320204e1060440041494430c408a1c20cc0010030000051823461c100a08211008b2400856000c50d40444c31010c01010401420850420c20811851451092410042450810402011100801423040821450810420010090c80821021010432401000850040810010c62c010114024a00e08a0020420812004880400881850840010040c40001c70c000100500104010300e28604e1c41810420c01003c20000010431411820821c13450431490000c100308108a0cd1400401410050c01050440c80c20000420411010800021050050010030420800832010c50421060c00044c72440470c10411820840c10030c00081020c00c30411040110c00440c110410a0040850002430410441411060010c01c50041010030010043860021020810000810000010011001810050071000000000401421400020810010021090803030840002080020410000091812cb04534000114310111204d3c705004014304304e0000c40c300004308000e0421851470401c50c30400460c114100104b0060011002810801430410820091840831010c208200118a00704504014518300310d0002050440070030010871430c20c600100008510208b10200210e14000100008604038410008314230b10100518410004a0001000850411001081841c20450421420c218208118708a00304304114b08818000110300730400b1400091c00060c11400c12040000c20811030030c000a34004514300410108004408105308100204104204714c0811810400811060830c01840811020810401420c210210008604400310d0410400c10051052012052060400420811410030831412041410011001410c00090030400850c41c510800000100130c10400d0001110c200000008104b0030020000810432c10000410400c01830402400c00001892882432431420401410401400c30050440800401862053460830c32850820922c41c104400d0461001ce0800841430c20820420480030400410815824800c00011811c310800108c1810810410810021000040830440851001c10020000031c11030470441400422440820810011002851830062c52010c008600110200704004214100d04008508200100400009014008108010208000005a1810c704a0002c410c08374108200a0011400441030001010431044020c008d08c0400012021030c600b10004b0820402410c32480011100030010020021c03c80430001420421021821430490800013420c600e0c700528010520810104d04e0440030c208504304100004610128700d0c510004730500008415110a0410c10000010430001030822410031021011800471011000030810051400030411050c30000000840c01842850251c30c90020452880000410410440c20490c10c8289080004000003084002600 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x1440190180450022010000401800400413050010030050430000cb0060011450c918200120205c1813c20090030c70c50430041c02440050410c110138614208208110204114d0420401400802c10090040430402c72c30c01000400400c504200004200a0401062031c00420c00071000010c01040420001040052c30440c30000010010830070020c400148104704404414400a10114a10500000008200104104d0010020820400c40091880010c210100700310514008010430604014308d1c13002090420c100501b3c11040822870041011421000c00c00410400020050c100708004700014100200008338b1010831010010000890812020820001421432c304b10b10118400708110a0430002880cd0c12c00411072420823020850870031020841040000d06000ca0410021c00040421c50c70c00400030440830010011410421030820481020000c11830060460010c40021c51c004014828204118010b00004304610000c2430802440c21800420030081c608708218110630214500010208024604410400410504904318104434514220004004004100004704004608404700b0142052450400c00420060010010830050000040840010010040c50030450c110104108100b1400c10810c200310028410100300014d0c70420000810800c01480c82010121840800c01010000440802420430030131420440401030810c600800300510008808210510700800a08300014828100100210412000000a0040440803020c408210a0080010c11020060003c51070400c02450020010001000422032c21801430010061040430860070c604c04610000204304c0400020490cc1430c01810820020553810481001030420491802c201000030000800a0830010420c10000060011013410040060410c31900821420c100118018300100004018210400d00014004518401d2c104100015010120300d04900a0840421020440010040850800c50c21831060010c91001030020061080000000cb0010810040c21c01004810811820042430010031430420021010000140010070400040081800810c110108008b0c93410072c300200610004008300108708300200004000000500200000100404100a0c20011011c900100038334218d0470821430800430c01470400c00420810801140021000000802c30c11c014300000b08104000208410808400100308220008304000700508128508018108514908c10604504108304c0401030012440041411401020000830831c80031020000461010080012550c10822011450010000c11030800030832080411000092c10451002440c20421450022850000032c20441010c30c60580010490c30460080c008010210614600404128004410900c0851c30830021820841c00c31813021400430020410c00c304408404528000a0824840810c014220e0460800cd0010441401420400420c80440830831011000810000820020423400031c00820c20410461810000041000072811030031c00c20060c304100750000108008150d0431c10813000cd0c20003140c01c405230614b2000870c00420820020410042400830000830430820480800c40831010020431410420460080020090080800010830801820000800410410540001000c90010c100708000204700008004104018318408114818018700308100100200d0c00814450c01480060810c01c01440000000470810021c71800800821040051812010400001421011c008104b0000440010021040000010c400300b00100108124600400204000014a00008e0035c10041030000821c02c904008818110408308518230b00008100400408020d08118604200500d1c10410820800800000c71d01050000020c82420080c41002c11490000000010520010c90410001420c20c20840440410050881410c40821c008204308100010010300100610408a00404404500210204128010008108000008c04200408000010a0810010810000070c00c200400010a1040da0800030031821051031030000c00451810452411c00861050022890c00010020090c13870010000000860c10800c20810070c514604504308108004100e0430051821090170421c11881c30013001c1
      (Nat.shiftLeft 0x0421801400820030051411000080001170061c01071c20090521412442031050c31402401502c00510020810c00840c50003c00430460040061480400c30000800400002420c10001c50010820c20410c30400430c208210d0411421042030000820020460c10800020071070020021c60880070430831420020810011450420000400010c304214110000010004300108104004304000704210520020008e1011021401004041881000c20500020c01070c210000e0420800c31830832471832810003022c70011c74810c91010000040410400441880cf0820410840450410010030400401000460472491c03810881400440041842c00010820c60850c200204204108308110c0000100450010810410400c111408004600a0810080400031831030860450040070010831420022000c200208108210500210114700601134004308c2401010011000c204108000108314308110204104d0420001830812c12c104004408020004004101110508b0400800011041010002000811060c00010813020021000c40c60471801001830000500831c008314100a2c30010c20061013830012420800000800070800800400071041440c214030d1000430000821c61020040072c014c0030c21052c51830410431c60000c30032400150c50412011442a70400400400c80440452400c11831020040c80470c000018e0801021401001811010810410800040840490040401420820c10402c30410c10461511011020c30042400c61800c71410441000001421021000400020440010840020400c20870860050021063400000410050021810050440c30041830830400c10870cb0450041441c70c80031851441020801c40000542000c604400004610b0000050850c80410420080031010800830c00411050810030040840840c010300c0420000400c00c70431031420000400420000030060001000841010450820c20450430411051022000c34840001870050020c80020030071c10041440c10c114004100014b10b1800480c40010801010840030c50001430001020091850450410020400cd0001c20400021811c104200010208a2c41830450800c10420421000050400040041040850001830400030000811c12c10040461430c41840c10401400800890011010410021c314704004318700308200b2800840002c108214808600000200210208004108010204004d10b08d0c008d1411811820860410c10400870400820060011400010820420003c30412800c11810441000010820000023030c104808e1000051412800150840050c000300008200008404408a0840c20482870ca24a08010110000208208310b14004008204e0000031c908008200610608004300204200300308400304a0400020032080400000450420850041001800030010820400871000410050000021400c32c10820070000410010831c22c00c10000430000020840063002001cd28d0420800000810830820810050870811410c80022800450012834c31410820480400c30c20071850d02c100100e04b0010c10030c30c00400c61012830820400430020430c40010c00461413020000c00020820410c528504038900600008b1410830452820420001021020430800400240810070863c404304500400028504210108310400e3850400820800020021820c614004408008500308c0401c23810832c50471802801810c444400104220000020200608204008408204404a0030080c004200100308e1940800400801402c20824cb0c10411431c114204404c4c10c00442810411450061c504000000308110a0820810870020040030410020040802000000020010c72010800440010000c20440440c100d0800400420c02030052c30001010420450490c20000800100820020810420001020010911400030c00040041053840410440011862800c30401c80410400c218610510804001000300104b0022cc1440440440811813820811014440000822460801010010041421002071881410880400030041071400041020410400400090000020001020810410c704110108a0451061870840410434021870830c40470010000c73020021040430c00c40420410800c10000c70402052c0002089 12288))
      (Nat.shiftLeft (Nat.add 0x0490441891820090821411432411010810002410030c028300104104000404108400c0c020308b04b1070420840401840c31800020410422400060050811010420061420431410800000880000c60402c30821d12060460440c410a1060c01031442460050c01020800410c40830c40401840061c31000111000843030041050010801c00860c400000100008b18718104b08204104400408110404b0421040830010831c00840410040400820090020030020000450090c80440052810822000050041031010c918204314104004408214004408010b0030413410400000011860000140c010104c2030c40061c10420010800c308a04408404210620204308008404d10018328200110608400008904510400404004f14508000100300200000f0421010800080811040810820000420c410410144208418d1820000000c00400c00c30421421440000900420013470410021430431020d40810802800082010410413030c11040c128004504208500030a1810c000218b0010471000800831c20c00801430030001010850012830410000400860061441810830810830400040810000020410010c20c50d140000130508908200208d04418004b04040d1801020011010c020a0020020420020c30000020400860060001020400430401080000c90430460421060820831880060c10820840000441c210608200418e0031030030014401820020cd0c114700048810a0051011840030da08b0c20c40000892041420412500010810030074c63000820001481000092050421070010000c42800450010c00000020020000402c504e0820811401411811400081040021040000000041412421820050c30500081043840411010000033020800401000020820c20040070020820c00402803050021810012481020801000030001010021050410440010850030411431830000000c01860410410830430801050041c30000880041840020c508c0000440040420008c11410471831021070810c51400030020831023472c000210004220428300a08d04504204a1441400020010822870854440811000870000c218424108414110404b2800020810c00400c02010c200408104104b14510a0880032441411000810051861c41071440830000000000040421412050c30c94472c00450010021440c338200400b04200000c0400011840000840000000820430011400820c910408104114e0c82000030c00430010401831811820012d91881c40460c400004800218004730b0010030821041c104d0411850001c20060c300310a0000400040030021021420810410830c42021022c100200100000410204c1000421010800880420030830811430010040cc1810040013420061050091041c00c02012451001821402402830410031800430441420070801023020c110704a24100000600118104100600304c04004118004104920408700400c0810c50850c008528274008318000314020108a0021000030841000011001022920040831092011810021c01430013400800000442411041411000c00040420433031150011025400130030c41c00420031021412060800441110411020040420c10c514114608100b2001810c700400e0440800c31050c41030c11820021882c008c1822c20860420091410050040400001020010010ce1430c00423830400000c50040400c504d0032410600411420880c70c10c008104108234410208110310210500028204d0860020102460000020870020c304100500214938614108b00b00b1c144800200108700004218108214410400010000008d0040410450800050ca0860822420c000610410f0000820c010001d0470081c11010451000011800040000010931430c014004138018600b1c304200400224604700310018020011548310300104800d0000040000c30040020010890041040183800c008a0801800060020400801051040400410010030000891464c00c50000040420020000840c02012420402c10000030010810050460c82400801841040050021011470090442c214a0830c20040800034811871820042c10820c10821480800433031810c008014a1010411490c108500500100b1160040d2486000010140202044
      (Nat.shiftLeft 0x0810800c01c214114520034110304000108120210414118008d0851022020c504108b00a0040c20401010410870961000471002001800c01410011000001800042c000b04300d2410430800010000010020001011c10440441440cb0000c30460001811440421411030810c210030108404208310404714a3800401801020052c401000010104210330500304c0000440c320004124310c0422010460d10421801402040800841001c108214104104208200b0010410020401c220108634329000004124a0010801021c01831402410430c204504108000000310400d0810110402c604534710230514804804018214010824a00a00f0450001021c20ca0000c40c10c10c70400050c01801cb0852040810020810050460400010cf1410830810401420c20050c00811c81421cb0c20033040c210a04004128804304304204b18420000b0800810020000420820410010011811440401823c30010c20001ca0011810000012030802001040430430081842c110400500b20108304000008b0ca0c00862841020010003020070c00000000410000420421870c20831020040031851441840890c10070460020c20471812841400051c30430410400432430860430880841000871800801452031070050831400811c300704b0480000d304010b04b04440008218200310a00318108b0403010031ca0c92c10430cb00a08004004000004110510600004b2060841c11821c32000000090011010430c104310108b04500208214100108700b04000008814d04b00014110408b0cb0000880030c21c31003c21430000c004404600104318004e0010070020d20010c50c314304210200218010834110d0430400882061440011400931820001000060422010400cd04038a08000000100900310500008a0871000080c01000400430011901440120060420010030814030020411022c00160850001c208004b0001060403401000442800441832411820401030400012021460410410010400c10410810403470431071c30072d00063401100031c42800000060c30820c60c00c40040040040420ca0830420401c21020520004c00011800010022c41c91a10800421041830420420000cb0921013830800410c30480021c10420820411070000010070410201010461040011021000800000800811c10411830050000040800030410000421850c31020032030430400010431460000810000c01401ce18310004004600414004114b0870c31042c308704208c04234318700104118200100000918010004814200e28008314214a0c11501830060400820012051840800011850461030c304300218e00408a1842010420400841000c008600d04408008a0000033400801c00050c004200904508300e0850820411000c76800040000c10441c30800482030800821060c80410800404c200724018430708034630640a0034020430031030860010440400c10430c400c0c10811450810400000400c60c20470020420c004108b0c31c31420401000400010000900031000402443000500401082c21401080013070020c10410c20410040401c00000400041820410401400030400010021430020c21852800841001000020050010030010400065530001013400c30450810c42c30031820400010c204110d2420000c91002011401411800401004401011411c300b0890431010c31810430420893070440802010410013431470041430810030830410020c00870450c80000122000801080041830c10021002050031822061c50090cf2001c21820c00c10461002c204108100008114810000c1823001800842821840020031000800030010880440080400020830c500100604104720920504119400104004010918014210710e10300914900300214008200500200010204704324800310500800300004110210200504024a08000000208614038110420100204708600308310104e00b0000480451020810410010000c10c228720d3480c104148010000460a0041070402802010020010c20c108504b1070421410843400811801040000894020c32001050420c70841860421080060040821c21811151471400840c50024c5182000003147007102148003183081180001081141 12288)) 24576)) 49152)) 98304)) 196608))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0x00408004d0440812c208800200b00b0000830c000908108400200308414714104210700430c30218408500200a0000461001410820c10010000c504008324000218504410004020508000410010b0810000400800410411c110204314328210e0830020460880000801020430410021020c30020010421040c30420840400000021830011470c208104504408204008024b1800420001c10050111450815c808108504104014528810e0c00041840000400420053430880404440c008110000510314d0801030840480471012831460c100b20300700008208010c0000422021010432001021840000020830802020450800460000020010c73830021940400801410c610110c0442050040460830410020420810432440900830010170410400010033450010400021100801020810041011040420022850460430c10021410c904300210114011808204020010100b0841000410170440c30400571010022840100420820462460412810400070c03c10c51011002060051410080c40480401411441821410cb00604310304520b34000314308a0020060930851c90830830020802810010080052811c300210c0800c22c10000c40c30020450cc14008604010010808708700f0050c504b08218800b0811c00c70410850d50470000405430002410072800001441001c000408900600500e00408400000818808208204000418504008010004614200118020400000000b0410c60830090441030850040040800844411091020840c41431400812890811421000430020c400804814010204418b0020020820460431090870420012012900010020800403030ce00414218a0830c25821410400002420400032c024004204100200110204c10104300818b10200b0491030840060002810070800820840c60c20c20401011412420010c40471483401010832c04000c410108214b0c218204000208008904638300504c0402000011000070c20c208508100400a0840c00420020080031070812882d40400461450c21c214104001104000000d00310800200518608110a1471cd08438210000900300300e0040030401840410c30c40820420013020010401440010010c80003030000002020050030022820c10800410401020420440400c804504000408220300200208100100c04200410018200000708114404110004214c18300100f0430541c00820010c00c304400404a2c50051000400400410090011810000411422402061862804c41452400420041430c32040410001c20820831060050420042440000040443060c00c80020c02410451080020110c408108800004500f00314000d1800040431c11004811c03480401c90440c81430040822c000e04200510c0c32830010840800850022c20000420002810400400820410000010440802c30411042853880020400431012040840000890030080030970000c700104010204410108600208414f04b1821030811001c108504008208638210b08200a0cd0810000c004810018b2430421420411821020854c60071011820c00400400420071800c70040440840860040c000304310110a0420040030430480020410821040090410411011040401c768500e0410860021010000420001061011c700000108c1011c304500a08300108304200008300600b1080460000820842811400400c63084c70c10121011011010400001002c00830052410460400030c00400410800403401060000860010430c21c10440860060410040851c30001020040451800451040040420400020400401c308010118004208b1461850820c00030400840070400030820442022012c21010040090410800c11042840411003403010020401000800000830410880001000480404c11872010400010080800870820020000410011010c00071461060802000010062410c20850030012821040950000443c01830c00442001c01c00800020c21405c104e1490c30000010050830840000420c00c40c804520210220914204808338004208208018008110500120704108804c00e4c11020951851c100208b00408200104224304200024108e2c21c80070c01c410214204100100000018310700108108008008220100434308b200006
      (Nat.shiftLeft 0x5c00020892c810318218108100014c0c50840000c200a0050040020841020400020010441000400000820053422430892c40c60001c008e1010410891c53070ca0000010400021820420000c700004818900010000700100a2801000022812050880c30440442c00c20401010050810440950050844430020010800000420400820411000c60c334a1021000830821010011550411401830400c008110b04300504100e10004e1950462010420c40430820c40832010870420041020440851020820c20c200808b0c400a1470000c60040c11070020010040000c428010504d2c31c60020c10940011010400420420020471000011490810451080c008008008200510210a3850001471090060c10400c704400418100014018a1461010020480c00012070020050090840000001400c40810400020430010011020000450010c10820020430c008104000c10008208400404e0481820020c10840420820030011840020c420100308b00c0430010841811030432010811040070040040030430022000420c400400300200614508024204604a0c01810040010c02070020400870c50421c60111010400c01031910801030470400040040011420c400508210120c18b18400d00a2101812d104c04e0861861c30400061081811051030870411061800423830402831001421840060c00041031400820810800c23010c81821020480051030000800c50430810410c500b0000421890c20840440804c00030c10430400401451c00410c108010c00a0812c00c51430022800810050840804c108304200024b0000441880840860c00421030460450800420840422830040010400030410801400820420400411080420c200014004f18108a0011020050c30021060460c210604210338708100100a0812881010c104b1840c11421080400030412033050430010461010851030000001c00021010450011c22400541020800431401401030c21410cb00008000208604300a0800c40800030032022000c20001c70400c704104804d1024c024208800428108508200e00714500810a1010820850000c01c21020471411010c408200204a08404400204208300200018018700138010108200304004114b08204208a04504100a0400420031080c010014108d0490000c10810800490910050410020441c70411010002060c20420031041440430020c00400840001010821c02c50420001020434430000061091860060c00000421890890840400410030070050080402000810011450800c400300600008308014308c0040411870020020010081ca0400420c12400001410410841401ce0010000400441840881050401c31401440400443020011032421c20020490060021020420040821420c00070461083071852480000001c30412c304140904300810310518a0060810403002011c20831c20860044021412010001880c228304a09000000200104e2440841090c010110828118208900a2050430040830010000020011011050850840030c20090830001470c14c00c00000440441000831830020021011802c318110320510504310308200308210208d0040c004100008d0440840040c11070861462c11880001450400c408204c0012030081012800910840010c404500400200128008154428408304b10500c0c000004500214214009010100500424410214900204c0010411420830000890090411420471462030c028200500004300718018100110a30001404100500f0001450510c00430020020010040c01c50020802810000013c50800830430421020010c80810811c200104100204214300d0020400c708000200404e0c40490070440400c00430c52410420412c014100104314400210008104004000408200118304004810111810200500210110020314004114100e0030c905404308500510300d0400c40081820410cb14008108d0002010450430810081432001400811050800c20001c900104000108014b1810020011050820800411840800070090c02031030852401040011030002c30c00400800412c01021040010832402c31400400400c100304404400f14a5860831832000090c40890400010021c00c01420082c404310408708004a102042 12288))
      (Nat.shiftLeft (Nat.add 0x0c01460012c80421521420c20c20044c70421021c00820020030011430400c304a1861430c40470401020450440561811800000401020040c00840004c50020050810c610c2400881820001061c408908300b4840420c01800401c00400450090890870090400c40021820073801430800821411000801440850c10801420c118104208108308110004008b10d00414204104304004020200414144618104020210208a08604904a0430442010870840011441431420040820472450c20c10000030060831020000821030830820420810420421400010430800001021410c10c00400810c614010615400d0c60430802020420815c20831c308404108204b0860c60040040422c60801000801c70c01c910e0010436820010480430002c400e0860050c310900118d1070030c51850851021031020100c50820020030000044411c018304404000d00130038700c1032c104328f0c20420001480404ca04208408004010108300304000400b4830442400422420011c12c90060410c00010070050010021084c81820003c408100208e0021000401822810001801c41820010041c00410440c208504300b0020450021030c81030010431010040400412420401000421000820c10801800800000c100000500500008b08104d1430871420c30c10011c20020420042021000043450c30030c10400000020410c51020000050861520c01080800430810030810400c51c10c100324b0c704914400604900020b14010d24818708100008210304100018214014a0863c40c00c50051010400c10504820c408614008b0410010c204420304220124408018308628700414000310018330108021000204300004014104408400a1810800cc0cd10100634008e28400300218c0441070080060c114c1041010040552420810050410420430060020040831080423930400890072021021890423c00010801411011000441420010c01460013410400480061041430030450850010013030840021cd0412820c130318404004020100004100518200204e0421420020c20001810540000001430800800c10020040c61820410c660208e0010040446cd1c90c20430c404800100204110150010000118500200010308b0003440c50820842c10010031cc3400ca0400810070400440460030411010431461860420021030420420800011834443c94020411043000061811020c50011830490c404104418908408400008108200004338200500008108148000010008008104128014a00004e04c1050002c70010430cb0051430421020c60c000100010120808014104010010500100424300408114410a2013830000400812841000c00141800040410c50430c32cf0821440c41470020001ca3080c41040410820034800821420440000402051831450121c230128104300104200408300314408200804808300300e1410470061c10440010cc00600300414d14f0c41011041c11c10010070c00053810000020820221c00420800c00420020040010c90830c00c10420c00441000c02120400800420021420820400050410c710300404010900814004700130404a0001840011420010400042c100c00d2800800000c204004148100404400000f1091400d00401411891420002020860060400c11d60020410800420020450831080482410040003010820820010062c11400930800040401c214100008408b0400030411042cc0810010071800011810c82440010003441800c30c00c11840c30040031020071410070c12490801001800851c00810440410040c804114300300200234008d08a08400400504104310308000500300108044500718b0c12c218704604e0020c10822000080440450c00030820042060801412830c00432010041800812c00430441830010091421060061040400021811510040c33850411023820c40401032020010061044c408000d2001850401031c30000410411440c01c40c30c114508300400f2090c30440000010460120862010cc2800821060c92030420800880ca0830c40000051830011830000420000050030022440420811821010800010800400432431020870003816803441000011820c03ce0c4044101043140100082001140082000
      (Nat.shiftLeft 0x0430010801011800410820400410c50c60cb01915410508410208700104204034b10918114800000004308000000004514224d0ca00308108620404114108708508320008924410508018408004004228104300120104014100d18214110110b0410041010440431c30820030c52001851c30440c11840030820c01c10821830c110404100d04304010110407400104308018c3810420c008018320200414a0410010910000c10810c40450800870001434441430020460840420c200000024608144710100038210004d1052c21030400040800042c100600a3000020001c11420820c20910051012000480401450020040060140810810c01400001430090000460440410891811c40820830c20440000811c00421c20010840030000c30400861400830010001c70c614200014e0850430820400040420430040822c608a18400404424510014310e0802400000060010c00430410002c00c70050c01000042000410851032421ca2420011811c40010090401430071800881c10000010410c00801002821820002031021001801850010040000831042c20030840000421010400002822810050410c00c100110304000104008114d0441050441041022c204204004308000000000004004000608320010b2410cc1001061411480c40c000204200620108504320a04104b10208a04f00120b38704614004810d0420421820090030410861011cc0c004230000008514108610200300b0c124014214008410300218a0010020000420022830020021860c708814c0540020012150440c11480011400c40013020011491010420c31c02082400430881841861c104104100508900204100004b00b04a08700408014110700008810300304008418b0000c40c40051880010010c10021441020c10d60402051800821403460871000031032040c41010080840031480021062c11000412000001420501040010020810000020010c10400430860010000c21c81001041012c01020c00011061411011421402840420490420410800820411431820ca1000801410480c20010021840860401410820401020cb0831012840860c20030402010100013420c60060090000810021810430cd00004010000304004318804300000b0030410c90830431820c220504d0021410c004000f0062400c50402020880830822850010400840c40400020800401040050402850d00420811020810400410030830440c004e2c30800401021c210400a0000820830881410c62000400010820401061441410441020040562cd1472052810811801820020800410410060c71050cb28308200200f1000420411c00000c104400508000410c0801050401413450450000021050c21800821400010401411800010810410840400c40000410c50c70000c11000800402850062c60881000830800c90c20c700008014224508b08008900a1490030c000100114d04308408c04418010008000010010000110709000100d0000032020c21c008410014c4c024804004004a04010500d1c43010410800420050041000071800810831033000820000c404810b0000010820411010410412c30821820c00010460460000020000c33060850810420c40c200c00d04130610e08514000a3450440440800062501830430040800010400030400460810440021481880400151ca08628108014110010210210020708310008d30128304e4c02ca0000c31450091010000050471010000411c30000c204300600004b0410821002012400400420800070420c60410c81081010000411060c00811401001450800000011810420860850c80400480800030470030800430820c20c01040871030420410400460443c23803020403c20941020852c00010442041001810820000410c41011824820c50c10430820000860c01810410010050041411810410002c20c10401800400010801021c004804400600910500100818b00014d04000008418018100404004100304a0002c500a0c00c408a0810c61c31420413400400051801850c514304200c0404400030410800400021431c20c210310114800404b0820022450060c20400010030000800c32411020040420c41800401410430020000c008008100408204d 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x0040050462440c00c204704e0020840102410020021400060400c108100014b0c30020020820414430410801001420810506840470000040483c900504414110008008218204300400518204104004014014220208118000214100008104000300600410310608300128220c2010021061440010022800c33571421c10421400c30010454880033040c40010810010400800010053450420831901080c00403800410820831c60410070482c40002000400800000830c204208218014104520b1c70040840060c90121c10421040860060000410040432420810c00c104c0420000470410c100100200118100110704308b0440460880021000440834c40050400000000041430400021830061023870820cc1c40420040061800870402040c014118a0041c504200010314104600200b2012811400830472840821020460c200008200104c1040001c30050800000001060000950410410c20400800470090040012001010030420441490010000800071c50c01020800c40010400422c11852010400c20460411c40410800000c60c70010000410421c30010870470010450001c459318318d6811020800060430820061c808010100d0011030c12830040050800421002c10d208114904274208304a01004514110814300214210514404820000008e0440033410020403820842c408020b0061c80800010c00820011000c210224554100e0000c20c31022020002c50010810420001831001010c504104104600100224118020618000018404004010504211200500200a1c70851820400020010c60830032431430880020440431010000001471050840030410c10810800011430c80412941c30863840830100c90400410c21450c310000c08104004204200000110200000c0071c01410432840440420c114105300a04214e00214000214010b00004a0051021460840420820000001890800050021012c300e0081420420844800010871000030011880412c51000460860051010030800420400820801c50820001020480400814c10ca0011c01840060040820010c00ca08008204204100114100404300c08200508d0421c22c00c80410030021001431000010020482400800030430000040000c10462082801010400c010504e04700104308104200600018304020000208900300004a04108520200128d1851010080000042041060081c308020034001e08204308208104d04600504004d0000820050000002661012070002010050c110200c08b2c11400440830870000010c81030011031020430570d004204300500504604c1830c300018004104114200a00318104810208105004400504908008908908124208308500318000804000104004508200404010004100908234200110008b08004b0811c014000600404820308600204404404e00400320504318120304308104a0411c71400080010021821812060020860020890c804000904120410d3c008700e0801400060081060830400061410000410430c50061030801c010208200104838028f0400030030853401040010030445430c00410cc00018200a0410433810001420d00011830031c30460060c31840000011c00420061000ca2440842c20020401000412c20800c20420c32031401c804304d00000408a2820c62030003430820800402810411c034114218008008504b0970c20400413070801410410840851424071400800010c20830030852411410000c21432c00474062010002800810861011080410030c60000411c00420010011010021011880430001400051c02001073011420c12060cd4020460c70d30400410460010c00053010470430810c51422d50810040810880891011050400030431051070850c310800300050210200000214004a0011460c61c010d0010840422ca1020c20021022800421c40400c11442820831c10010010010040450410000061c60481010d00001821c10010c100004300008e0c020e00400e0405080400820400401032800821462800030023030853020420400841400020c11021000071cf0040c50c60020831410c200200010b0000421c57402451000400880c20050810100000800860c2004001043203240080105002040081004041003
      (Nat.shiftLeft 0x00114500e10004000808214400000420f00f0820401801820c30090010013070800c00471401820420800c00880001c00000c70871010820440400002480c10431000810821040820062800010001400041010c00400800410401c404108100a0010005810020080411040400010850441410840800c31c20421022010822c008310600908510c0c11410440010880441c41002c40800020c50030832010c31c034008514500708e0800802010810c40470c014100004804a0811001020830c808404508008500904008b0410810050020010890020400420442c008205404018414204010214014304000114804000a0872401430c20420040401400c008a0000c200200900008200000400001600324304220234004b0402c804510104410208008408204304b0022c00850c40811001c40010c41040832011ce3860c404510c0810060030830851400410c50011401c404328100408404004100330a3821000801850060800802000c00500010061841c10021000800800cd0c004400d0c13840c104104000000004d0c22c400004308104214120a30010300a00010100615210914110104404104010e0c40800413420410480801440410401c02420c01400040072430840810221020040170850001450081431800400450000820002040071420800041020c10401002c00441431040ce1000400021040810001440c00420401c40410000431020400000420c31400440c50480861020070420130c01000831420cd08000008024114200300410109008b0800070000810860c31810422c00411800080030c40832011450844c008200214c0c130008118004008b0010c808008400118704110130510200a1000810050000050c304d08008910f0c10440421800011c10000c00440820c50c30011c200500318108e08200a1c800410008108808604100204004124018018100b0000070810000000c10012050410010460411cc1000c40491070031032420c11c51041070c604208b1032081020020040010460001c61830431010011410010022000410860400830000820050030cb08008408110018608104e0432010c610c10308130304008310104220008110600100000104004418018100320104200900600004024204204034104330400a18624500110200204708400b1480470c00430501070c20450071860420452020030010c40001830420433072050c30c804004a04010004308000108504001210e0420011050870001031c00420000c00841821800040820001410440410431020030080c12430402800020c10cb1400440421000001400452c41040011400c204108b00000200008218010000018000c0420010040470440c00800410021000020450c11811030040c300200310708c0c10080020011c000508a0440490052c30010c10810420080c004804a1400c20470800020c008310000104304234104200a0801400800c418000704e1470471052000c11010010031480c71050050471830042010020400c21000d01800010000001892c80c30c61850803832ce04228020200f0c108008400808704800100000214200000b0c204008500404100408110100128d08200508008b1020894c70401010c014418000204008408108514110310a08308208104008b0020000471041810841420060080812841041060c40000c00411021842c20410451020010440c12800011081051810c11070c00002034430410410010cb1400081c20010c200400c18000004000024e30404010304c0c910018518710b14000400c00408910308b00208018200800630008508208218a1400c60022410050440820c024200310404504b14a0402c400800200a14b0400050011091420440803660420060c11000860840820c00400820091040061840540080420080801000010860410840040030001010810000010810000910011cc0002860090423021c20801800850000440820c00890020c11081010060021820c10030411080c11421c22011861400810920440c00400031010402800420c82ca04100108b00900718114300100404108800d0801820c01050020c314400200010700104a0c41030886031001421801010461021012150010c00020c40c1049106 12288))
      (Nat.shiftLeft (Nat.add 0x0440410040461830832c30c50470813820020c00c20c018204000200500304408d3020800000040070c32030420440c200108c08604300318108404108000f1402c10890410490c10040840410020420c12c100210300b1010820020001820410400c30441c00430000011430811040020411800060460c000400110310408414230100d04108e2002450c20c01020c614004d30a2010001420c208010004000910500000100300c08a28300000304200414200204000318000510214a0c10430800001410450c204018204004404004008110104224408a00408450308b00608308738008200608004004518e08204d5c90021810c90020431c310504200518b04e0000050490c51810001420440001820810080813800040460cd2430c100108018b0430c210200208218214000000200020000b10804000308118100110210608014404618704129304104218e0011cc18800a1810013800010050830c400510008300f1c320104000208400204118118308108b04008000428200508100008204138210510804424204000214704104d2040410812401c008000204000410004c0c00430000090c204015004104a0461440010040401431c21042c404f04e2000021050cb1491cd0810010074c404600320418404004304104018408134401a00400201908100118300a0031c20c10c704008110010110500004104114d1420c10040c10800050420050c108510d0810c00cb0c71031040800420850c30801020441810060c100008004308218600018504200000204a0001800010420011c60010410413021010c11011010c10c10cb0800050851400020420452c00440420880021050c00402000000c400108300404108118100200200004a34a0010000c10081831860000420022c50410030cb0840821810001c01420423420401440c61c10440410401c41c00410080c010114300008904100000010428940414100020028414518f04008310d10000408204e08c08108400104a0041040c00c90410050410c41000871410811060421430000860c108300d08000a0c02030430050c01051cb0c014200014210030100400118100004504800008118209d0000c10c410a1030031000851000400080080c82800c010515500008500a00104108304a0400c01020021070441820800831010cd5041840000c100408404108800010d10008200228500408500118000204410c0c10012021400850400011010c014000204600114400000f0c50440401960861400441c80400840001c210201610000104004d0620800810010034850120890073002841000440830421021021002402c10010450000041cb00a00c10124004200000110500100004700618008224100018114008d14104428004020404a0021c90033c00400031c00821811400053001810080033430412000870440071840461001000010820421020440470450410000440c010318108300208140204f04610100508108014305004e0401810c020a0040c41c80031030820810440801800491010021010031410811010851040424cd0050020c00d96040010c30c04c800208228504a0011ce08004424020408108034318100208200908710214000008508000910700200314818200d1810820c30020460011400c22c10014c20480001c00010400400400481020800c104508308200c00114304020e1411820410861001810c12020c105820108020504520100400108200014010204014d0880401530050c30800000460040830411400000802802100810000880870c10020000022c400224508518508504b0000410c20860810400c11c100208000004204000100104004800504a0841800010010013450004c018b08204510158c0420802c31c30840070402031480410450820030840000800875c314910104500d3410020411840c10890010010801431810820033801010410000c100204004c0c11c01811c210b1030430420811810020c204400300000408200004b0050040833443000870c00840010441440000800171000c40010c600108c0000033051481011871401800c218424000000005d0c01460416020440400413c008504a10200214704300008308200008a0830c4006082083202
      (Nat.shiftLeft 0x3431080810401801840020c01040810020c33400830842c90830400881090910011001072011830420411801c114008100208004b1c30811410400800000051810c508400004208610c0c30060840012000c600448020400104600400a1000c00820430400830850c51050820c124220628004d00448720604100f0850010040000c208a1030400430401010020400030000c01050c510414114200024008b0000030800c40030c00010c20c10030430820421c00422c00801080431000061001001c20060891810030000810021c11013030050860820430800050865401001832c200000014305a0092030c504410404d0000840c204424504b0001430000120c50050002c304104308500224300204408d5981011891850000033041000011621431063820022051011012430030081000001882083c00410010c12862810440462891410050850431440020880012433021010400090150020941440871000731820020840451820800c30c10851430850040c31400420c00850c03810011c10401c500108224a1880c01830040021cd0c210128624104f04a08d1c30c20450000410c90440003810413830c10c51c72502030820430483414410462491421453140850020402411410840830410411832833861410c61821020030801011c304100b1030411840001c22840c30080000830820830810871901012000c108310100008310004110108504b0041010001030c30c51010030000012020431000400d014200204a0c00010001400c324d0c73c00010000c02451820870041402c00031080800010800001020c000b1020400c204221154208c04204204300214104004510438518208020808430500a1004810420093070880030870820880010450001060070041050402040030021033000440020000820000820c30420c50c50400060810c004708a0422c00820000c30c20840440000460471c00410031850040010430000c904300408104814310010400c0c20c10010800010860820070041420400800020010431050421020020050004c00063011990c21c304410708514008610004204b14710010304500a0000c74010800cc0000410400830141810880c01440020011010010401410c400408308300500008128504008108004024208700000000104908014b0c108504d1850c01000861410440c02000000030001414410430881830440060840430420450070431440800c41861060630420011c01c92042c120010900908208000124025d0821440830805c124104b0800070010001022810430080040000080c204408110110100400801604108138a10301108308204308100105b0400c00c10800020c60c400008d0830410010410800000490430881800880130c01400400801410432810002010811880800001032810420000c32020030820001421000870470803810c000504114218300108208a20e10500600200a0482000400810401040c00810000462000c40052840c41880010000c01810451012c208600510604a18000004028500000200410008100500014218000214c1020424c21c50030470050810841421830022431c008308504300308204308610204508948210004800d0010000d02c104319020c0020001820000002420010c44492800011010420c01432c41420c028a00010308808504114004528010004010e0010850811040020014c14412840821110021410c208400004a2061820060021000091c21051021401020051403410050440830020440040431c30811430420440c50440111c500d2c01c52c00c204300104204004404000604c0030000411820041001010830400020080403000440030040401890430420c70450020420011050410840c02801810881c10010c51010031000c024204d2413030c10801080080452080400420012c00400400450c11410410030020404810850000030431c30040492002c51060842020090460001000400c00030420430001020810c10011002c708c2430c42441400441031800010051c00011c30010891c010208304848000200104100100600a2020030830820071002040c210010410408010e04030308234204210400a04118110a10318100204000018504800c 12288)) 24576)) 49152))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 0x00300d1010003020812c004615400008014808104a2081870400c308300d18c20000000400804a0931c00071801410000820c00810021011060490080020020820400410c10021020810072010002002c40811481000410801050800430802c30430402831481014462020045810001040050830810c20020430411070cb08204004b0001401831460400030c21c11812001441c00030080c208608000504100404308008210504300104008300314404204205700200600710100048100000200210108b1060441410471400c42470c11430012031431c618008000304208110208100614200100404208004304100304b0060071c40021030820400c00010090050060410031c210308500608000310d0061410431010830400010c000f08b0c90011421020071491431480811010040440560010112c10000830820890010401020031010c00900020471c11c110100928100308008308a0800050810092820010020031060041000490030401c20951800010c30c41022c000e04014d0c000210408200200d1401410810010511010841410052430020001811000401050031420000841820c100000800504208208700004338610304c0030800401c31c20820050810831820490c500110d1451c00040020810c10410042900000000400810484460800c30c80810470480440c010004018450601704100608408c0410401020000440411c20c10052c20c11c000404200008a0401411811430c80c01420810470023400420070402050c50400800031821400853811841891031421ca2031410860414c108524924a1430030030811813c314100700208504514318004200204108128409110200110108030400200004a0402c30010411822c80871850010c61010040852010080032050070000860000c00420c00c50800820810c00411020020c20022021860cd0430401400830c008c0091c16830000400090451c00430012810c40830402010c00451041430411410011020820901032160010821040030410421800020401020450062830810442800010071800010070002020851c028408a0800431820420050070c30831090843052830111420860410440011c31c210d0011400010000020400825c41041800c200200300208200304000708204c08b3802c20421420810400020040c300001009124200304204108310000400004000c0844c00051c01882c22461831c10940c20c42c508000300a10b0c02000020c00490000c40c30000040840882c20401431812002000830000010001c100400008410b0c70010400c31800811840470800811850c30441400840040000c104518300410004108a0011031461010c80800400001410040075420401000810810c50040410010050001040410061041050410020850c60420c60802890810424c108000000b1830051c118314308010404010118100300000430021400308004e0c20c13c21060000c304b04000204414008418100c0820010410431010811010430440400410420d41410810025c02011011c10411871022030031c310114020810118008400120304e14720008408d0801490460800811010821480001420c000a0001801c20800040400451840461c51022810420800c31400010480090001040430002c60810c63c40401800011000060033052031010800c304610100700104800209000314000400000a1010810470c51400010020490010c30c300500808300208004008428020d0410400000c50000420000420140080050c004504108a0030021060010c00c104410b00100804c2060832830c20000441010ca0400010111041831021800c20010810841400430430410460081080800c000a0c114110104314200901210400d0441050d70411c20c50841020020810840031880010042c420f2410010421080450823c20410010441062032421001040c004018404b0c00000430c10c400204300200d00404134e0800810c61031021451021801031410420851432021031822c20012001c704d0400420800400441810042810901c200100e08104024100000000218000314910114000108a0411090c00010cb2010820440090800870050820c30000000c01000000820062ca102043
      (Nat.shiftLeft 0x0820420890020010820c00871030410401450c30020400410431050022430840050430060470030040421820406040020800820431040841830042510400040810c004308008a08004d0020820c318014105020108318400014900b2c004100200208200404210200000314414000104408000000004508010a0880421510420c02830c50540000093430030051000001420021430010050570030401c20d004620204404604004108104214218408304e0832410c20c30c21470860880010060421010851050012c31c110000109c08201b0c424700204b18208a1c404400a1420012400811820001800c10022060811c908108d00514504a10304310d04030504600408b1420c608104608c0820000003830820840000003430021091820490d00001c40c20410831852821110c300004008104400900930310200020110408404201620004120204d1c008618014404010104000800000b00308304018504410500500410c1020082401050401030053821411060012874840400470470040810c10020400010010c01063420041c20c818000a0040c02000450800030c30441020401800c40410c100004208108f0030c50045802c208f0012020c11810411c20420800401470142031820050040571810801431800410490941462871821000000440c50041010460c10030810031010c00071820020892021880001850860441431420410003c10d01050880c20801480420c40021c10801c11002002c00010c30460430000070c50841810c800300310734000a3830410410410410890020800010d704200a10b0421490000850c41820830011021050412030c100604200314b0030000c01c30430020451420840c12821020401830800020001010860ce0000400c408908d00800a0811800400041033800d50c61021870402800400400010010800802410c41000440410812051441c00c104108404134410000210104300200800400104104014b15308708d0830012800c10430410020041471050030c808704601104108400708304808301010508610a1460410021001400420810841860010001411471002000003020021431ca08310000018008538700204824600400110504400404204008308900608110900100508c0c014010210000008008705a3400c11c61802010490450000c100800d0c41400420401820010040431000830020c12870830030430821000410010831022031010810011000c32040400001052010010940410010000021420460400400011441c41440c20841c21830400c20c30820400000410020c410400108100510d1411810480c12c41422400c40400440011010c611d0080c00043026021040000c90820970851020040c10400070c400700328204209b0c00002023822422840000430001832020010410410820011831001871040400800080810041040420830420410c00c80810020400800801801841441010c11031081c20411c12070411410061800441082050830400031041400400400840830c01012060c30432c41420c30800422cb0401400841000080050810800050000800081032021051c01000441031020010480430090c01011000020801030476c10401431821002420870450010011810c304308504110004700010114504a10508300008234008204b0c100008400000c4c804e1c10440040000830010c00000421813030840c00850860c004218c1831c81ce2400001c50450841801400430c00030810c210d00218118110310a5c20031c40820441020500c008508300400300a29410e0001020010400830040010050881411410051030c41040001001030050450050c20002c00852c300208008604610b24a04600108200008104b1020c308320b04e0010450031440040020432800080410000022020c20441000471820c900000600e0450810c424000404008608214000000008000108104410804208110220100200128e3000472011832810001014c010810200e00400100204410618008014b0410400020440000840410c00441440040440031023c01490020002c008c0400020030000850435c20061840420d21800002041c10810010c10020c100314000938308300400c0c21d9000181001 12288))
      (Nat.shiftLeft (Nat.add 0x0820822000020010010852421010020c32021051850802c20021c60860041030440040000822000411cc0041481802401853021030050050020050002420861c10410004830880820000401000ce0440410810040401c91021400400400010091020872c400a0031010c40cb2084cd0400810810010c204018104004204010200100808004b2401490020831410992002c40440840081011440870881410800010420420c10011010020021010c004200814000720000b2010040c404804300100700200204400508318400414300300018d2c01c200008a2070804031020c10412020071800040040041820c004100108b00b0451080020023030410430840030443021870031c50c800208014000704500210210908238208e08408714204810818104004600e00500108b00018000008101100015604d10e04004e18100700b0810c314a0012c00040c004004800110800708810318104138410c0012c20420480d41c60c60480000c10470851050430400022820810400010000880800c204718208000004a1ce0c408414008c0830c00c10c510c0cf0440d21093460011030041040080000010080090420120030c51001430c12020800880410400820861002440c504214604a28004a00704d0c30891861820420c124108104a14408618b0c310904b04000414108110a14408014600800b1490401070021401830800070850c01840010801061051840c00411820410040040020420410400411430470000000c01c108718208c0030010450073800461c900308b1000060100850420410c50410c40460411830081040c205b1420030040820021c00811420401021000401420040c00462c008218340c0400540840042860810433c510504804008004308300211404300b0881463060031c71450c82421480061451021410c10810821022c50cd0021401850c70020000c11810430440011020400c11810810011451c60c400704104400000204204728038a04108d0800000c21012411440430c31c01432140031040441012000050440020820010420020810030000c500000208d1000010420810010830460801008400430c30402040800400410c20431401030801420c70471000400c70410420001410820401010810020410432020061413400c70c20010090890010010410cd0400030020420cc04210408008b0011010041050800c200204204110500404b14308308404204e0d40480463410081c41c008924a0c01c714b0450030c10431c208400c0050431170840c01821801021c318200158104200308614914b0430c00001c02c51051001852c40c444f0450c40030800800c50c90070040440c10c004518200b0410520810010c31831021010861430420441800460431402401840c30000c00420810010050000011841030c50410402000051000810000821030c100010508d0010c01410082440420440c310400104510200100100204004000000a1050000c40c01811071420090001cb04208100a0090190810061820c120b10400014804200000604014d2c20c00010420020820001411090440050000800021812c90001001003410860502011c00051000851410410000020811060030441811400070420030c20401030010c40000160000001420400460000010880010420c01000820020c00d244004d1010000410041c20011c304210000414a0c23481001490811010000830860871090001000011800481400860431c41c41c304304304028004204804914100000504004200200005a08104304204000410100208008704000008310108404010104004214a0060030cb20310000400108508504018008b0800011420c00cd0450c150604640414300d0c00030102021810810080411820060040c200210408a08014000304008000300010d0042c30c214100400300404008038b3040400000411850411860031000010030460000011c30020450430830420020810010c40070880440031800430430010481030830854c00450c010004208d0821c50061440c100114224000204804204610c0c804e0062c30000020cb1441c62420841011421800000810c00400c50021c30410810c008014500004124000408e0c02820c20c30c3082
      (Nat.shiftLeft 0x10820300508100304d2400c00420401031c208608a09508010b0cd0c20800dd0410040040c70420012461010004c21410411c20040400831000002c03004c50440011430820050020c10c90070070160010010020600000040010060831010010031830441801811c108808a0830c41800800020050000491c50851066470470811980470030c524318100c00304011200010800000000704514c04302214904510200005d2000c01020801c00840c10032800404c20c014b1000801440c03c60871c00cb00300108000d0022c508b0c50420820c02cd00100304110318204000014110308700004208d00000810c0c01801c50400020c20c83400001000410400020490831480420020830411850001890040043c00400830891c410608410e14701600004704504b1060820410060800050021060080011850400811030c018100200018100008d0810410402401010442441413c00410480880441800052430400400013000510001000051001c010014110310b2c408a10200514a0c50010070420440450420020410841000070040530400820c02420c91400870450c20000020870850420810800410810061000c90c30db0402c91001820842c80c40411c51820020c200208030800000200004308008110114600a0410c70071410000840c204204408400000018b1800c80410020020410810413000070050050800440011040000801813c00011440020031421800010c42020c004800108b0000401422c008100408b4c508230408704c0c30000820040820820020c30c21041021c304a14205104524238108d14204914c0000c70c80001c000008d0090040811840820c42804800800830c10011020081043040070012400010820020001011c10412441811040432c61000810810400020431031010042811040050420050020420030801060c50005440040c110000204204500200008d0851050420440000c10820431821020c20450c200004100015d1c41400040800c40050172040c53411801002c10110120400851420010091420031ca0010400430430001410c10d104200308000200a1111451831c12910ca08700004f1010c010614834d2880060c22090060491800410002040820092411420000400040800810412810400400c40020000881840010440840411482863850400040801c72410810050440800810421000001030860c20000d520604300508408818210024b0021c72c10000000c40002c50410481010400812400820401400406852810020800000c21010c504400b04704008611000300100d0411421000801411040030801020031010c90012000421010010410c02810010421020410040c208004104b0881c01860060801c00c60000452430044171810400c20870420001401020040010051c208214300000100324f0001042002020462040411004011c82434d40410c200600b0430860401431820420050c01840c01881841420040080020800c614000204614208204714308134d18324900800920300b10104d0880030040802070cb0080011cb0403410000002030860040800401000840c00400010410821000c00480010460870000800800420401420c61401070441010000021820442030000c70840440414480440431d400418430100200410b0802401000400810030400020c340b04700600008214000404800610324834318410100104208200700b1820020c20820412041080c30460412461011010810000420021400000820820c03401820400800801450410000c010108204404f1031c128210404a0c21010411cd0050411011c00410800000060811cd0011820070002060041440400c30c50d10c10001400c30012840c20c30830430410081c10830020801460c110038d04108404300b0020c01490820461810873400800cd0002000050c608004120214008a00e1000030040c424d04a0011420461011460cc04108904400808600b08204110208a1811811842810820c008318620d04020618108d0800c108320b00100008e14018334b1801c10450810400811490010c00830070021801450420c10c20c10060800050420c10440410c20810c1001002185002109043141009006100080108086040142 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x0020410800081800462c118014100300200008104500a0830c70800840021010830c000700d0840800890013030400030860c110610220204510318014300108318e0410470031d10421551cd1810020043031000c01cb0012051c00861001c41873010c22c204200204210034b0c50c00c31c70430080c35870800c30081010002020c10441c204a08030104d04304014000300308008000200e0c400100a18110b0401040020080000820850801401401040480c70450001c50011001872803010412c10020010400c010100110f0081830421401050020c604d1000821050c41040810420420020830821850020012001c20401800410020c91000c00c10020052010000c114401d1850c10000431852850c10060040000060820840c20830821c42c11c20801010001811820050420440011071c10070080460830c30c03020410000c508004204100008614400424200014708001604b0080c20c310034b1001060000010800490020073000880c02831042011040051020010810820050c30480c108d2040810030430040401c60031830400c00000810c00852820c404000404210204104b0c300614b0410060c00041452081c10091040943000452004820800032440880801923020422813410011410410430031842400880410c214200004418004618408100614108210500000608000b00005200514409000710304304208030400108000000114004500b00434314318510000810b0441c00402020833081010400040042870420c20c60410410401420450c01810c10030c00860080830001400c01800421050410c11c101010104404214100500214c0c004000128608110110000300048404b10008410218804b0c30020840c33001022c200418404c00010204404010109604618808c0c00012410800020431430000010830001030440000420410c60830c104d0c50c200008914530b08008300304014110b0421010020c80811000820802010021821460c40c41801430010030410400800c50c004700a0400800030401c808004304100904104a00118714100230608030510f0880010001450841022400000021401800830570500000800021c01070422400000010040c41051001020810450470820080c20451440400450c30800822820460010c31030870400c60c20432000440c70070021490061480820441030c010454b00a00210b1402060020010c110028324508110008404104000408a0022411810020010000422020440c11400010841000040cc10000500104200308010a0c40001440020800801ce1040400402c01020c80c200c0c208120c18114020710a0421000872800c10c00011040050cb21308808008404010308410220314b0401430410402820000c01820852800830030520031042c00010000021c000100204124810b1c204a24110100110008601918300008210130434010800000408834214a04004108100610314010608300a3850881040000471050432810000810430020c804e2830043481c60431440030081001812442431c60040021c10840440001840870481022c81841051000441440040000450010c114004108000008018200c00208310d0820c200a0001c20c20010020002010830071800cb0cb00100200010c08500308300800200114000100008208114018f0462030413c00470800031840840cc0030402850c11802050c208404a0c00001010032450420dd0011810000c00c20000410412041440430c50020420001800491811010001000490031030060010001874050ca00808204010200100118004204200008134000008228e0c40020430c10440cc0431e01450043020470811020031000420033050051c00000c23000c20c40c00410802420c008104004f1080820420910c010218b0c10020c30420010060800040031030811081000432020c110204104314114000810504408020000210014700804628008010a0031071420420080010940020c00000801c10032901821c008110600100510904305424118910004514004b0830400040020800c010901000a0d21c50c31440800841020430010001c43811021801830020451850c70020020801c708714018704114004004204c1021c0
      (Nat.shiftLeft 0x00104728320e0040821470420010820010481430840021811870060400040830010000c300518c08b0c30111400c30c500618500300208c0c20411020811401403400030801001020000050400410010000000010033c300b00000004a0400800080011840c31031840011041040070010000001831813c02c30050040001440941070c11000030480012010000410020810000410000012802850000420c21010c20030021841060800030400000411800442810020010462c40021c00840ca0440430c20002050830400071400880c108801b04110104100100100b04208904320108e2400061020810081012801c00c10060401400421410040061c018c14010b0460410431881840022c00020450431470020440000010840c80000c104100000004204404004500700208e10104104604200108408004708000500028314608604100208518004100518004208204a0000800c908100a08300414800110414b1c20060411431820080000820031800820400831410410010070030071840430c10c00d204510404000000004a00004200708800014404100809018300408120104c0420411010c608440008004005010310414e0800000840031820001c80400080040471000400c438004008001108c0011810c51422801491030030c50430811481410c01c11490411000020090c808308104228008a1001c10c00020090820810c300c0831c600b18e08100000910300414e0030010410801022400c30031030c71401800000420495460820000020820540832c004900f0051093840411030403420800450400c10080c004500108e00108000a08800014004400110010a0c364d0051460010461410432471411c200b1051401020041041c30820c50000420cb00504114208800300a0061c41c60020410470800000c20021824800440450060db04404a0c00810040c31420430c50840000800070c01050040c10020c01040c00020011500081440810011023230c20461011832510110420010020420400c010800800b1800c81c00411090070000070420080411420c210304008200300200c0090c00411800450440011020030030411000411820030000020c12001011800803051040440c10400c40000460830031000570012090810802c50000490832010021801c10041810420850431010001830850000050820041400010000c44040481800c00070c000910000100100840200000000108004100110200008300204018818204a2c01030c43820490020041400c004108410a1c01400c214108010218200004200108300100004008100000110500c04608200004500400e0401c11050c00021c02811400800032c70001400420064810420c30050800841c00c31811c208600308300b00104c08038c10208004d0091c40002c20012000440000061c01d304104004508900e0031802420431d01c50002050060410830470453421001810c00050c408000810120f0450c20400c118104338b0142c02030080840041c90000c56000521c000214344718000218008800300408008308008204404004004010000a0800430420041040410800812810810022050040000401411801480c30482cd00410210f0811810c30c02030080440430441c018700608300008200008008d0862040450000411400030880401480810401840400800016040061c70000432c13830850c808200210100a0800020841020432000010012000020010421c00031801011c40c118500a1020c00002850000050450826c14c10000410050010000040030c018100100001300804104600108008004404a10104710008204c0400861000000830080c30011021c65c10c310414824904218104f0c20410480440832000030021c00031020460450c20050400000001842c104508014108508600108a2000020470001c00051020400400c00430420441000802001c01820850060040010022020010c82411030470022060830420030c214008a0480410410510400c31401840c000008108504509000800e0080031071830c204100320000208110200500010d11418410200300a0410450c30c504008100000300018118b2830431020400420440411481400821c004110000b104 12288))
      (Nat.shiftLeft (Nat.add 0x0803830880831400000040473450001450c400110028a1c00892031480401022c11c10840810400050c10442c600a04108110200208b0810800c50000000c40841800010430810070802000830820160801030c51800020010040c120430514c0023c500908e14e0000ce14a0020011420410442cc0c31060501070040060c20001410432801801410c00040c500014224304700a0430420400411c008034104120100000260020000214304010208104310104200008000004404408c04004710004715304410328d0010010c01411840090420420c414108008400010100024108308108408710310010210600408104204220414110104218104708310000004410a10c08018508b1420020c00801810420130010030801811820820831800011001cc0810800440421000000400461880c01051001c30021001440870100400401870020010030c70021c00400432001040821031480400001c000400830200a0431c11030030811060870800c30001400440022020860802c30450010c00030c20001c100b0440820821411050c10020010100c30010011c604014d18f1800420440400810820440c00c00800c210720b04000104100708f0c324404308a0810401c01050432000400010840021421010400440070880430c30c00820400861001c10030030000190812c804d14108200100204100120104604208114414000100e0ce04414000d08204300020a11300200020204508208300504a0451c30420c414004100b0002c00810c91060450c00020444800430450021c108e10104200404204c04b0070402120040030040c010010d1020090020460010800420810400c51421460c004118108000600204114014200404a0010115030400821420c00420020000c40042010c60000420420800c70830444c600000104210000118008104114a0830050c30040850000000411430000820440c104108000808900308000104008d1800850020810420c80450430c400134000804520a0010070852480060042400850810890400c00001c00424031031041861410000c20462820c01002450422041810011010420000430470000c64c204a1000003410c100518208308300000228100800200908d0c51020820801840ca18004200110014320a1431040030070440450c30010420c01011c000060c2440040870020c00050411c10840c10030420c22020120000001c00430091400010800044c41c30820c61011491c400010230404a0480852000850c00400810410461070010c200104308a0490080010420041c20011040400c700018110a0040010851800c50500421410451452c10080412412802011001410050000011421c005708004d14e0420811c10480041010011841800c00041c50040c210610b2c31c31031400010c10833820072001000031831c400100408000800008004114510a00808d0410400091080471842010c008200204110218000210200a0c408a0421070870822450c40400c04400c104708028104014608004b0411411020030c20011481030400010010411001823450010800400c40430020020c30c00410ca0c02010000480040850430420021011060440886000800820433820c108000900400204114510210108418080118318024310b0400000470830c50011c21030820d000010a00004014014324214300c0c00012002060012c30401c10c70c52510431840c10891071430820050020420850891800220000821020062410001011c10410830022020c108004404204200e3081400000500471cd0420c018200310000114b2020890881800041000040830012030410830c30431c80461040031822c22412410c118300728108308404201300001a10200100310228d4411c004f0840050030800082070451911400051830802401801450830400800821010c21000050020c80011401431410041013800800820000c30810400420c008b0c01800031840001030851820800414c00400000c70030450000021860400463060830830401010513c000101a0452d51c10c51c40841040c21020000c81c71800001050430420420800411410810821001c00440830420030010050800901c10850c30012412010801012001c0
      (Nat.shiftLeft 0x0810060831030021861002000800c500200a0880000860810470081090c20c104004000620204604b10a0440430010432040410000480851ca2070001070060800040070000011400042815820000020c104508718408208204010024708b04100010008220028a0c12c10c00c20c00813c41010430810040c10040500450800c008318014100c0000430cc1c50410870400070020400000031020432070813810041820410130c11002080000470030421030400010421400c20060400440021c10080820010030011820830030421450440000410430800810000450040420c214028300a0c60020840cc0410400c20c404b0830430443012c00850000040450800031400c12000480100410c204108318908220105808104300a0800840c500004118548008810904104d0431041482160c10001060160800c50870821400430010010020430462c10c408000520704000a0820400c00420061010001470400090840841401001050400400060040832cb0000030d000a0801041020ca0c40801404040c404204200e0051c10890052040400000400411c00010400010c73c108100000104300318208d08000d00000404018404b0000821021010080012400412840882832c114214210e0420c00411c904310a04000e04004008104514900404108000a0851c30000020000010033420c218204604000e00610204404200428804020414a00000000104314d0002c01811ca1810001c10032412080024c00800060410430000020c10825401082430c21400c00850410000000400430410820c00c624d04614200314108b1000c404b0411821420c41000410090020481411800010071000400430461850c214010600800204308b0841010820c00891810800000ca0031030020400802420011c70412041010c41420410440451400830430c208e08400408500204904000404b0051c30010480420410831062cd0060431800c414304a0080410490c52400820860800410011420c00071002856c00c30810001801040c01012011820800001400810c51001c11801841820400c30422860420870451000c508d04b0cb18608400024008d04004304100614704200a0c00440410811450004c70830801000c10401400051870400c20040c10820433090401023cb0810010041020421000101cd1850881831060813440400022c201301c0420400090100020021830850871c11c70050000000050410081000822840021450911c100300204318008410f10100208010204a00408604308a0831000850060c22020450420ce04900018f2c50c21810840820022030c000d08004200a0000ca3021820400c00003860820450812c008804100e0c10401441000c60c304108100710200a04c1421451800c104514800208008c0040020821801020470830c10000430801c200010b2400412850041450c00020000000850802880481000c100d2030070c30cc1060420820000040830840a00800080c91801060811ce4800001032800c00830801851000810411832511c12801002c118800220e0c01800860000c104408e0031881020841800c50430c10c12020412810040010001c120404008400e1830840840811491c00430401060ca0160401420800c104300c0010411100420031810c00410840c31063451412400872001831021021c10440010420012c20453011011050440000800070c204114204404104605304404000304b00200b0401001060c11011830c20440010423032002c00800411023410070440010440cc0040091020060c10c000a1410890400400000160c10c32c010108004310a0400001420410030040401810c20090c00480c40ce04b2401c10000800800043000420810400430080401410810040010821065410003010c908b0c000610025e1c00100800c30c10400c600500900010200008f04010408704118d4400970c104000310204100000018420c08100404d0000120440021031c32c104b0830040091c004d10304218308a0400400c514400108d04000008008700010018400118c2ca0080c308000400010004218218144108118000208200d1430001476030421443030020820000810000024820020c21452030c00080800c8000000 12288)) 24576)) 49152)) 98304))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 0x0c02821810410840033451452020c200008004600104110000200014424904108001414028400314204211020208c0090020010840820030440000410c500300005800904004d0410022830471810550030883421804c10c80421040813842000080c10450820020811800010c52811510430130c000b10d0040460460071003800010800011023834820413050051021000820474420440830022440011401020450c23c204608d4400030841c20451401021000441860890810c50421011c42400c00830040c20001c00410420c12c10420401041460001000400020030811053440412450c10441020030010c01030810011000450411c30002c21820440441810070040c00400842c40d008110400904114800300104718d14414400108200c0430c60c10021822870040840c41012c00030020840000871c20830050000091830010430050420000400c10011410810000480480410400010410011400400010800070020020030070400400890070020410c004b0810c30420431410471c11811c00430c010400c08208114524c0041820930cd04304004204118604224000620020704020a0440483940400058c300910230408410004c4070c304518b04700328110548000104020000c0830c008104404000c0410021830000821800000050c104a0040442c00450880c10050820020c800200100210010308a0041432013c50c30431041020451010050800c104308004104014308018320105610b0021400c610100008f2010441060010c00c10800422801010020060020430010c20c10020000810811011d008204110100004200814a1c018808c0420800c00041420831833c40c00020410051090010822c12000820090910021c00060003c60c20842c20820000c00452822c10c408608d0830801c40510020400800822090400830c30430000c00410c22020c10010811810881c01812430410400030c60c00400040080021800820831030810020820402c204100004210308a04500318354a3030030c40c10022420c408008100000204920008108014f0820c52010002400810001020000100c00413021c10823cb2c00c000004200420420420208504a04218100720404008000000d0801050c02420220870010c31820c218010604828108700004300000108430d1c10000481030c400f2000410050002810820880802000000c10020422850ca4070801430090040821001030421041421d30030421840c32821480410020831061840030430410410021891483860c10402830840431c00c40042c72040800830400081411401070001000840000130011c200108104210700a1460800442822c00402031030041430451c41810010011c20430844022800060400020010411c70dd10418210124104808000100b0c000c1830441810820400810010850c00440060000c10010c01810860801c70050c20440d32010c000260108828200b0870401413030830801092400020c01871000830420011430800400810010000030400041440031420450801880010050400032040800810850461811420460010400000011020cb0c60420034011530000000000810400c104108200600000104508000400010330004304108504700d3040420401810493481821010401c20450820840c63cb1430420000010100000422140413010910c50410830811c80000000820000030410053030411820800020070060420011820020410800440401842c600614400d0020400c00000434c400104724208d04610000414110704708200004420024104e0800030402c228100e2c04040481460040c10400800800001000440850411830860020440803042082001c01c21c30020410c00400000820432401810481c208b0830c00081060c014c0c00020001410820812430021c004110a0070410801090000080010080440463421500402010820c300604b0000400040c204118e1400600020010041061030c00880400010810080010480820400d02810801030c30011420810ce00200208210214a0c40010430810cc0811010420811451912c000404120310610e3451040010420c41c30830c50822030060010030000021411070410010c00422010411c308508b
      (Nat.shiftLeft 0x1020c104310318004304100024204714a1811000c10802051c124a04004b1c104308004114c1c20481800c11040411850050c218308308228400204008805028410234008024210100604300400000004108a08c24d0c11090c71840800842451401020c210108308100015414008b0c10c30441852061c30410400820430801540031454830cb04300508604408b3450811410440420000443811010400490001010411012820841011070411031c538004904004204404130110400d00110c0090000840801c10040c02850010010842050020400870c40411030001010cb0501410491450820440850001443c11800410820480440c430004408610f00104108014718b1804c10411032016820431020c00c20410420c61800021c00040560000000420410010451493413824c00010000812820411800c11c010300314608304004200104600824108a10b0410810021090010c01010865811831c00c004000018200500100804000010114004b0110460c20910810440c00000800411000162d71000400061010400402002910080cd1810001480820c20421cb0000c12c008004004214b2860c41c01841020051c018a04400100a08004008408000a00b0c01451080051060800880800050430c30020420862860c50020430830041040c01c21064c60411010c40001440082c208700314108210700404200114000210000400600000310000410f04d0030050830401440510d40c32810420c01080820850001040420811411450400462c20530410040820000070020850400c100400310400b04605b10228c0070c10483420451010c10041000080081001801822040400070400441051c00c10020840080401801431510832da1001800440040430c000108510314100900104010008300424000c4c40031c200008000204000004d0851c30810ca1010c40d42c00440001800c300418310010024204500218518010408008a4081040410032421071043890440c00001420c804430c0c00821c20c90431031c004808504928204e0820470c10840042410020801021060830410010420830800871c10410421822400000c208300408204500a00504408000b0830020840c20420400c200d1000870452000851400050440c32c40050040c10020021820c41020440441401450c11410841012050c104d00108908200d1410800060412000c00ce1cd2c10440440821840410890040c11010810460020431021421831413011c12850800400420410440021840051031420810410822c00001c01030010422810820800041062c11010c60010010080c23000010c21820411812040411400412830c30850811842df0021830c20020002c01820c30c20410420c530110000114804000010204002504a0070031020002c20810040c11410490400c22020040480840061010050c410018210004d0000040161040020c100404004500500300200410621c1000810810410c20c10000000830031421941052000800c10031c024b00850508404000708a0421440860c304208204f10114004014004000410e1852010081010810840410401c000014400508a18118110c08400104200400518100410a2c10841840010050822c40431450442400850c60c60060c70472815c504400630218214a08910104518020228000004500214114100514d0400c208804000e1400c00050401870400030040c11400800000010020450460812451c60041440cb1800850c50050400400c41000850810c00811482c12c12031c50081020401470400c00820420c60c20000001800840091030052c034c0070040461480030820850020430021860870c41801050801410c600204004308024d2850012410511100400440801421060020000000470831411440500800000090c400000408000014100400004900500208404000200a0432000844cb0021841811400010c22801c200a0400421020012c200010924208908310810008110200a08200a18410b00c0c01c40810442c30823c00c90431080430030000440020042004c01020020000000020422441c118000200200814000100800410304100028401c0000410400400821420410800430820031100401c41441000070c4000 12288))
      (Nat.shiftLeft (Nat.add 0x00100100408420700100204008308004210114004908009f2c208818e00104000524004110804000300308018d04304100604e0040010850870091130c01800010031072481011c80070020052800000410010810403c00800420880430040030810810400000000020871421c010300230504410400314004028604a0420011021c00850820451850080420c50420450800410890460101050c10000871410801c00003c20001c41430400000820881001421841030000030d00020152460430410820030001c00000012420841c01c11000001c20821800514000451450030021410402c10c00040420401000c10000432010010430810822c00440070090cc0ca00104910e1802011083421800c50831c20841c00070441800040870c22910030440400850490800800410020040400c00c40c60460821420040c110400000508204714304310608a0011440110002080440470830004000020480050400481800c504314108a0421460c10803041852410c70850421823421831826881410c00cd0021030c71c024004100100400208008410504e0000cc0400004800080810410052401011010070002430831cb0850421050020061800420441c10c10c500700300900600700704510d18318e00900008100000b0030010050010410000090802031c00812890881800020460021c31000451480930d31c13411050061010c10440040820052050410c20022011020c20050000040440440020101420420001c40c30420440400c70411c20080801412012020410450010820054430400470411420000020400c20030c83c70033000010c504b1083871023c30410030c20003c004300c0400430002c10834030020c008118604500724100218028000f0c40423860410040c10430010000411803105010040820020c01030871010801850020c21011010410470040050c70071402441c00c10100040880400830c058704500310b00801100104204100000118000200300b0030020d00411c00050400071421001870050800531c30030820451400c304200000210418008018b2054400011030021010c40800020060441443070c41260d80431020400020080401890020c10420830050850040471801001850871000491450080800c23010c22000891001c00400c00021090010410020441c210154310804200500d00308200e0860c10c10040011040040063010440000411020400873820411030840800c00851490810010800800400000480461450850811010830420460440c80410810940020510800001061421401411c80441020441412461030810cd0c70413030010c20040403410440430441c00c000020208500110400400000204300204405a0460440011000000c404400004a10a00004208204309b0030830482c404a0420821811422421c104118000200700304010404418b10100c00301700100c0410010420060010820021023420800c000504104300700008c6430450010c410a00200304108d0810902c000800210010024c0c50c030d04a0020410861c02010450c23122c10020c000010500314414130e0472070400040c30011880100c304000110e0000440000d21420030011400400810020010c020404000c1071850800040851000801c10060450812430430c80001820041830830481841002424810400000450420070441850010412c34442001470421800000010800060820080800400030c10440c008b1430820830041c308000104000e0065c00820004060040010811002c218008618014600008420028310024024a10000e0000420811440061810080470c504d18000e4c30001c500b1010011090441420801051410411420010060c104600100204004008b3431c10270001820024030da00408c08410404004600b0c00901000810400491420860020811830410410810cd08000100c1020430140412001410030000880041010400c30450010811410c40021804400800c00020030030401080470861051400000400c10c22802060810000041002422470041d714604e0400440800420411821030010880020010040c02420c000310a0480440c10c100008310000900000208108308f0024420440c31020d000114410f
      (Nat.shiftLeft 0x04500700200000600b0000501010030040401430400c20091c01850920822400430060802050140040c504600214a00744224100004a08204310b0485812004410000420ca0c71420c00401010030031400420c110520d0021010451001070020860c20801040432030000801820031433430013400430441000c30c80c32022453030451410830c104408000120b0070400ce2801440400010410440421050400400cb2001c10000530c008204008008104a0042890030410400c51830060810880040001820401070400010c30012c31093030421010c00c91010c30400421821c108308104a3420c31000850831000c51041c00060c00c00050900430030001020021832001010452c30812840003051cc1031070050820840031050010050041481831051851821441494c00050d308000004408004700d1c00c00801010000012c81000001c01000400c70440411020010431890070094030c10830421020140000010c704008f0000460401020402460021000c20810850cb0110010021431824000d40460020022c010014020428a1030413401c80000020470060010410030850420050831430040850080c81020000810090c80800005c308204600204400000118028b0830040821491821c00840c00800020422850810014c40401410c70c00c710238b0021831810430c40000032010c00450930410800000010c00850440000c90c80800c30410400400840400812010000410c20403970811051411860430400000034400001481c10400410c00040427400c00010590460c42c00880011410043c128304004300300214608018104004408008414010000600100304634134500010100308300200104000004304c04008104b00508300018500414c08008410004b1ca0800000400810480022814410880840011051c13c21c20802812440410cd0c12861410821410c10104801830820801880851c10040c50c130000000008f0140020430800020410010411480810800460441c42020861400800030c10032010061072030c20440421030022402060c200d0010880800430860820001811030021032100ca00408208204000104304a1431c60040c108200400030010100300214204804608200504004b04100210120318104008a0811c20800021050020401c40401010030020050030101850810000810430441860001073041011010000c42020020c00c20c30801833460410c524400c0591010031020d118408120608208200018908504214c11414308410d1841433001812090820410811c70020021010800830001021421421010800021011030c40c30c90142020060c22001411020c03883430861c10821040c40026023402020000430841c01c21001800850430c30040420446820000460402880032800810400810420480400c22490c00010400810810000c110f1031850c31c10c508b0470080000400021051410461c10400c01410c304c1810800070410411141010812821430c03841050070490c80020430831000800000031040811862800c01c33050840c70411c70840061010030052020400040422c21030cc10e0470840450840031402400800812070800840831050830c20470430030c224010800028104004000004000210114104018408a0040420030c00491c104a0812821001030440020833021c30040810020430c00000810021840040010d400110214604208600320018700300700d0400810810c20000c40081411420c100908b1851090400430c40801021810830030011010840830451050c21080c414110400304201308b0410081001050400070001000000401830881010811060011031051000c00c40830010412000430000810c40010810431000402001800831010130850c00400040c200000d0083460800c01043c304a0172020050020842c10000c10061470440810062c70880420450830020450c30020440810800803030c80c00c70411c00822c20c500000308110a04b0010440010800c01c204a00418a1402800010031cf0010410801810091820820411040080051000c008000000218304a04300408018410108508804400018218308204008030234520300004b1ce2c100200400300d144141 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x14000201310514300011000414200304408020220104408f1050c20420422800800011032810030440010820453420020000021c20050c20430010840400050050870cb0c304b08508808a00218520500b0810820430851401c00850801050040000c120304000308004810a28e2821031040840020410030c40005050410012890411031020c50811851450400030c604408d08514f1400060c20030001020571000050050080421091020800000811400402c41030c40010800820c408b1480410832003830c308f10120430000400308008120304218700504304d1400020c000424504008d1c110118400400b0c304000e00200414a0003010800000010023c30420000010021c81032001140050c11d10031820830cd00c1c800314009a0000030910920411000cc00000800500000510110404318810308208a0411820460860c40000830070c200700d0831010050010810850031000453c00410820440c200024d24001a6030401820820000810830012c108204c2400020801000450401c30871010851000000c21030c610004504708300100400100304108318004504308300708d20710015020208004808200100408008011500310a1840872090040041410030c020408500004008318200b2c924410414204000008304800204e0c12190490082c21805420c00403000400401441810410833430010011022820400001000411000880000020c02411060453811c100624304100100a1830030020420460c100508d0400840800401c50001001680020410010430421820410012c20c01040000c10c608018200210e24100100208d1c00000c00450020813c00810854000830800830820450000830001042850821040000480402c10860030001910012040c10c21003811810842800430871400000840010800840823030400410020c008410604004010118125000000004e0490030c004334410a2030030040030800420805ca08104600000108300400204604400104300104504a3401000012c00450c010004000100004108104810d10204020214110304000004100200030000804a0470420400410411822570011840401531072c01c20000c10025ca00108008000a0421c20c11450c00830c70cc14800a00510d0000820ca14004700308008310a0870401410800040060440c30c20442c60820420c404c00100100100504004008308208c04b08b0440040040010460430400420863821810870061c81400c00410402810c40801401460c30cc0020421862421020450480471420040021021082c10881040000031000400010c12830c10c60cd00200120800100504c0c418c10204004400e1802471820420020c504a0050833441000041800070400412401000030801430400c21c104a08400300028210e0430000430440000092c11020410421011001080820c21000c000208204824014010110000200504300208404304b0000092001810420c204010410700200104600204000d1000830450820802021404080410810001450852400052401831811000802420c10c00000c10860440860460820400860840450420c41820820020410c10020420401c00851070020c60c000204d0010020000020430443431030c008024b04118010410e2c30841420440c60842413020c100108010a0840c60471431c200104100000010504900a0000010c21010010840000040850c400100100108404000220c1010811010400430020010890c108004404408e0400810880042000451820006020c310000a0810800012047000000041001820010c10480401401000820880800810800010c01c104214c20104a0802c10021452c11810010c30000430c60402020440000022000c60400821413001020430010c20401051041890801450421001441c21430430864840020410800420082000070031031010810810c11972c30000c110008204c0421811012470020010020800c21410040401421001c00460441421c004300120108100228304b0503810801022490441801840800c210100100b40008100500000010224640000a2000400401001c200b0c41cc08310600100420200a08204a0c40010c20820c000208710808300008e241200002182
      (Nat.shiftLeft 0x0020000041401020080171031430001810401812841400ce0020810010c80480810c80462800c10041821030c50011c00822050800000000510820000c93020060011491400c20810840c60001142c00c904314419004604008200400100038a0070400012001800080430041030c81c30c72400860061430c21c60080c20031810410871421010430090810001020d70000010000c104208600200008700b0830040022c10801440081050c61800420c114500010708211f08000d2c000f00100110308a1510860c30c10410400011081010000430c01872881011410800410481820400400c21c30930840860420480012470810040471480041432050412010421c11802001860030c01003430420020041061c70c20440400401002030000c100914514408300204104404004a1000050921010000010400010480801460450802800430040011c400104204400314008204114121310108604208600004100000500600210104200014410410005404400b1080c31870003c010004034a0020880140010050970800403800040031050481462430060000930c808204108404b04a0431000ca0c30c100108000710308110210308c3810411001432c71400400c308904738224400618210000f0442011cd11000308401200408000500100108710b2001c00411020c20011440c31820400011010020801061104801031040022001cb1480001850080c80402801020810010410820410c20800c20000c40c00000c004424800414104408a0c10011c50870402c20400c00400011c11000042c40470060421c100100000300508000010f0823800c40041440410c11800c20831c004a0850c33851831410000400030052413030c11c21061c404200524500200604508a10200504500004008300100830118004228000314204008110200110d0481420400002831040012822011420810811050011001010001400440820000492491970000c408314000104010404500108000000918318418318404600700904a2c60000820000061021040820051450c31000080020080030800030840450425c70040c22010400011001010830420452c100310d0c004100008b00b1021421022010000860401c308b1832c605304d00208500020304318d0410811c10cf0000820401801820011c408600614000b0440ca08030518710b08114010018104d0420810c40ca28010008008804100304101a0830071030880071070801001040020802c408000500400010008b0812850020410441c108b0000010040010051020c60451000000480800000c30800041401001000000c20400011c06860810010c00410040021020000810402821443460820062021820800c00832051c200004408010204808208100039d04200314330008000508220a1890810c228100100400124b0450010011030431000880020c50011430c300200104108010430300b48010308208008b1010051c00410020020400000c01841c04c00030040432470821c00010860010431011800891440450c20420020c208c0820012080411010040400c20080590001c00452c00850801000c10041c20010820420c00001800460830480061062c71441d06010401400477430401000440001960880400cc0410820010001041000480420850890430861870071c40440810c00031c210000600204118000100808004228000000104f0c00430830020c10001810440c700500700000000600514400500808808100010208800210610b0820470060450420401c10010481841840401030c41400030840c108024b1832860400c21c008300c0026c61030400021420401020820020c21800030400400811c10c30010430821421c10802410020cb0c010414210000008014201e0c51c30012011051cf04c0812ce0c21021440492000421c30450c108200208208008514a1861000821822c10411010810810050802c200804208044000114104500104800208010410218408210a18010018210104204e04210220004008b0010c01020800030081061020420421401510020c10010400020c10441013821840882040031c10851430041814020040840032c400600500000b040009083102187281088282081200 12288))
      (Nat.shiftLeft (Nat.add 0x00010b1800c50820c00440001030010010c10443020840c014208004310104018100000130004c10b08a00010510304c00f08218410004200804014304a0c20860c10832032031450800021420010441401c73430001c200004018308a04010510200c0c31d02044820420c01420421c63080422424400420822c51001861c10020031450c92c20010c30810020ca0c204008a08d0c10872401c708708100208118124114100200e24108008d00504b0430010812820040410002881050410403400c61c81823420410431410800041080c10801c200000004000a04008018118028220600100809c0c00811000000c01040c20020000042821420020811cb15018610404720400c0010011410010420020820471820c70061030020000010800850080432c20830c01c10451840010401c31030020471411c01810022c91000c11c51400052510c31830030870c70c30030830070400420400c71450400401c01020410c50c11461031171050400021030820420430451400050020432c208100100108400014000430a08604018b00030408004804b3030061060000831802cd20210118004200808b1420020811c600320104004400000240414200010b0c20410820010411461032031001050802410070400800440420440821831400880411800010c400308410015118704120008f0850821c11800d00c03c00071440c00440420c03800c500a1430cf1020470090c120414100308600004d1051c20c21001490000c01020450450530400471020810870000411831081833820880860831c200200218704710200b0c30810070440040400431402481041410811001081871001800840481020012400023830830020430c40410c008308008100200a0820030c000e08c0010833040020000000450401000802420c00410490032050440cc04500600b0080400003840051520420c31440810420031001481801000c80420040850ca0400830480012800831051880010441021030060820040440840800c000d20304504304134420e0451440090001000430010810422801c23c44421c50541020430140420c110108608028100210204200110624f1820430441050820040430020401831c80020051021c60cf1c00d000408108a1400030090810800c90001c310e1020010051400891002400041030030020c90810c010800d1800400800400990020420440830460012031810840c01810410420470040000440010040000410010c000f14204b0451050050451030060c41460010c40c008000300118510b04d0400820820040490072020020400c62430821c41052010010401051c20cd08110004214a1460c10811010c40040420030821070430c20080c10490401060000810931c20000470871420c20881c80870832c40c21013800451810411060c704b0000801cd0420c704010324400c0010020800400c10010041011011020010530170c404a0000c400b0520c20440060430880422840020c10820001450000830800080040000c10441480033810010021400c100204000010504e0000812c218504408618a1030440810810c100004220200424318300200a2c80c40800c01430440c21421410470060010410800c304204004308108608418a0002420c01420c01c000e1040c40031420410012c300a08200000310b0430800c30010420500800c11801400481400042020c154b04300200004504424400b1081830440060430020cd04138224610300808300304a04e0401840032c30020811420421830000023820421050400031800851000460820070400850020c00010871850c124218300534a0000c00051800852409430851081c40000480c100d0800020030c60431030062c20411010010850040810430010c11002c20400410010050870040860850000010820800800000831460461c104218000508e0ca1493850000014001020410911050460410410820000851440c30020061411c304904110210404008d0c00400401400430020c904d0080420400430c60c40840842c000004608510c00108100100024808b04314020220020210128604404408028400c1060420050032000c50820c400130500310124208100c040004003041100
      (Nat.shiftLeft 0x0c234a0401020c20860413011052871030cc0c00871430430800c110908318508414104010804408311701d0000010020810451c504d0000010820c03010020421cd0421810412000020841420840400d314608a0000050401062020411050840c32010800850022420c12020430420450c10c304c0011430c11430010c80800020050830880800820480870030420c92810000010003c70001c02010420091050430c01c40010420c200b1012c000a1861c000800008700804304c0050800810430cc0c24c40020440400c20850090000010c20410810010001c204208308400300310b0471832020c61490400402420423c10c41000400c108000410128704400000110e0080000141c40020010c000218404000404b00000500114204010400110100204500204a04004200234434204000300104110304174000500b00110010d0011011c10850832c20050802040430c00811c10020031821430810480821421010860c310204510200a0841040810410040410830011081060060c500100000c0402441c00040020400811c00021c118004304000e2010000830011000c00010060871000020c40830483820450c820e20d0040001040401010031c40800490871400420040400c21430401c00400001800851420481000050000010050810010011150120820040004010031400811810011050821450410410820800c10821060c40430070002810460001800000430430c208520104a0000c50850010031821ca2070c30822401830070061492110051c308a0014c40c608408708504508504914014004114004104100004508224110808200230200804404808104620830004908020410204400505200200404004108008100010208014518010010318014200718504410800e0050c62002060000000c61840472040400000821430071000c70480c05810816401040410c01810010810002c308230104014b1080440410830c20090020000c109500200200208100008b0400040c11851820000810000420420000420820031030c50c514104204104000b0c01c40891820c30851020840c300e1000400070c50c01000010040430030820c10c01820c000818018c18000e04104004200200504118110000408008300100000b2003400c10041c30410040810080820400021080020070003011060c204100714124d14000000915318228200a0010800030001ca0010c51020400c70400c100204504208a1800400021400020800c11020070890800420000442820010c010200118108e2c010214204004000a00300410b04020010208404100c0440c00000020400410040050000c004200508000308300200304800608218700504a0800421861830000451c80413430c10460810422840030032411050020810400c30cc0020c80400400841c21040000c500008200000000908020e0c634810b0852040c31410030010040012801400010880081853820420030440000410c10080c100400420208400e10010404d00018a0d00c40400821820050400c60871861030001050800011c30020040070020830c20870050c501000018430210100328404408204528110e1802420c12400811801830840490010460000810550430000401431820810080800450082010430062420800800810440410000831101010000080431c20440c20062401400040c10010810831830421002010440880421c10c00800802022850472802c30821571002010020800c30400030020821820040001c400104e1810431c200614b2c10820422c22414c14c11402041420030c10510450001801861030012cc1c00811c101400520008b0090040c200410314108c08005308208300204004908608020e0821c00871820800000810000450440d02440c30070440050c20430070830851021031020420c50400c10404430000821410020ce00410118208318608210c0820450000040450c200300a2011c00800851071400412cd1020010c10410050440080000851080000411c40040080420450421000001000810c00000001021000440001420040411521c01800421c50010810401801000853032810831000490040400450020000000401470001811020801c90800010820c2 12288)) 24576)) 49152))
      (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 0x0c200300010220204d0010451020042020440491c30c100000121305304004100004114400404434c0400050002010440c20c104208200004a6422810002871050410830010810000421801400c00c010404b10410104104004110008108a1430890000c12820011060460810430c40020090820c316024000500304d1442041040840410900c00850081020511001801040040820010802010480001c400015a04b0040040811021001830410c400110608004704b0420801410412c000208110004000d1820c31801480020010440c40400031930420110010411c00450031811810412410821071c104208300004010100210d0480403462000800001c608514a0020451810c02000400870010461854c50c52c30820c00860c200230930610008c0c100408108b0412430411910000430c00c20c41010c01410011083c41c70400490810810440420821410470041832400840401831022850441434c00c400004004138208400910114004c10100020c3430001013001d20020c50471000460431484c304008400004010115004034004100110408108300308108300004128b04e0001020c800404404604210a2020c20c20471890c61861001c10000800000820411831470c124408220b0400834c948404100c0070451c00000400090c21411430442000000c30413820c40900800c30040400411060060010420000001822c10020c688300e0d10868420051011040c404200908108108804d18038114b2010c40410430430012001000012c20451000800c11c30030001040410030c718284b10000304004018108410c04300b0000000c31052c30c018c1021c30460440020000032420000830010040010c508300d34704518b0c009100000620000020d04000104004104904610100034120a2000830800030000080800410470401101010050c00003871c31c60c004300204000200814c2810c20c14800000030471003060841010000861c50cc04000b0800410000820020040062822020011040421c00041051012c30130004840820070050082400800870430c600d1001080530832030a00020850411010ca0401c200c0d508338400304c0410852010890410490c50830831010c21c108d0823420040000820821450000430422420810820001041020cb18c0400010450820000000000441001d02041420070032020000800420060c52451c80400420012420411c304428600210410200b1c10021872802420810c11030091410030000c40450030011000c000c0000851c30130430030821002470c00050460c11154030410800c40081040c20430030030030011c31800811041401840811050850405800020040850003030860040826411c50460810830090800851101011041440011c008400128004114110204000b0411400420040020402010c004408104308a00d1021011044042800c10861421902421420030860410041c32440c508004104a1801460420020470001412440820c10030060810890020840c50440810020421410480400870010410800400010401400410400800411830044860041450040030820880061c608c14418124d0800011960840420041020061411421c410204218408b2c12cb14a1010000000c30cb1000010c614b1000450040410410090015020c104100200104100b0c12410010810850c32450ca0082400020430481460010400040001900840451021400010800c10820060c90931020800c00801800c00070000010c70020020080420410c00830820440020400400400481003040010000881081020800010031031480021490c004508018000218104c1062820010021850470030020820c300304504818524a18a0c500e1803030c00040c31c514010018200d0412020410c00400c50411040400840820430860080811500400100001430800c70821110461d20440031400890091470453020c41452494c000408008b1c10c808200508018248008a1010020410420080020420411090431c21010830020c00420022400c41051000011010800450c30400850011040021101811c104a0431800442812c70820022c61883c50881910c000408218100000008204b0830401451050c4347110082100082
      (Nat.shiftLeft 0x08010e0000021020c30c210008100b0c40810421801440440411021c00400c50440c72010080030411020421840c309d0012030421000c210124804108214800404004311a04d2812c444124004318204c0420011400050060440c04ca0841010841030811420411561080112030860411410483833041001011012000480020431c01c20010840420090431c30850441cd0020010c01c100800410a1442000882400020022000830c408400008504900204e0441c304d2430010040c51000432810440000c104204104434604d04314514004000000300204028514100310100208b0460820830400010c000504014204400214c0021410001040820c30841c00c02401431870c10c21080040000021010061460000490c01040c20410c60040400032041c430400218100120314104200c0420410041810011800cb2072090071010011000c524004b00004304400610024018810108228b0801460020401060010070420020441420030821040840800c314404200b0470040400420811060850830800420002c10000c204901014004108e1430c40c24441811460c20040c21072020820411030c00412060c301204604110008208a0024420024010050c104d0011820030c60061000440400000c12010c10070011001841c404008a04d00404404404004004118318100100008000210200400e0070cc0020821050440040410461003060481070130822c008400228200200000410d1400001d01af2400040810413801820800830812440031811092cc1810c208404b0810020400c100b2811401830040c22400401840813860831410820870881c20c40010820001020490830c20042410431c414c60308c0841441840842400050400020000840c80d90050420000010070032c10c41000c40021062022c91220c40c01850c12c32020020010450400030810c30412830c00010042051040402c00821c20c50831000810c20411830031000440400020890440c40001010c50020c00020440c20010840400013800850001881050020431890440421800410000002081030021451420001040820431470042840c010604400404008108024200200100300908000210108548200000108300200440208a5c008008a08a0410020c03012c00812c01c20c30c11070046010400110cb0402040411c21ca00208140004018e1412c20c10821020432030010001020101031c404004104360224b20c1050040050021c70060490800c01083800c60450020840c00061000000021050810000000c32061400800420810050060821801820c01011820ce04001e0410810060080020400c51052030c120d0030460060030420471ce04e1072911c31870050451061840010820000000030470810441c10c01830441820400c004300100200524410504118810810304404f0030c31c204104420a0010810801050020c01c51800820430810411430070010000040c004a1c008124b2810032030000800841420820010c00050c70070411840c21800040c30c01890080410400c00ca14204e1c508500118000110b0010800841c61041000030430401c308e0043870010810c01112820c20050032865410030012421810881870010801111001020430402c41c40011020050800071041043420820c21040c400330300120214a0800d10090880840810890842c10002c02080031071c70c008314130404000000e0000421401000c000204108708b0030c22070402820c53040021c50c20810081000010430411820441860820800090830c400e0410c000204010e14104014800000204228024c24004300e00304208b0000000c60500c40451000004820040410411c44021c208304c0021180c800018800c00400020008200204058000000b0110420014c50011c50810401c40000004c80000422411410d020014204404000520308000205000300304b0441871480000852c40020450050c40012830803870830021c40c50440c30020880000c10821c03820040040060c10810401401020020ca14b0c30410c00c228210704518418004b0052400010400040090050c100604a0050ca0070020cb1c61060c60010510450c01c1080044005143001001044082141041080044 12288))
      (Nat.shiftLeft (Nat.add 0x00b10408514904108804100218140320300008811210304814200808010008318708018124004100c48408a0410462831081402010c40800821c60c708008424208608108420000100200d0400c004b0411c20c43c50004450071031420430040420480010011030c60801840c40060040c30090400010400800850000450000c50021000470020030840880401460000092c100a0001011c241000110100100104400208a04324300310e08a0050821000801020820860c300500200e08418208704804214204210614100220000404110010108004608b1c010100d0000c22800012842c30c30010000460400440015c41901810000c000048a0490410800410032c400114208c04008210100414314608818624101304200a0c82041070800860000050460422c908000504800800100508000110400d0080c30430420020c320408b0820450410840020000010401001850060c80000060422031041050410810021801841020800020410c50c00400810002c10810811840c214024420200610004334200b04300208014210a0010840010823850011020040470cb0c014060808210130004201a1060822c00850810820440430c10cb0840040080020841891031420062010000c63ca0400050400410010c30001020c210d0843c118018200008808108120600400b00000918214100804100048708008900240000110a0401c30011c024514a0802c01811001044ca0410420050c02041001c011208d0400800042840c000400a0400c50810070080011851c10410401440840061061031040080c300114400508200400124008500100b0c104000b0003430000450400460870460c10430850810822850c118408804a10104404014114008410204308208104508000e04208300614310308c0c008000610014400304020500010000004200408500018018410400300408200300f0400481000412061010820002060910810040052820860440c00080801820000420010010031401080410c32ca1080410400c318004520104110008b0c32400401c00460c01852c204118008320100015818010c18100500a0440400010002031c30c20801800c804800208408d00600b0021040c904804238104114a1c004d0450410c118c0801050010840800020c000814104a1803800000050003010150800030011040030050012010020000403011040420870400060001800401c30030421c00072030090010c30c014608200c2811410060422011420420810140010450850400070000021041430030015451020810c00c40850001c00c01831030440001820800c30c62030800c41c20821031001430431420452811c00061031000011400430000410400c000214c00310020118004704004204308904224008608000000608b04500208108014f0c30c018100b1860000d21c10022800861411050010011460c804004724014d0010032420040000840451010c100300200004314304004804114504300015300400200e2c20840810021830400451460470820411060420400401810001840c31060020821010010030c40000401400040480c31000020063831831823020c10400010801420430406c30012000010c21012c400210310120a3800520810c20870461c22001060c308100a1c50050002400c72c100008210e1020050400c140104004508708218300700201034204008204300210208110000f0820402c20450870433811821c30c10420c20830050450410440840010011000400080470c90430422c248700300b0020822031400811c404b00018110510420209208b1801c10040c300204b0c21820c104008508a0400413032010c10410020051820010400d21840020021800040020040c70430440810472c60c608008818010200204000634004200d00304200504000a14210004008218204308b0850c12c028208000118a0c11400000023450010840820c31060880001420802021c10430420810030c30000491020820c22400402c43020800420c11830450c008e08300100d0cd1c20432402421080010c21811880023080c10800c40440872430420c22841831000871c00860420000440890800430c21830430c11840420850801c11c2084240
      (Nat.shiftLeft 0x0190002840040040030061030450422c21420c00010060420041001810021c40010c01170852070842881c00c10430010410c120000800518000804b08500311024100004300d0c51cf0482001830420c10c30000020000401400811810811c008910d08108500104400204404404504a1022011430021c600908d0c00800c10480090c11c20030080830010c20031410000410442000830c900308508000200204118008208408438204004618100104d08130a08900720108318200200004110018504400000008310d0871002c20020c30062401c30001072830051011020850041000020810430c00470c008210708004408500008100a0430c11890020860842000800800821800090830460401800420864031810c41001840010c21871c11043440451431d00000c10801c004224208e0422005810810400051000020050010001c21810010400000002450491002c704009014014724318010308b1480020001822c10400430010400001c404d0010402c91812c81001051090440000020410c011000000d0c31000820461810010c30041431c800014a04200000808004114d0c40c10051831040422410010c50850870440000880801051060021800cb0c10431c100200110604500b0474860011810010431c00040031820c000100f00b1860000850820430400420011423803010414840000c00c00081840401040010411881050050020c20441000c20432020d30430020c50000c00c608100a38300400004600308100508804d0800c31802803430810c10410113010020850460820401c200204500b00408410010000310400008d2c21430430c42c10c110c0c01400c91c11031431c008908504408004e1c00d30540470450030020401020800400c010504204204028511608308f00304a0420451101830022820c40d40010030800010420c30440090410010c21c00410020000020400490860c10c010800200b0c008600e0060010012c30001420840444c01410840c10420810441430040410810410411010160800000821020c00c80060821870810c00420870c30020400c00020050461c11020c00401c00400d20880830400440060841821010080c00840840100811040430080460c01001420410401821060800000800801071030420830421861410423401c011c0cd3400051010071820030400431010020400000821800020c60801873821001020461c40800041011010850420480420c30000002430830010421c00940020461822401030440c508004c04a0090000831010400850000020c40820040411070013c40410d90090c50400820440840490030411440800031821800800040400040c30010820000820c00830c404a24504500c0400020810830810410c21d330410a2401000880c32070831c51000010840c100218f08408308320000600308d0420831011080422001421021001410061c10040c60010850c41400800c304108200004320004118208300d14604218028c04210801800214100100b1400801442020160411091800831852001010050420041040840032410031000040000c014824200d1422400c90870021003840402021821481c10000010c11831c30020420400071861000410430020040402c50c108338c0c81c10c11021040830c10001011031000051c81430411011810041006051820040070120820070440440090031410c224118020114a1930091460050c01001821420801850030001881010401440001c114b0c30c60d12431030451830011420001810000020020411410010421c12082800430441800070c10420490820810c04800810c20000810060440040054440c30810010040c700114700204c00e2050050870030800400011441020011440c40410880800810410061862023031c40000411c00800050430441010440400921401001cb1400031440c10041031402420c01010831410010000030431440461070c01440c00030c41c00410050410c40c70c14001c20050c30c204d0c00070c01442440000c40860010840012c11810410010000041010010072c00010050c20800c010010004600908404560108118e0000c70000811401820820811c00410c508830100104100208b003 12288)) 24576))
      (Nat.shiftLeft (Nat.add (Nat.add 0x0c11004402c100200940508000004204014614104404004104d1830040450420010030c118211120100004304324204024400408f1c10023830020011c208014400b5412871040420010802860490c100408204110b0021021000010010001420472461000852c100208720510204004310704d0411810021002062040010430841c00c11080870c30c004004100118208318308408200014014a1001002001860c00871420430000002c00830811050832020820060051002461c004010b00308308200104420018210300204520008408d00004008a1861c50c21000000000011010440c20840820c30010000850c00c10040460422482800010411130c808624c0021cb14008504024500000a04e0c40c00800030cd0401811051c208008104110804504504420034404914224000414001108b0400400800c70c008118404400704004e0800c90020820400021402430420001001c30440030840050c31450c618014418400604308500000004d1810014450432161010c40003850000c810508024e00114100514110300008118008010114d18210d00404004c0010c100300110201d1490831810000480800801890480c20420011c420414000600518608500608510210114100200108111c0080000422c10c00841c30410011032450050000030821410c80070010001400c30040800430011c20010802c130200008008604400204c08018408404704110000214014100200300404e2823021830ca0c004004200400800404424208204100200024110a0400411c01c10c20430432000c31090001000420401882c20400410030000830810010081082061870c02c00050810050050001830800c604c0c80814450061c300e1050800401021c424018224300008a04400918b00018208b0431c31440430400840060821c20810420040820420c50050802430020430c00431820872010800c11441060800800410070060411400070c40410490c10810c110220104220004308300110f00104100b0810800c00060440041851850c80890020000410421021441c00000000030ca08024b0c70430c60020820412c104014234004018508118400b01100000800908605e1052801820020471c10023020090c40811480020010020011450400420840051d01822190c020410100314210f1811000c50ca0020451c40430880030400810c008518210000008111004004504a0410830821050020c60412831c32801000572800c020210100404d2021440001010812810010000413000050810824030020811810470840c20082c308100004c2470040400010070c004028204a0c10800410430810402980000c008008010600104118600518204108004008410838418228d2400861c708014110260400300100010104008118021008124410708120004924900300000404604b0403420050000411c40440801400410c00470c804010200b04000304c1000872423c30800c00421840830800480850031c00080860840411400030800880c00400410001c40c000304b0451020410804c21081420800000000811cb0400cb1441c000310a14010a1c50002450000830430400431041140860000400c00430d100800008a1040070842412040080412c10c40cb1c51c138908110400214004104304100200304410004304708508010918d04514b04500005308300208200d2c30840c31840890033050410800c20080400410c00000800811811410840400830440844c21000821011032c20003000420010090811020060411051400820000830805c00010022010c200100000004110c0440021440890001001010c30001410422031000061020410032c014400300e0843c44002830810020001990c100105d00100b2032001020440470800000002c30822c404915120a2c218104008a0820011840460030000c318210b0000430c11800c101200a0000821c41012481530c000908e28204008104522c0030410c20421040040000411840842841810003810010401c004000414924100104004118508000000008604018c1c40011c01431820010c10090030810c308018110100210004200210300308808008008100500404104304200e04208a0400840010ca102040
      (Nat.shiftLeft 0x2c008e00100314c0431460810041c10c40020410450c50020800081400000c704c08000408205f08a0840801850800c408108504508e0520840c91800071061840820420860800422c20c009a0403420930400410000400400820040000850021810c108400b0800050400400820431821400820421431010030000060800c118300100110c1012400c008700000f08b2cc0020070c00430820452001010c10000010000c21c004b0400431860421820400441800040030c11c21011010430011ce1011c21c10030030030400830c208100b0052c00872c30420000800c10030430861c10000420431000001040050c110a0000400030430c33020c100014108400000708c1c00413c01001400410401010801130840801000451c400008014014308818d0c41842821410820831830440c60820400400450400030050c00010820c60820802030040850013420c40430c00012841c208304410910008918000a0011911000c00421030011000881040c21040010001430080430c90c00c50001c10c21020d424400310104108110010100220410200408000d0000420c438130a1001453050481450010c70400410410030c06060441421031020c22840002c41040c60821413020060100004c208008300704200400504708100c0c67410801c50c300008200000b0010412011051020001000020400c01000810910020c10c11020010c014004049d0400400000c07c61051411d104604128200410208d0c70430020450811080c20410400000811cb1830040830082c804144b0c90000081c60400461040010021c00020810c40400490820180030030440000001030450050010c51c21010c51c41800471000020440011043c40850860800051c21801001490440430840410000442c404118b08608204910004100100410014e0c814008200b10010818208200710008008100208104008454108204c0011440800831460080420800020810460c010208110400104009208114600b0032810c30442400040411460c40020c338200008b18c1800040812c20810810000800010400c00c00430010080c01000400811c10000010000400810000800040820820030013cd0010021002000cc0c01410c81c00451c00410400800020c01000c41420020811013021c50890040401070821060c504d0860402020430cb0000c70002060021000460040c104904104100a08308f0030811811062880420c11001820001072080030010410040480430020460801420ca0460c10c20800850810840010130400880ce0830450050400411000460041c01013400800400400000032421930801c40c004104304200604009008c1411030c004118300108010300014428214408211a0401490c41012032000c101100a34b00330214a0030c00420050440c20400030030421530430411c42800400800020000861051010c51030450461034001080400cd0040000c40020820012c30c00420011411070850431070440801400820c204500804408600100214604a0000000480034c504100100104210108204318200000304008c0c50422410c600d1430496017030021c008908000314008d0020820850910c00020410010811c14010040820400420800411411820411d100020c0400000401830020810c91020031402011433c70c20000830c10831420000c80810841860000c60000021400821c20061460800070000440400050010401810821000d20081000010010c110108414100b0090c01451400c40c11010843040850840c208010100004018c1030830830020830030000022c43420430c30001401c72010480420020450421020420c00021800411c20400c00040060001c01c30000430820011820010c02c30c01800d00000c32020020c31000841800c114018808211a4820080040100010410004c30420801041001c31820420cb08514900704000004408514e00800202320100208548024b08508100c04a0c110118400b10b10200c00508a0002001832820100c11400810c00c11051df00100e0520c10c80401820850070060c100108064b0800001422c40801012490012000060c50020020ca14b0470000c300100500104500000000418504118004114104208a 12288))
      (Nat.shiftLeft (Nat.add 0x1440c02000840000800010070c504008004b0830020040450c00840431800802c21830800451026850031400c20810001870c800204a01104818510b0c00c01821800000c60044840c30021440c10c00000410c12810c10081000010c108508d0440400c00840431050850c32020060010860011010c000b0c008e1470510001070851080010420400413ca18c00108000008030c0460850831c32c11413401410420810011411c000100400110704404e1020821031800480980401c00c20440450080460e90481430c20400861000420092400c700404204f18204704500304800000208c0000470c40c200008000508404100718300518018a11404814238404401400004c4010420020450000080c30440c22c20070420010460051c40420424c104c00000200404410414010518d18520500004300e38c0040400060c100208508400808000310430120604808010104d0820cf0070001410431c30033010470410840400470000001c10860040cc1080800011080c300804808211320104304b00408524114000904308308604000008800115214200204b00104104014320024828d10814200208d20201000408c04104608200308414e0413010810830c40840410c90800c61001842881000020061840c41810011012c500314514104800204018120e28418301104600104500304f0ce3812c20001ce0830431462000420801440410451110c81031420c01832890c508004100810018700614530100008a0c110200a1801801070041030020010050431410480050030411000c20c81c008041104000200100024b00104a1810940400410030850030040050000002c00860001440070020020021002010470020800051c20c01830020010000480420852840800000412430010850000030c21430021c108024514118500800414110010010004300400d0cb0d114404004a1c12410011010810401cb18208a0c01440431040471050020c30000861430800412030820801840410400030031810040000050831010000410840800420403040401c20491410c51830010430040820000821410400011820470c30411450800002001c11420c40811800420810010031851441c300d2020020410400422c020204108c0400410401830020840410400470000c918510004000a0c40c40802010001860000020c20c10410c008408e14004e4400000140800001012410801000c800004004300400104c04208010110a0050400820401020050831000040d00c20420460c42442801051813071823420484c50c00001c51012061480400571411034450061030460000430410080800010420032821030411020010032060010871c70010810800010470050011861510822c00431840c82400c20020000410400000400420011421830041411411c50010470030450c110108a0831c310308108500d0081880040051030c200100134104a10100504620108b0001850892040050411850c20040800430830020050480c400e0010030830c518720410018100418100b0c01010400080010000460c02420800c41c02440410001410400080020411420420451421430410012810840052460400490460050023000082c100108100110210120a2840011450811450ca0081041050420412c00000052006010c000218308104608e0ca2c104100100004045325320a1800c234010124a0040c10430c708400324204004108314c0021071c20010821c20c20030490010870800050010ac0810042020c004a2800080811451400801820430840c71021422420440410c000d0400491410051840432001030060021440030430020c000904204510814520004018000300104b1820430000020400412000890c204100108200308c0440800840050052810470480820801040821c41001050400832010440840801450811871800420c700200104618420508000d04610108008114014528304504304d0c10080410070051030442020810410401800070801030000040c40c00450c12041460c71c81062440851801051001054010800000c504008008200b0041000040091cf0400060050440020091470400c00033400041c604b1c31050050880c31111020020c10c8044081
      (Nat.shiftLeft 0x3ca0410052430830010410c21816c308404400000008114504200004204000b0421800400831881010001cb10134c0800020430410400401022c104004008200214b10204004418004300300d1040000810842451c400020108c08408404000900434224418008438a0c10840811820440c101218804208200110308018e0491810400c60cb0850031800830800821434ca0430060010c30c200400010014404504008020508000110000410608000200720004004010110108508100300009d0010c204400404004008a14900200108108320000101504004004018804400a0c20830820c00430001450040063000081ce0820911020031830090c608000010000224a2041020411020c30410400030020c138114f10314210308300700114200a20b0821010471c840610400300020204100114004c0000430c600300200208408008208310b2810422800c21c00042c92c210610314510000604800114304428124300a18a24004008408404104004914030004a0401c40000910841030ca0020031000c00c00020d11001c11c110b14428000008300400010510204e2020400410430c50030821481030840c000114328200104208204510114008018110824114100e1000c10851403010840800813010001c018210d0041c408100200310004304608504018d08108300304834000e2111411c500508300f0090530481022001c34070c10440c40410401041c50410c41471473801010010401000000471890420413811020030421800810440000062010cc1820001c20c01c914100010404b04310024008604a1831010010880c600104000304418304808c0410810050420411c10040c71000020c000b2000011811030010c03111401040c01855c30c10010c10400c36060000031010070032840020880450464000030450850c500208214305d0030020800000000420832840c10c00c11021450460c80420820c10c00840472401400851000000000c40c100000328409500304004720004a1c60061c01420c10481012011d91800060030c60400830880000c10c50c10c61050461c600300800208208414010d1430c00400040c30830070c10030400860800411cb0001430810020810c00470c00431400810c51000c10c204b1821130010060c40931012860871810031001410000421001460450481016031c80800411c20c40002c510400d2410420421000431c02420c60041416841900842020c30881c00001050400cd0430860001423030c20800841450870003011441850452460031050c200208508c1800410030c01801c41400000820423801c114024108304a2041000000050431030032831440040441110011410010000010c21000810040410400030812851080050000c204d0031021002410010c40021010c20000890821c40420040020c20020c30880850861810062821420820410401040031044cc0410421830030410c410300118100404104120608408b04008800000010000114114004310034104804108e08110108b02008008120b0c01020c00891090860430c21c40441c35460c30851482010000041421010000410400021001002400c40840c314000218020008200000328c0010810050840c420d0421090840050011001c20003c00420020042562000040032c20401441440440c50420040480830411440060022430800890421040001400c20c300b4400070400011010030810020040c004904114008d04d0432410822020800070860060010410013400421800020401410800c41860450432460c124024c0c210018c1401821c118084a08200c1400041080830411400472400c51021830430830410050840880000011420821010010c51c30440824020811c504d1831820424000030420402c40c000314508304210024404408004b1460411431441000401040c704500004228104404e0000050010420010050800c52020810861c200300308400000300e2c21c20040060040010c61031000431421020801c204000418c04000620f1470000030400011011410000c81000070882000cb1800830050840020800061860800022c30081040080031001400410801030020021010c00430833430411440430030013c2303 12288)) 24576)) 49152)) 98304)) 196608)) 393216)) 786432))
  have sm : ∀ i : Fin 257, Nat.mod (Nat.shiftRight mask i.val) 2=1 → i.val.Prime := by
    unfold mask
    simp_rw [Nat.prime_def_minFac]
    decide +kernel
  have hc := leaf_sound P (fun _ => rfl) (fun _ _ => rfl) mask sm leaf (fun _ => rfl)
  have read := tree_step R (fun _ _ _ => rfl)
  have ok : Nat.gcd (R 18 (pack 512) code) (P 15 0) = 1 := by
    unfold R leaf P mask pack col Q code
    decide +kernel
  exact packed_cert 512 18 (by decide) (by decide) (by decide) Q (bit_power 23)
    col (fun _ => rfl) pack rfl (fun _ => rfl) P leaf hc R
    (fun _ _ => rfl) read code ok n lo top

end Progressions

namespace Progressions
open Finset Nat
open scoped Classical

lemma split_two (x : ℕ) (gt : 1<x) (two : x.primeFactorsList.length ≤ 2) (np : ¬x.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a≤b ∧ x=a*b := by
  have eq := Nat.prod_primeFactorsList (n:=x) (by omega)
  cases E : x.primeFactorsList with
  | nil => simp [E] at eq;omega
  | cons a t =>
    have pa := Nat.prime_of_mem_primeFactorsList (n:=x) (p:=a) (by rw [E];simp)
    cases t with
    | nil =>
      simp [E] at eq
      exact False.elim (np (eq ▸ pa))
    | cons b tail =>
      have pb := Nat.prime_of_mem_primeFactorsList (n:=x) (p:=b) (by rw [E];simp)
      simp only [E,List.length_cons] at two
      have empty : tail=[] := List.length_eq_zero_iff.mp (by omega)
      subst tail
      simp [E] at eq
      rcases le_total a b with h|h
      · exact ⟨a,b,pa,pb,h,eq.symm⟩
      · exact ⟨b,a,pb,pa,h,eq.symm.trans (mul_comm a b)⟩

lemma layer (n W : ℕ) (pw : 0<W)
    (I : Finset ℕ) (spec : I=(Ioc 0 n).filter (fun k => k^100 ≤ n^99))
    (P : Finset (ℕ × ℕ))
    (pairs : P = ((Icc 2 (n*W+1)) ×ˢ (Icc 2 (n*W+1))).filter
      (fun z => z.1.Prime ∧ z.2.Prime ∧ z.1≤z.2 ∧ W∣z.1*z.2-1 ∧
        (z.1*z.2-1)/W ∈ I))
    (L : ℕ)
    (supply : (I.filter (fun k => (k*W+1).primeFactorsList.length ≤ 4)).card+1 ≤
      L^2*(I.filter (fun k => (k*W+1).primeFactorsList.length ≤ 2)).card)
    (bias : let r := (I.filter (fun k => (k*W+1).primeFactorsList.length ≤ 2)).card
            2*L*P.card + r ≤ 2*L*r) :
    (I.filter (fun k => (k*W+1).primeFactorsList.length ≤ 4)).card+1 ≤
      2*L^3*(I.filter (fun k => (k*W+1).Prime)).card := by
  let R := I.filter (fun k => (k*W+1).primeFactorsList.length ≤ 2)
  let A := I.filter (fun k => (k*W+1).Prime)
  let f := fun z : ℕ × ℕ => (z.1*z.2-1)/W
  have sub : R ⊆ A ∪ P.image f := by
    intro k hk
    obtain ⟨m,l⟩ := mem_filter.mp hk
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp (spec ▸ m :
      k ∈ (Ioc 0 n).filter (fun j => j^100 ≤ n^99))).1
    by_cases q : (k*W+1).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨m,q⟩)
    have gt : 1<k*W+1 := by have := Nat.mul_pos lo pw;omega
    obtain ⟨a,b,pa,pb,le,e⟩ := split_two _ gt l q
    have d : f (a,b) = k := by
      change (a*b-1)/W=k
      rw [← e,Nat.add_sub_cancel,Nat.mul_div_cancel _ pw]
    refine mem_union_right _ (mem_image.mpr ⟨(a,b),?_,d⟩)
    rw [pairs]
    have bcap : b≤n*W+1 := (Nat.le_mul_of_pos_left b pa.pos).trans
      (e.ge.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) 1))
    have mod : W ∣ a*b-1 := by rw [← e,Nat.add_sub_cancel];exact dvd_mul_left _ _
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨pa.two_le,le.trans bcap⟩,
      mem_Icc.mpr ⟨pb.two_le,bcap⟩⟩,pa,pb,le,mod,show f (a,b) ∈ I from d.symm ▸ m⟩
  have le : R.card ≤ A.card+P.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl Finset.card_image_le))
  change 2*L*P.card+R.card ≤ 2*L*R.card at bias
  have low : R.card ≤ 2*L*A.card := by
    have w := Nat.mul_le_mul_left (2*L) le
    rw [mul_add] at w
    omega
  apply supply.trans
  apply (Nat.mul_le_mul_left _ low).trans
  exact le_of_eq (by unfold A;ring)

end Progressions

open Nat Finset
open scoped Classical

/-- Compare the two almost-prime counts in a power-saving range.
The additive one requires nonemptiness at finite scales as well. -/
def H1 : Prop :=
  ∀ n : ℕ, 262144<n →
    let W := ∑ d ∈ n.divisors,d
    let L := 1+Nat.log 2 (1+Nat.log 2 n)
    let I := (Ioc 0 n).filter (fun k => k^100 ≤ n^99)
    (I.filter (fun k => (k*W+1).primeFactorsList.length ≤ 4)).card+1 ≤
      L^2*(I.filter (fun k => (k*W+1).primeFactorsList.length ≤ 2)).card

/-- Bound the incidence of inverse prime pairs in the same range.
This permits the two-almost-prime set to be empty. -/
def H2 : Prop :=
  ∀ n : ℕ, 262144<n →
    let W := ∑ d ∈ n.divisors,d
    let L := 1+Nat.log 2 (1+Nat.log 2 n)
    let I := (Ioc 0 n).filter (fun k => k^100 ≤ n^99)
    let R := (I.filter (fun k => (k*W+1).primeFactorsList.length ≤ 2)).card
    let P := ((Icc 2 (n*W+1)) ×ˢ (Icc 2 (n*W+1))).filter
      (fun z => z.1.Prime ∧ z.2.Prime ∧ z.1≤z.2 ∧ W∣z.1*z.2-1 ∧
        (z.1*z.2-1)/W ∈ I)
    2*L*P.card + R ≤ 2*L*R

lemma consequence (h1 : H1) (h2 : H2) (n : ℕ) (large : 262144<n) :
    let W := ∑ d ∈ n.divisors,d
    let L := 1+Nat.log 2 (1+Nat.log 2 n)
    let I := (Ioc 0 n).filter (fun k => k^100 ≤ n^99)
    (I.filter (fun k => (k*W+1).primeFactorsList.length ≤ 4)).card+1 ≤
      2*L^3*(I.filter (fun k => (k*W+1).Prime)).card := by
  intro W L I
  have p : 0<n := by omega
  have pw : 0<W := p.trans_le (Progressions.sigma_estimate n p).1
  exact Progressions.layer n W pw I rfl _ rfl L (h1 n large) (h2 n large)

theorem conditional_count (h1 : H1) (h2 : H2) :
    ∃ C N₀ : ℕ, 0<C ∧ ∀ n ≥ N₀,
      let W := ∑ d ∈ n.divisors,d
      let L := 1+Nat.log 2 (1+Nat.log 2 n)
      let I := (Ioc 0 n).filter (fun k => k^100 ≤ n^99)
      W^100*n^99 ≤ (C*Nat.log 2 n*W.totient*L^3*
        (I.filter (fun k => (k*W+1).Prime)).card)^100 := by
  obtain ⟨C,M,pc,h⟩ := Progressions.sigma_many
  refine ⟨2*C,max M 262145,by positivity,?_⟩
  intro n hn W L I
  have result := (h n (by omega)).2
  have a := consequence h1 h2 n (by omega)
  let A := (I.filter (fun k => (k*W+1).primeFactorsList.length ≤ 4)).card
  have eq : ((Ioc 0 n).filter (fun k => k^100 ≤ n^99 ∧ (k*W+1).primeFactorsList.length ≤ 4)).card = A := by
    unfold A I
    rw [filter_filter]
  change W^100*n^99 ≤ (C*Nat.log 2 n*W.totient*
    ((Ioc 0 n).filter (fun k => k^100 ≤ n^99 ∧ (k*W+1).primeFactorsList.length ≤ 4)).card)^100 at result
  rw [eq] at result
  apply result.trans
  apply Nat.pow_le_pow_left
  apply (Nat.mul_le_mul_left _ ((Nat.le_succ A).trans a)).trans
  exact le_of_eq (by ring)

theorem main : H1 → H2 → OMA.R_oeis_a072341_R1.H2 := by
  intro h1 h2 n lo _
  by_cases small : n≤262144
  · by_cases s : n=61
    · subst n
      exact ⟨5,by decide,by decide +kernel⟩
    obtain ⟨k,_,cap,pr⟩ := Progressions.finite n (by omega) small
    exact ⟨k,by omega,pr⟩
  have h := consequence h1 h2 n (by omega)
  have size := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.succ_pos _) h)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp size
  obtain ⟨m,pr⟩ := mem_filter.mp hk
  exact ⟨k,(mem_Ioc.mp (mem_filter.mp m).1).2,pr⟩

end OMA.R_oeis_a072341_R1_H2_R3
