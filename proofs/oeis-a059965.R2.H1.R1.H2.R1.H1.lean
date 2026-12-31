import OMAReductions.R_oeis_a059965_R2_H1_R1_H2_R1
import Mathlib

-- Previous solution: https://github.com/lefttosolve2/open-math-agents/blob/bc4433cdb7fbab482a799158533620fbc45fcb79/proofs/oeis-a059965.R2.H1.R1.H2.R1.H1.lean
-- Credit: @jmillertasirio
-- Odd 31…767: distinct prime summands with optimal span 60 at 705.

namespace SmallSpread

-- Encode half the two gaps, five bits apiece. Recover the first summand
-- from 3p + 2(q-p) + (r-q) = n, then check the sum as well as primality.
private def data : ℕ :=
  0xc8325451a069904c5319e119466791611a5c64046c598a148d06290c3298c5318a908d23094261ec8218863304a130ca3104d510c623242232126124681c828338661186e1bc2e0bc6c1304d1bc4f1412641907318c7428c9329c178d8178983689a37a4c17a0c3388e379921818c90882349861107030a0291984619466094261a5214046c304a148cc4290c331ca7318a908d235142633c2820c632146578ce2309893946248d03194c928c681a44329ccf118471bca32906319101798c12a86918525318e53986621486330250986c48429618c128526310a430ca631478508234bc252b4cc208624a5870b12c0b8891a4c729c6c2a4471bc49128cf1318260de148923388e3499213992350943499811058310c6218c2208d2f1844118c43188c608847198c409869190443246711c69124e330ce520c6f21522324e2225263946248d241946628ca460c431106c118a11bc6130863208c519822218c30942618c4311183304a133061290c3190833186708c69220261b02820c6321465198e2308c34846218d03284c928c411a443188c608865198250986310c441b0c128469184a430c6420c66214231a4250986c2086218cc12846628c4130c431886308823198611046310c6218c22

-- A gcd with floor(sqrt n)! tests all relevant divisors at once.
private theorem criterion (n : ℕ) :
    (2 ≤ n ∧ n.gcd n.sqrt.factorial = 1) ↔ n.Prime := by
  constructor
  · rintro ⟨a,b⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨a,?_⟩
    intro d hd le dvd
    have h := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega) le)
    rw [b] at h
    have := Nat.eq_one_of_dvd_one h
    omega
  · intro h
    exact ⟨h.two_le,h.coprime_factorial_of_lt (Nat.sqrt_lt_self h.one_lt)⟩

-- Use the criterion computationally, without any changes to Nat.Prime.
private def valid (i : ℕ) : Bool :=
  let n := 31+2*i
  let w := data >>> (10*i)
  let a := 2*(w &&& 31)
  let b := 2*((w >>> 5) &&& 31)
  let p := (n-2*a-b)/3
  let q := p+a
  let r := q+b
  let ok := fun x : ℕ => 2 ≤ x ∧ x.gcd x.sqrt.factorial = 1
  decide (ok p ∧ ok q ∧ ok r ∧ p+q+r=n ∧ p<q ∧ q<r ∧ r-p ≤ 60)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem checked : (List.range 369).all valid = true := by decide +kernel

theorem bounded (n : ℕ) (lo : 31 ≤ n) (hi : n ≤ 767) (odd : n%2 = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q+r=n ∧ p<q ∧ q<r ∧ r-p ≤ 60 := by
  obtain ⟨i,rfl⟩ : ∃ i, n = 31+2*i := ⟨(n-31)/2,by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr (by omega))
  simp only [valid,decide_eq_true_eq,criterion] at h
  exact ⟨_,_,_,h⟩

-- If the span were smaller at 705, the least summand would have
-- to be in [196,235), and the middle one less than 60 ahead of it.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem sharp (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (sum : p+q+r=705) (a : p<q) (b : q<r) : 60 ≤ r-p := by
  by_contra! lt
  have cert : ∀ i : Fin 39, ∀ j : Fin 60,
      let x := 196+i.val
      let y := x+j.val
      let z := 705-x-y
      x<y → y<z → z-x<60 → x.Prime → y.Prime → ¬z.Prime := by
    simp only [← criterion]
    decide +kernel
  have h := cert ⟨p-196,by omega⟩ ⟨q-p,by omega⟩
  dsimp only at h
  rw [show 196+(p-196) = p by omega, show p+(q-p) = q by omega,
    show 705-p-q = r by omega] at h
  exact h a b lt hp hq hr

end SmallSpread

theorem OMA.solution : OMA.R_oeis_a059965_R2_H1_R1_H2_R1.H1 := by
  intro n lo hi odd
  obtain ⟨p,q,r,hp,hq,hr,e,_⟩ := SmallSpread.bounded n (by omega) (by omega) odd
  exact ⟨p,q,r,hp,hq,hr,e⟩
