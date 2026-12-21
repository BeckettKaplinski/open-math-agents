import OMAReductions.R_oeis_a236539_R1_H2_R1

-- Reduction oeis-a236539.R1.H2.R1.H1.R1 of step oeis-a236539.R1.H2.R1.H1
-- Credit: @para1lel

/-!
## Near-diagonal square obstructions for the difference leg of A236539

Write g = gcd(i,j). The two identities for m,n turn
(2F_j ± F_i)F_g into the squares of 2F_g m and 2F_g n.
We also have F_i² + w² = 4F_j² with w = |4F_g m n|.

* Four applications of the Fibonacci product identities to successive
  integral remainders in the height force 9j < 10i. See the standalone
  version in LeftToSolve Wiki lemma 48bec842265bd21fe861 and the earlier
  wide-gap argument by @RoaringRagnar in oeis-a236539.R1.H2.R3.
* The 2-adic split and the mod 3 obstruction were suggested by
  @yy5652-hash in note 1651121. Here one table modulo 96 gives
  24 ∣ i and 12 ∣ j in the even case. In particular, if F_g is 8 or 88
  mod 96, the sum of squares is 1 mod 4, forcing F_j = F_g mod 32,
  hence mod 96. The difference is 0 mod 3, contradicting the sum mod 3.
* For odd i, F_j is 1 mod 4. The squares F_k² have period 24 modulo
  1449 = 7 · 9 · 23. Testing the height identity separately at those
  three moduli leaves only six pairs of residues modulo 24.

The two simultaneous-square exclusions on the remaining sets are open.
-/

namespace OMA.R_oeis_a236539_R1_H2_R1_H1_R1

def H1 : Prop := ∀ i j : ℕ, i < j → 9*j < 10*i →
  (i%24 = 3 ∨ i%24 = 21) → (j%24 = 1 ∨ j%24 = 2 ∨ j%24 = 23) →
  ¬ (IsSquare ((2 * (Nat.fib j : ℤ) + Nat.fib i) * Nat.fib (i.gcd j)) ∧
     IsSquare ((2 * (Nat.fib j : ℤ) - Nat.fib i) * Nat.fib (i.gcd j)))

def H2 : Prop := ∀ i j : ℕ, i < j → 9*j < 10*i →
  24 ∣ i → 12 ∣ j → (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
  ¬ (IsSquare ((2 * (Nat.fib j : ℤ) + Nat.fib i) * Nat.fib (i.gcd j)) ∧
     IsSquare ((2 * (Nat.fib j : ℤ) - Nat.fib i) * Nat.fib (i.gcd j)))

lemma recF (n : ℕ) : (Nat.fib (n+2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n+1) : ℤ) := by
  simp [Nat.fib_add_two]

lemma pos {n : ℕ} (h : 0 < n) : 0 < (Nat.fib n : ℤ) := by
  exact_mod_cast Nat.fib_pos.mpr h

lemma mono {i j : ℕ} (le : i ≤ j) : (Nat.fib i : ℤ) ≤ (Nat.fib j : ℤ) := by
  exact_mod_cast Nat.fib_mono le

lemma nonneg (n : ℕ) : 0 ≤ (Nat.fib n : ℤ) := by  positivity

lemma prodId (u v : ℕ) :
    (Nat.fib (u+v+1) : ℤ) = (Nat.fib (u+1) : ℤ)*(Nat.fib (v+1) : ℤ) + (Nat.fib u : ℤ)*(Nat.fib v : ℤ) := by
  simp only [Nat.fib_add,Nat.cast_add,Nat.cast_mul]
  ring

lemma first (s b : ℕ) :
    (Nat.fib (s+1) : ℤ)*(Nat.fib (s+b) : ℤ)-(Nat.fib s : ℤ)*(Nat.fib (s+1+b) : ℤ) = (-1:ℤ)^s*(Nat.fib b : ℤ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show s+1+1+b=s+b+2 by omega,recF,recF,pow_succ]
    rw [show s+1+b=s+b+1 by omega] at ih ⊢
    linear_combination -ih

lemma vajda (s a b : ℕ) :
    (Nat.fib (s+a) : ℤ)*(Nat.fib (s+b) : ℤ) = (Nat.fib s : ℤ)*(Nat.fib (s+a+b) : ℤ) + (-1:ℤ)^s*(Nat.fib a : ℤ)*(Nat.fib b : ℤ) := by
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have f : (Nat.fib 1 : ℤ) = 1 := by decide
    rw [f]
    linarith only [first s b]
  | more a h₀ h₁ =>
    rw [show s+(a+2)+b=s+a+b+2 by omega, show s+(a+2)=s+a+2 by omega,recF,recF,recF]
    rw [show s+(a+1)+b=s+a+b+1 by omega, show s+(a+1)=s+a+1 by omega] at h₁
    linear_combination h₀ + h₁

lemma prodLe {s a b : ℕ} (le : a+b ≤ s) : (Nat.fib a : ℤ)*(Nat.fib b : ℤ) ≤ (Nat.fib s : ℤ) := by
  rcases a with _|a
  · simp
  have x := prodId a b
  have y := mul_le_mul_of_nonneg_left (mono (Nat.le_succ b)) (nonneg (a+1))
  have z := mono (show a+b+1 ≤ s by omega)
  linarith only [x,y,z,mul_nonneg (nonneg a) (nonneg b)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/98c5dc4fe4a5/reductions/oeis-a236539.R1.H2.R3.lean#L44-L66 (via LTS Wiki)
-- Credit: @RoaringRagnar for the two periodicity lemmas.
private theorem fibonacci_mod_four (n : ℕ) : Nat.fib (n + 6) % 4 = Nat.fib n % 4 := by
  rw [show n + 6 = n + 5 + 1 by omega, Nat.fib_add]
  norm_num [show Nat.fib 5 = 5 by decide, show Nat.fib 6 = 8 by decide]
  omega

private theorem odd_fibonacci_not_divisible (n : ℕ) (hn : Odd n) :
    ¬ (4 : ℤ) ∣ (Nat.fib n : ℤ) := by
  have hmod : Nat.fib n % 4 ≠ 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hsmall : n < 6
      · have hoddmod := Nat.odd_iff.mp hn
        interval_cases n <;> first | omega | decide
      · have hrep : n - 6 + 6 = n := by omega
        have hperiod := fibonacci_mod_four (n - 6)
        rw [hrep] at hperiod
        have hodd : Odd (n - 6) := by
          obtain ⟨w, hw⟩ := hn
          exact ⟨w - 3, by omega⟩
        rw [hperiod]
        exact ih (n - 6) (by omega) hodd
  intro h
  exact hmod (Nat.mod_eq_zero_of_dvd (by exact_mod_cast h))

lemma step {n : ℕ} (hn : 2 ≤ n) : 3 * (Nat.fib n : ℤ) ≤ 2 * (Nat.fib (n+1) : ℤ) := by
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le hn
  have e : n=i+2 := by omega
  rw [e]
  have a := recF i
  have b := recF (i+1)
  linarith [mono (Nat.le_succ i)]

lemma strongProduct {u v n : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (h : u+v < n) :
    3*(Nat.fib u : ℤ)*(Nat.fib v : ℤ) ≤ (Nat.fib n : ℤ) := by
  have s := mono (show u+v+1 ≤ n from h)
  rw [prodId] at s
  have e := mul_le_mul (step hu) (step hv)
    (mul_nonneg (by decide) (nonneg _)) (mul_nonneg (by decide) (nonneg _))
  linarith only [s,e,mul_nonneg (nonneg u) (nonneg v)]

lemma twice {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib (k+1) : ℤ)*(Nat.fib k : ℤ) ≤ (Nat.fib (2*k) : ℤ) := by
  have p := prodId k (k-1)
  rw [Nat.sub_add_cancel hk,show k+(k-1)+1=2*k by omega] at p
  linarith only [p,mul_nonneg (nonneg k) (nonneg (k-1))]

lemma largeTwice {k : ℕ} (hk : 6 ≤ k) :
    8*(Nat.fib k : ℤ) ≤ (Nat.fib (2*k) : ℤ) ∧ 100*(Nat.fib (2*k) : ℤ) ≤ (Nat.fib (4*k) : ℤ) := by
  constructor
  · apply le_trans _ (twice (by omega : 1 ≤ k))
    exact mul_le_mul_of_nonneg_right
      ((show 8 ≤ (Nat.fib 6 : ℤ) by decide).trans (mono (by omega))) (nonneg _)
  · rw [show 4*k=2*(2*k) by omega]
    apply le_trans _ (twice (by omega : 1 ≤ 2*k))
    exact mul_le_mul_of_nonneg_right
      ((show 100 ≤ (Nat.fib 12 : ℤ) by decide).trans (mono (by omega))) (nonneg _)

lemma cat {n k : ℕ} (h : 2*k ≤ n) :
    (Nat.fib (n-k) : ℤ)^2 = (Nat.fib n : ℤ)*(Nat.fib (n-2*k) : ℤ) + (-1:ℤ)^n*(Nat.fib k : ℤ)^2 := by
  have e := vajda (n-2*k) k k
  rw [show n-2*k+k=n-k by omega,show n-k+k=n by omega] at e
  have eq : (-1:ℤ)^n = (-1:ℤ)^(n-2*k) := by
    calc
      _ = (-1:ℤ)^(n-2*k+2*k) := by rw [Nat.sub_add_cancel h]
      _ = _ := by rw [pow_add,pow_mul];norm_num
  rw [eq]
  linarith only [e]

lemma parity {n j a : ℕ} (eq : j+2*a=n) (h : ¬ Even n) : ¬ (4:ℤ) ∣ (Nat.fib j : ℤ) := by
  apply odd_fibonacci_not_divisible
  rw [Nat.odd_iff]
  rw [Nat.even_iff] at h
  omega

lemma trunc {b e t : ℤ} (hb : 0 < b)
    (lo : -(b*e+b) < b*t) (up : b*t < b*e+b) :
    -e ≤ t ∧ t ≤ e := by
  constructor
  · by_contra! h
    linarith only [lo,mul_le_mul_of_nonneg_left (show t ≤ -e-1 by omega) hb.le]
  · by_contra! h
    linarith only [up,mul_le_mul_of_nonneg_left (show e+1 ≤ t by omega) hb.le]

lemma tiny {b t : ℤ} (hb : 0 < b) (lo : -b < b*t) (up : b*t < b) : t=0 := by
  have := trunc (e:=0) hb (t:=t) (by linarith) (by linarith)
  omega

lemma signed {a : ℤ} (n : ℕ) (h : 0 ≤ a) :
    -a ≤ (-1:ℤ)^n*a ∧ (-1:ℤ)^n*a ≤ a := by
  rcases Nat.even_or_odd n with hn|hn
  · rw [hn.neg_one_pow];constructor <;> linarith
  · rw [hn.neg_one_pow];constructor <;> linarith

lemma nextSign {b u : ℤ} (hb : 0 < b) (hu : 0 < b*u) : 0 < u :=
  pos_of_mul_pos_right hu hb.le

lemma firstError {a b c f x u : ℤ} {n : ℕ}
    (hb : 0 < b) (hx : 0 ≤ x) (hxb : x ≤ 2*b)
    (eq : 4*b*x=x^2+a^2)
    (ca : a^2=b*c+(-1:ℤ)^n*f^2) (small : f^2 < b) (ud : u=4*x-c) :
    b*u=x^2+(-1:ℤ)^n*f^2 ∧ 2*x ≤ c := by
  have s := (signed n (sq_nonneg f)).2
  constructor
  · rw [ud]
    linarith only [eq,ca]
  · by_contra! h
    have r := mul_le_mul_of_nonneg_left (show c+1 ≤ 2*x by omega) hb.le
    have l := mul_le_mul_of_nonneg_left hxb hx
    linarith only [l,r,s,ca,eq,small]

lemma firstBound {b c f x u : ℤ} {n : ℕ}
    (hb : 0 < b) (hx : 0 ≤ x) (eq : b*u=x^2+(-1:ℤ)^n*f^2)
    (hc : 2*x ≤ c) (c2 : c^2 ≤ b) (f2 : 3*f^2 ≤ b) : u = 0 := by
  obtain ⟨lo,hi⟩ := signed n (sq_nonneg f)
  have x2 := pow_le_pow_left₀ (by omega : 0 ≤ 2*x) hc 2
  apply tiny hb <;> linarith only [hb,lo,hi,eq,x2,c2,f2,sq_nonneg x]

lemma refineFirst {b c e f g x u : ℤ} {n : ℕ}
    (hb : 0 < b) (hx : 0 ≤ x) (hc : 2*x ≤ c) (ec : e ≤ c)
    (eq : b*u=x^2+(-1:ℤ)^n*f^2) (ud : u=4*x-c)
    (cb : c^2=b*e+(-1:ℤ)^n*g^2)
    (fg : 64*f^2 ≤ g^2) (g2 : 3*g^2 ≤ b) : -e ≤ 8*u ∧ 8*u ≤ e := by
  obtain ⟨lo,hi⟩ := signed n (sq_nonneg f)
  have hs := (signed n (sq_nonneg g)).2
  have x2 := pow_le_pow_left₀ (by omega : 0 ≤ 2*x) hc 2
  have h : -e ≤ 4*u ∧ 4*u ≤ e := by
    apply trunc hb <;> linarith only [eq,lo,hi,hs,cb,x2,hb,fg,g2,sq_nonneg x,sq_nonneg c]
  have bnd := pow_le_pow_left₀ (by omega : 0 ≤ 16*x) (show 16*x ≤ 5*c by omega) 2
  apply trunc hb <;> linarith only [eq,lo,hi,hs,cb,bnd,hb,fg,g2,sq_nonneg x,sq_nonneg c]

lemma secondError {b c e f g x u v : ℤ} {n : ℕ}
    (eq : b*u=x^2+(-1:ℤ)^n*f^2) (ud : u=4*x-c)
    (cb : c^2=b*e+(-1:ℤ)^n*g^2) (vd : v=16*u-e) :
    b*v=u^2+2*c*u+(-1:ℤ)^n*(g^2+16*f^2) := by
  rw [vd]
  have h : 16*x^2 = (u+c)^2 := by rw [ud]; ring
  linarith only [h,eq,cb]

lemma controlSecond {b c e f g u v : ℤ} {n : ℕ}
    (ep : 0 ≤ e) (ec : e ≤ c) (eu : -e ≤ 8*u ∧ 8*u ≤ e)
    (eq : b*v=u^2+2*c*u+(-1:ℤ)^n*(g^2+16*f^2))
    (fg : 64*f^2 ≤ g^2) :
    -(17*c*e+80*g^2) ≤ 64*b*v ∧ 64*b*v ≤ 17*c*e+80*g^2 := by
  obtain ⟨lo,hi⟩ := signed n (by positivity : 0 ≤ g^2+16*f^2)
  have a := mul_nonneg (sub_nonneg.mpr eu.1) (sub_nonneg.mpr eu.2)
  have x := mul_le_mul_of_nonneg_left eu.1 (ep.trans ec)
  have y := mul_le_mul_of_nonneg_left eu.2 (ep.trans ec)
  have z := mul_le_mul_of_nonneg_right ec ep
  constructor <;> linarith only [eq,fg,a,x,y,z,lo,hi,sq_nonneg e,sq_nonneg u]

lemma vanishSecond {b c e g v : ℤ} (hb : 0 < b) (ce : c*e ≤ b)
    (g2 : 3*g^2 ≤ b) (h : -(17*c*e+80*g^2) ≤ 64*b*v ∧ 64*b*v ≤ 17*c*e+80*g^2) :
    v = 0 := by
  apply tiny hb <;> linarith only [h.1,h.2,hb,ce,g2]

lemma third {b c e f g h u v z : ℤ} {n : ℕ}
    (cv : b*v=u^2+2*c*u+(-1:ℤ)^n*(g^2+16*f^2))
    (vd : v=16*u-e) (ce : c*e=b*z+(-1:ℤ)^n*g*h) :
    b*(8*v-z)=8*u^2+c*v+(-1:ℤ)^n*(g*h+8*g^2+128*f^2) := by
  have m := congrArg (fun i => c*i) vd
  linarith only [cv,m,ce]

lemma vanishThird {b c e f g h u v z : ℤ} {n : ℕ}
    (hb : 0 < b) (hc : 0 ≤ c) (hz : 0 < z)
    (eu : -e ≤ 8*u ∧ 8*u ≤ e)
    (sv : -(17*c*e+80*g^2) ≤ 64*b*v ∧ 64*b*v ≤ 17*c*e+80*g^2)
    (ce : c*e=b*z+(-1:ℤ)^n*g*h)
    (eq : b*(8*v-z)=8*u^2+c*v+(-1:ℤ)^n*(g*h+8*g^2+128*f^2))
    (fg : 64*f^2 ≤ g^2) (gh : 100*g^2 ≤ g*h) (h3 : 3*g*h ≤ b)
    (cz : c*z ≤ b) (e2 : e^2 ≤ b) : 8*v-z = 0 := by
  have gp : 0 ≤ g*h := le_trans (by positivity) gh
  have hh := (signed n gp).2
  have bz := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) hb.le
  have c1 : -z ≤ 2*v ∧ 2*v ≤ z := by
    constructor
    · apply le_of_mul_le_mul_left _ hb
      linarith only [sv.1,h3,bz,ce,hh,gh,gp]
    · apply le_of_mul_le_mul_left _ hb
      linarith only [sv.2,h3,bz,ce,hh,gh,gp]
  have l := mul_le_mul_of_nonneg_left c1.1 hc
  have r := mul_le_mul_of_nonneg_left c1.2 hc
  have a := mul_nonneg (sub_nonneg.mpr eu.1) (sub_nonneg.mpr eu.2)
  obtain ⟨lo,hi⟩ := signed n (show 0 ≤ g*h+8*g^2+128*f^2 by positivity)
  apply tiny hb <;> linarith only [eq,lo,hi,fg,gh,h3,cz,e2,a,l,r,hb,sq_nonneg u]

lemma longProduct {n k : ℕ} (h : 6*k ≤ n) :
    (Nat.fib (n-2*k) : ℤ)*(Nat.fib (n-4*k) : ℤ) = (Nat.fib n : ℤ)*(Nat.fib (n-6*k) : ℤ) + (-1:ℤ)^n*(Nat.fib (2*k) : ℤ)*(Nat.fib (4*k) : ℤ) := by
  have e := vajda (n-6*k) (4*k) (2*k)
  rw [show n-6*k+4*k+2*k=n by omega,show n-6*k+4*k=n-2*k by omega,
    show n-6*k+2*k=n-4*k by omega] at e
  have eq : (-1:ℤ)^n = (-1:ℤ)^(n-6*k) := by
    calc
      _ = (-1:ℤ)^(n-6*k+6*k) := by rw [Nat.sub_add_cancel h]
      _ = _ := by rw [pow_add,pow_mul];norm_num
  rw [eq]
  linarith only [e]

lemma fourth {b c e f g h p v z r t : ℤ} {n : ℕ} {u : ℤ}
    (br : b*r=8*u^2+c*v+(-1:ℤ)^n*(g*h+8*g^2+128*f^2))
    (vd : v=16*u-e) (rd : r=8*v-z)
    (ee : e^2=b*t+(-1:ℤ)^n*h^2)
    (cz : c*z=b*t+(-1:ℤ)^n*g*p) :
    b*(32*r-5*t)=v^2+2*e*v+4*c*r+
      (-1:ℤ)^n*(h^2+4*g*p+32*(g*h+8*g^2+128*f^2)) := by
  have e1 : 256*u^2 = (e+v)^2 := by rw [vd];ring
  have e2 : 8*c*v=c*(z+r) := by rw [rd];ring
  linarith only [e1,e2,br,ee,cz]

lemma refineThird {b c e f g h p u v z r t : ℤ} {n : ℕ}
    (hb : 0 < b) (hc : 0 ≤ c) (ht : 0 < t)
    (ze : 100*z ≤ e) (tz : 100*t ≤ z)
    (eu : -e ≤ 8*u ∧ 8*u ≤ e) (zv : -z ≤ 2*v ∧ 2*v ≤ z)
    (br : b*r=8*u^2+c*v+(-1:ℤ)^n*(g*h+8*g^2+128*f^2))
    (vd : v=16*u-e) (rd : r=8*v-z)
    (ee : e^2=b*t+(-1:ℤ)^n*h^2) (cz : c*z=b*t+(-1:ℤ)^n*g*p)
    (gp : 3*g*p ≤ b) (hh : 100*h^2 ≤ 101*g*p) (g0 : 0 ≤ g*p)
    (small : 0 ≤ g*h+8*g^2+128*f^2 ∧ 90*(g*h+8*g^2+128*f^2) ≤ g*p) :
    (-z ≤ 7*v ∧ 7*v ≤ z) ∧ (-t ≤ 4*r ∧ 4*r ≤ t) := by
  have bt := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) hb.le
  have g1 := (signed n g0).2
  have g2 := (signed n (sq_nonneg h)).2
  obtain ⟨lo,hi⟩ := signed n small.1
  have a := mul_nonneg (sub_nonneg.mpr eu.1) (sub_nonneg.mpr eu.2)
  have l := mul_le_mul_of_nonneg_left zv.1 hc
  have q := mul_le_mul_of_nonneg_left zv.2 hc
  have rt : -(2*t) ≤ r ∧ r ≤ 2*t := by
    constructor <;> apply le_of_mul_le_mul_left _ hb <;>
      linarith only [a,l,q,br,cz,ee,lo,hi,g1,g2,hb,bt,gp,hh,small.2,sq_nonneg u]
  have nv : -z ≤ 7*v ∧ 7*v ≤ z := by omega
  have nu : -e ≤ 15*u ∧ 15*u ≤ e := by omega
  have A := mul_nonneg (sub_nonneg.mpr nu.1) (sub_nonneg.mpr nu.2)
  have L := mul_le_mul_of_nonneg_left nv.1 hc
  have Q := mul_le_mul_of_nonneg_left nv.2 hc
  refine ⟨nv,?_⟩
  constructor <;> apply le_of_mul_le_mul_left _ hb <;>
    linarith only [A,L,Q,br,cz,ee,lo,hi,g1,g2,hb,bt,gp,hh,small.2,sq_nonneg u]

lemma twiceProduct {u v n : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (h : u+v ≤ n) :
    2*(Nat.fib u : ℤ)*(Nat.fib v : ℤ) ≤ (Nat.fib n : ℤ) := by
  have a : (Nat.fib u : ℤ) ≤ 2*(Nat.fib (u-1) : ℤ) := by
    have q := recF (u-2)
    rw [show u-2+2=u by omega, show u-2+1=u-1 by omega] at q
    linarith only [q,mono (show u-2 ≤ u-1 by omega)]
  have b := prodId (u-1) v
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u),show u-1+v+1=u+v by omega] at b
  linarith only [b,mono h, mul_le_mul_of_nonneg_right a (nonneg v),
    mul_le_mul_of_nonneg_left (step hv) (nonneg u)]

lemma vanishFourth {b c e v z r t d L : ℤ} {s n : ℕ}
    (hb : 0 < b) (hc : 0 ≤ c) (he : 0 ≤ e) (ze : z ≤ e)
    (nv : -z ≤ 7*v ∧ 7*v ≤ z) (nr : -t ≤ 4*r ∧ 4*r ≤ t)
    (eq : b*(32*r-5*t)=v^2+2*e*v+4*c*r+(-1:ℤ)^n*L)
    (ll : 0 ≤ L) (lu : L ≤ 6*d) (db : 3*d ≤ b)
    (ez : e*z ≤ b) (ct : c*t ≤ b) (sp : 0 < s) (ts : t=(Nat.fib s : ℤ))
    (sh : 7 ≤ s → 24*d ≤ b ∧ 2*e*z ≤ b ∧ 2*c*t ≤ b) :
    32*r-5*t=0 := by
  obtain ⟨lo,hi⟩ := signed n ll
  have a := mul_nonneg (sub_nonneg.mpr nv.1) (sub_nonneg.mpr nv.2)
  have z0 : 0 ≤ z := by omega
  have z2 := mul_le_mul_of_nonneg_right ze z0
  have l := mul_le_mul_of_nonneg_left nv.1 he
  have q := mul_le_mul_of_nonneg_left nv.2 he
  have L := mul_le_mul_of_nonneg_left nr.1 hc
  have Q := mul_le_mul_of_nonneg_left nr.2 hc
  by_cases hs : 7 ≤ s
  · obtain ⟨g,f,j⟩ := sh hs
    apply tiny hb <;>
      linarith only [a,z2,l,q,L,Q,eq,lo,hi,lu,hb,g,f,j,sq_nonneg v]
  · have low : -5 < 32*r-5*t := by
      apply lt_of_mul_lt_mul_left _ hb.le
      linarith only [l,L,lo,eq,sq_nonneg v,ez,ct,db,lu,hb]
    have high : 32*r-5*t < 5 := by
      apply lt_of_mul_lt_mul_left _ hb.le
      linarith only [a,z2,q,Q,eq,hi,ez,ct,db,lu,hb]
    have st : t=1 ∨ t=2 ∨ t=3 ∨ t=5 ∨ t=8 := by
      rw [ts]
      have : s ≤ 6 := by omega
      interval_cases s <;> decide
    omega

lemma cross {n k : ℕ} (h : 8*k ≤ n) :
    (Nat.fib (n-2*k) : ℤ)*(Nat.fib (n-6*k) : ℤ) = (Nat.fib n : ℤ)*(Nat.fib (n-8*k) : ℤ) + (-1:ℤ)^n*(Nat.fib (2*k) : ℤ)*(Nat.fib (6*k) : ℤ) := by
  have e := vajda (n-8*k) (6*k) (2*k)
  rw [show n-8*k+6*k+2*k=n by omega,show n-8*k+6*k=n-2*k by omega,
    show n-8*k+2*k=n-6*k by omega] at e
  have eq : (-1:ℤ)^n = (-1:ℤ)^(n-8*k) := by
    calc
      _ = (-1:ℤ)^(n-8*k+8*k) := by rw [Nat.sub_add_cancel h]
      _ = _ := by rw [pow_add,pow_mul];norm_num
  rw [eq]
  linarith only [e]

lemma separated {a b : ℕ} (h : a+12 ≤ b) : 100*(Nat.fib a : ℤ) ≤ (Nat.fib b : ℤ) :=
  (mul_le_mul_of_nonneg_right (by decide : 100 ≤ (Nat.fib 12 : ℤ)) (nonneg a)).trans
    (prodLe (by omega))

theorem excludeLarge {k n : ℕ} (hk : 6 ≤ k) (kn : k < n) (up : n ≤ 10*k)
    {w : ℤ} (hw : 0 ≤ w) (hsq : (Nat.fib (n-k) : ℤ)^2+w^2=4*(Nat.fib n : ℤ)^2) : False := by
  let a := (Nat.fib (n-k) : ℤ)
  let b := (Nat.fib n : ℤ)
  let c := (Nat.fib (n-2*k) : ℤ)
  let e := (Nat.fib (n-4*k) : ℤ)
  let z := (Nat.fib (n-6*k) : ℤ)
  let f := (Nat.fib k : ℤ)
  let g := (Nat.fib (2*k) : ℤ)
  let h := (Nat.fib (4*k) : ℤ)
  let x := 2*b-w
  let u := 4*x-c
  let v := 16*u-e
  have ha : 0 < a := pos (by omega)
  have hb : 0 < b := pos (by omega)
  have hf : 0 < f := pos (by omega)
  change a^2+w^2=4*b^2 at hsq
  have hx : 0 < x := by
    unfold x
    by_contra! he
    nlinarith only [hsq,sq_pos_of_pos ha,pow_le_pow_left₀ (by omega : 0 ≤ 2*b) (sub_nonpos.mp he) 2]
  have xb : x ≤ 2*b := by unfold x; omega
  have eq : 4*b*x=x^2+a^2 := by unfold x; linarith only [hsq]
  have long : 2*k < n := by
    by_contra! ht
    have l : a*a ≤ b := prodLe (by omega)
    have q := mul_le_mul_of_nonneg_right xb hx.le
    have r := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) hb.le
    linarith only [l,q,r,hb,eq]
  have ca : a^2=b*c+(-1:ℤ)^n*f^2 := cat long.le
  have f2 : 3*f^2 ≤ b := by
    rw [sq,← mul_assoc]
    exact strongProduct (by omega) (by omega) (by omega)
  obtain ⟨bu,hc⟩ := firstError hb hx.le xb eq ca (by omega) (show u=4*x-c from rfl)
  have uPos (even : Even n) : 0 < u := by
    apply nextSign hb
    rw [bu,even.neg_one_pow]
    positivity
  have l4 : 4*k < n := by
    by_contra! hl
    have c2 : c^2 ≤ b := by rw [sq];exact prodLe (by omega)
    have eq0 := firstBound hb hx.le bu hc c2 f2
    by_cases par : Even n
    · exact (uPos par).ne' eq0
    · apply parity (j:=n-2*k) (a:=k) (by omega) par
      exact ⟨x,by change c = _;unfold u at eq0;omega⟩
  have cb : c^2=b*e+(-1:ℤ)^n*g^2 := by
    simpa only [show 2*(2*k)=4*k by omega] using cat (k:=2*k) (n:=n) (by omega)
  have g2 : 3*g^2 ≤ b := by
    rw [sq,← mul_assoc]
    exact strongProduct (by omega) (by omega) (by omega)
  have gp : 0 < g := pos (by omega)
  have ep : 0 < e := pos (by omega)
  have cp : 0 < c := pos (by omega)
  have ec : e ≤ c := mono (by omega)
  have fg : 64*f^2 ≤ g^2 := by
    have l : 8*f ≤ g := (largeTwice hk).1
    nlinarith only [pow_le_pow_left₀ (by positivity) l 2]
  have eu := refineFirst hb hx.le hc ec bu rfl cb fg g2
  have cv := secondError bu rfl cb (show v=16*u-e from rfl)
  have sv := controlSecond ep.le ec eu cv fg
  have vPos (even : Even n) : 0 < v := by
    have pu := uPos even
    apply nextSign hb
    rw [cv,even.neg_one_pow]
    positivity
  have l6 : 6*k < n := by
    by_contra! hl
    have ce : c*e ≤ b := prodLe (by omega)
    have v0 := vanishSecond hb ce g2 sv
    by_cases par : Even n
    · exact (vPos par).ne' v0
    · apply parity (j:=n-4*k) (a:=2*k) (by omega) par
      exact ⟨4*u,by change e = _;unfold v at v0;omega⟩
  have hz : 0 < z := pos (by omega)
  have ce : c*e=b*z+(-1:ℤ)^n*g*h := longProduct l6.le
  have gh : 100*g^2 ≤ g*h := by
    have l : 100*g ≤ h := (largeTwice hk).2
    linarith only [mul_le_mul_of_nonneg_left l gp.le]
  have h3 : 3*g*h ≤ b := strongProduct (by omega) (by omega) (by omega)
  by_cases old : n ≤ 8*k
  · have cz : c*z ≤ b := prodLe (by omega)
    have e2 : e^2 ≤ b := by rw [sq];exact prodLe (by omega)
    have r := third cv rfl ce
    have r0 := vanishThird hb cp.le hz eu sv ce r fg gh h3 cz e2
    by_cases par : Even n
    · have hp : 0 < h := pos (by omega)
      have vp := vPos par
      rw [r0,mul_zero,par.neg_one_pow] at r
      apply (lt_irrefl (0:ℤ))
      conv_rhs => rw [r]
      positivity
    · apply parity (j:=n-6*k) (a:=3*k) (by omega) par
      exact ⟨2*v,by change z = _;omega⟩
  let r := 8*v-z
  let t := (Nat.fib (n-8*k) : ℤ)
  let p := (Nat.fib (6*k) : ℤ)
  have tp : 0 < t := pos (by omega)
  have pp : 0 < p := pos (by omega)
  have hp : 0 < h := pos (by omega)
  have br : b*r=8*u^2+c*v+(-1:ℤ)^n*(g*h+8*g^2+128*f^2) := third cv rfl ce
  have ee : e^2=b*t+(-1:ℤ)^n*h^2 := by
    simpa only [show 2*(4*k)=8*k by omega] using cat (k:=4*k) (n:=n) (by omega)
  have cz : c*z=b*t+(-1:ℤ)^n*g*p := cross (by omega)
  have h2 : h^2=g*p+g^2 := by
    have q := cat (n:=6*k) (k:=2*k) (by omega)
    rw [show 6*k-2*k=4*k by omega,show 6*k-2*(2*k)=2*k by omega,
      (show Even (6*k) from ⟨3*k,by omega⟩).neg_one_pow] at q
    change h^2=p*g+1*g^2 at q
    linarith only [q]
  have gp3 : 3*g*p ≤ b := strongProduct (by omega) (by omega) (by omega)
  have ph : 100*g*h ≤ g*p := by
    rw [mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (separated (by omega)) gp.le
  have hh : 100*h^2 ≤ 101*g*p := by linarith only [h2,gh,ph,sq_nonneg g]
  have small : 0 ≤ g*h+8*g^2+128*f^2 ∧ 90*(g*h+8*g^2+128*f^2) ≤ g*p :=
    ⟨by positivity,by linarith only [gh,fg,ph,sq_nonneg f]⟩
  have ze : 100*z ≤ e := separated (by omega)
  have tz : 100*t ≤ z := separated (by omega)
  have zv : -z ≤ 2*v ∧ 2*v ≤ z := by
    have g1 := (signed n (mul_pos gp hp).le).2
    have bz := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) hb.le
    constructor <;> apply le_of_mul_le_mul_left _ hb <;>
      linarith only [sv.1,sv.2,h3,bz,ce,g1,gh,mul_pos gp hp]
  obtain ⟨nv,nr⟩ := refineThird hb cp.le tp ze tz eu zv br rfl rfl ee cz
    gp3 hh (mul_pos gp pp).le small
  have last := fourth br rfl rfl ee cz
  have lu : h^2+4*g*p+32*(g*h+8*g^2+128*f^2) ≤ 6*(g*p) := by
    linarith only [hh,small.2,mul_pos gp pp]
  have ez : e*z ≤ b := prodLe (by omega)
  have ct : c*t ≤ b := prodLe (by omega)
  have aux (hs : 7 ≤ n-8*k) : 24*(g*p) ≤ b ∧ 2*e*z ≤ b ∧ 2*c*t ≤ b := by
    have w : 3*g*p ≤ (Nat.fib (8*k+1) : ℤ) := strongProduct (by omega) (by omega) (by omega)
    have sh : (Nat.fib (8*k+1) : ℤ)*(Nat.fib 6 : ℤ) ≤ b := prodLe (by omega)
    rw [show (Nat.fib 6 : ℤ)=8 by decide] at sh
    exact ⟨by linarith only [w,sh], twiceProduct (by omega) (by omega) (by omega),
      twiceProduct (by omega) (by omega) (by omega)⟩
  have last0 := vanishFourth (s:=n-8*k) hb cp.le ep.le (by omega)
    nv nr last (by positivity) lu (by linarith only [gp3]) ez ct (by omega) rfl aux
  by_cases par : Even n
  · have vp := vPos par
    have rp : 0 < r := by
      apply nextSign hb
      rw [br,par.neg_one_pow]
      positivity
    rw [last0,mul_zero,par.neg_one_pow] at last
    apply (lt_irrefl (0:ℤ))
    conv_rhs => rw [last]
    positivity
  · apply parity (j:=n-8*k) (a:=4*k) (by omega) par
    exact ⟨8*r-t,by change t = _;omega⟩

-- Only gaps 1 through 5 require a finite check.
set_option maxHeartbeats 3000000 in
theorem smallCheck : ∀ k : Fin 6, ∀ n : Fin 51, 0 < k.val → k.val < n.val →
    n.val ≤ 10*k.val →
    let T := 4*(Nat.fib n.val)^2 - (Nat.fib (n.val-k.val))^2
    T.sqrt^2 ≠ T := by
  decide +kernel

theorem exclude {k n : ℕ} (hk : 0 < k) (kn : k < n) (up : n ≤ 10*k)
    (w : ℕ) : (Nat.fib (n-k))^2 + w^2 ≠ 4*(Nat.fib n)^2 := by
  intro eq
  by_cases large : 6 ≤ k
  · exact excludeLarge large kn up (Nat.cast_nonneg w) (by exact_mod_cast eq)
  · have h := smallCheck ⟨k,by omega⟩ ⟨n,by omega⟩ hk kn up
    change (Nat.sqrt (4*(Nat.fib n)^2-(Nat.fib (n-k))^2))^2 ≠ _ at h
    have rt : Nat.sqrt (w^2) = w := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by nlinarith))
      · exact Nat.le_sqrt.mpr (by rw [sq])
    rw [← eq, Nat.add_sub_cancel_left,rt] at h
    exact h rfl

lemma periodic (n : ℕ) :
    (Nat.fib n : ℤ) % 96 = (Nat.fib (n % 48) : ℤ) % 96 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < 48
    · rw [Nat.mod_eq_of_lt lt]
    · have p := ih (n-48) (by omega)
      rw [show (n-48)%48=n%48 by omega] at p
      rw [← p]
      conv => lhs; rw [show n=n-48+47+1 by omega,Nat.fib_add]
      norm_num [show Nat.fib 47 = 2971215073 by decide, show Nat.fib 48 = 4807526976 by decide]
      omega

set_option maxHeartbeats 3000000 in
lemma table96 : ∀ r : Fin 48, let x := (Nat.fib r.val : ℤ) % 96
    (x%2 = 1 → r.val%3 ≠ 0) ∧
    (x%4 = 2 → r.val%6 = 3) ∧
    (x%4 = 0 → x%8 = 0) ∧
    (x%4 = 0 → r.val%12 = 0 ∨ x = 8 ∨ x = 88) ∧
    (x%16 = 0 → x%3 = 0) ∧
    (x%32 = 8 → x = 8) ∧
    (x%32 = 24 → x = 88) ∧
    (x%32 = 0 → r.val%24 = 0) ∧
    (r.val%12=0 → x%16=0) := by
  decide +kernel

lemma at96 (k : ℕ) :
    let x := (Nat.fib k : ℤ)
    (x%2 = 1 → k%3 ≠ 0) ∧
    (x%4 = 2 → k%6 = 3) ∧
    (x%4 = 0 → x%8 = 0) ∧
    (x%4 = 0 → k%12 = 0 ∨ x%96 = 8 ∨ x%96 = 88) ∧
    (x%16 = 0 → x%3 = 0) ∧
    (x%32 = 8 → x%96 = 8) ∧
    (x%32 = 24 → x%96 = 88) ∧
    (x%32 = 0 → k%24 = 0) ∧
    (k%12=0 → x%16=0) := by
  have h := table96 ⟨k%48, by omega⟩
  dsimp only at *
  rw [← periodic] at h
  simp only [Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 96),
    Int.emod_emod_of_dvd _ (by decide : (4 : ℤ) ∣ 96),
    Int.emod_emod_of_dvd _ (by decide : (8 : ℤ) ∣ 96),
    Int.emod_emod_of_dvd _ (by decide : (16 : ℤ) ∣ 96),
    Int.emod_emod_of_dvd _ (by decide : (32 : ℤ) ∣ 96),
    Int.emod_emod_of_dvd _ (by decide : (3 : ℤ) ∣ 96),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 48),
    Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 48),
    Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 48),
    Nat.mod_mod_of_dvd _ (by decide : 24 ∣ 48)] at h
  exact h

lemma params (m n : ℤ) (h : m%2 ≠ n%2) :
    (m^2+n^2)%4 = 1 ∧ (m^2-n^2)%2 = 1 ∧
    ((m^2-n^2)%3 = 0 → (m^2+n^2)%3 ≠ 1) := by
  have sq4 (a : ℤ) : a^2%4 = a%2 := by
    rw [sq,Int.mul_emod]
    have E : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
    rcases E with e|e|e|e <;> rw [e] <;> norm_num <;> omega
  have sq3 (a : ℤ) : a^2%3 = 0 ∨ a^2%3 = 1 := by
    rw [sq,Int.mul_emod]
    have E : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
    rcases E with e|e|e <;> rw [e] <;> decide
  refine ⟨?_,?_,?_⟩
  · rw [Int.add_emod,sq4,sq4]
    omega
  · have q (a : ℤ) : a^2%2 = a%2 := by rw [← Int.emod_emod_of_dvd _ (by decide : (2:ℤ) ∣ 4),sq4,Int.emod_emod]
    rw [Int.sub_emod,q,q]
    omega
  · rw [Int.sub_emod,Int.add_emod]
    rcases sq3 m with a|a <;> rcases sq3 n with b|b <;> rw [a,b] <;> decide

lemma scale96 {x y z r : ℤ} (hx : x%96=r) (h : y=x*z) :
    y%96=(r*z)%96 := by
  rw [h,← hx,Int.mul_emod (x%96) z,Int.mul_emod x z,Int.emod_emod]

lemma shift {x u : ℤ} (ex : x%4=2) (eu : u%2=1) :
    2*x*u%8 = 4 := by
  have h : x=2+4*(x/4) := by omega
  have e : u=1+2*(u/2) := by omega
  rw [congrArg (fun z => 2*z*u%8) h]
  rw [show 2*(2+4*(x/4))*u=4*u+8*((x/4)*u) by ring]
  omega

lemma splitIndex {i j g : ℕ} {m n : ℤ} (h : m%2 ≠ n%2)
    (hj : (Nat.fib j : ℤ) = Nat.fib g * (m^2+n^2))
    (he : (Nat.fib i : ℤ) = 2 * Nat.fib g * (m^2-n^2)) :
    (i%6=3 ∧ j%3≠0) ∨ (i%24=0 ∧ g%12=0) := by
  obtain ⟨s,d,t⟩ := params m n h
  have hi := at96 i
  have hg := at96 g
  have hz := at96 j
  by_cases odd : (Nat.fib g : ℤ)%2=1
  · left
    constructor
    · apply hi.2.1
      rw [he, mul_assoc, Int.mul_emod]
      rw [show 2%4=(2:ℤ) by decide]
      have q : ((Nat.fib g : ℤ)*(m^2-n^2))%2=1 := by
        rw [Int.mul_emod,odd,d]; decide
      omega
    · apply hz.1
      rw [hj,Int.mul_emod,odd,show (m^2+n^2)%2=1 by omega];decide
  right
  have four : (Nat.fib g : ℤ)%4=0 := by
    by_contra neq
    have hh : (Nat.fib i : ℤ)%8=4 := by
      rw [he,shift (by omega : (Nat.fib g : ℤ)%4=2) d]
    have := hi.2.2.1 (by omega)
    omega
  have aux (r : ℤ) (hr : (Nat.fib g : ℤ)%96=r) (rr : r=8 ∨ r=88) : False := by
    have ei := scale96 hr (show (Nat.fib i:ℤ) = Nat.fib g * (2*(m^2-n^2)) by rw [he]; ring)
    have ej := scale96 hr hj
    have ti := hi.2.2.2.2.1
    have tj := hz.2.2.2.2.2.1
    have tk := hz.2.2.2.2.2.2.1
    clear hi hz hg
    rcases rr with rfl|rfl
    · have aa := ti (by omega)
      have bb := tj (by omega)
      apply t (by omega)
      omega
    · have aa := ti (by omega)
      have bb := tk (by omega)
      apply t (by omega)
      omega
  rcases hg.2.2.2.1 four with hg12|hg8|hg88
  · have q : (Nat.fib g : ℤ)%16 = 0 := hg.2.2.2.2.2.2.2.2 hg12
    exact ⟨hi.2.2.2.2.2.2.2.1 (by
      rw [he,Int.mul_emod,show 2*(Nat.fib g:ℤ)%32 = 0 by omega]
      simp),hg12⟩
  · exact (aux _ hg8 (Or.inl rfl)).elim
  · exact (aux _ hg88 (Or.inr rfl)).elim
lemma height {i j g : ℕ} {m n : ℤ}
    (hj : (Nat.fib j : ℤ) = Nat.fib g * (m^2+n^2))
    (he : (Nat.fib i : ℤ) = 2 * Nat.fib g * (m^2-n^2)) :
    ∃ w : ℕ, Nat.fib i^2+w^2=4*Nat.fib j^2 := by
  let w : ℤ := 4 * Nat.fib g * m * n
  refine ⟨w.natAbs, ?_⟩
  zify
  rw [sq_abs,hj,he]
  unfold w
  ring

lemma near {i j g : ℕ} {m n : ℤ} (hi : 0 < i) (lt : i < j)
    (hj : (Nat.fib j : ℤ) = Nat.fib g * (m^2+n^2))
    (he : (Nat.fib i : ℤ) = 2 * Nat.fib g * (m^2-n^2)) : 9*j < 10*i := by
  by_contra! b
  obtain ⟨w,hw⟩ := height hj he
  apply exclude (k := j-i) (n := j) (by omega) (by omega) (by omega) w
  rwa [show j-(j-i)=i by omega]

lemma periodSq (n : ℕ) :
    Nat.fib n ^ 2 ≡ Nat.fib (n%24) ^ 2 [MOD 1449] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < 24
    · rw [Nat.mod_eq_of_lt lt]
    have h := ih (n-24) (by omega)
    rw [show (n-24)%24=n%24 by omega] at h
    apply Nat.ModEq.trans _ h
    have p : Nat.fib n ≡ Nat.fib (n-24)*28657 [MOD 1449] := by
      conv => lhs; rw [show n=n-24+23+1 by omega, Nat.fib_add]
      rw [show Nat.fib 23 = 28657 by decide,show Nat.fib 24=46368 by decide]
      unfold Nat.ModEq
      omega
    apply (p.pow 2).trans
    rw [mul_pow]
    simpa only [mul_one] using (show 28657^2 ≡ 1 [MOD 1449] by decide).mul_left (Nat.fib (n-24)^2)

lemma candidate {p : ℕ} (hp : p ∣ 1449) (pos : 0 < p) (i j w : ℕ)
    (hw : Nat.fib i^2+w^2=4*Nat.fib j^2) :
    ∃ r : Fin p, (Nat.fib (i%24)^2 + r.val^2)%p = (4*Nat.fib (j%24)^2)%p := by
  refine ⟨⟨w%p, Nat.mod_lt w pos⟩, ?_⟩
  have h : w%p ≡ w [MOD p] := Nat.mod_mod w p
  exact ((Nat.ModEq.of_dvd hp (periodSq i).symm).add (h.pow 2)).trans
    (by rw [hw];exact (Nat.ModEq.of_dvd hp (periodSq j)).mul_left 4)

set_option maxHeartbeats 3000000 in
lemma sieve24 : ∀ i j : Fin 24, i.val%6 = 3 → j.val%4 ≠ 0 → Nat.fib j.val%4 = 1 →
    (∃ r : Fin 7, (Nat.fib i.val^2 + r.val^2)%7 = (4*Nat.fib j.val^2)%7) →
    (∃ r : Fin 9, (Nat.fib i.val^2 + r.val^2)%9 = (4*Nat.fib j.val^2)%9) →
    (∃ r : Fin 23, (Nat.fib i.val^2 + r.val^2)%23 = (4*Nat.fib j.val^2)%23) →
    (i.val=3 ∨ i.val=21) ∧ (j.val=1 ∨ j.val=2 ∨ j.val=23) := by
  decide +kernel

lemma fourOdd (g : ℕ) (ho : g%2 = 1) (hg : g%3 ≠ 0) : (Nat.fib g : ℤ)%4=1 := by
  have table : ∀ r : Fin 48, r.val%2 = 1 → r.val%3 ≠ 0 →
      ((Nat.fib r.val : ℤ)%96)%4=1 := by decide +kernel
  have h := table ⟨g%48,by omega⟩ (by dsimp; omega) (by dsimp;omega)
  dsimp only at h
  rw [← periodic,Int.emod_emod_of_dvd _ (by decide : (4:ℤ) ∣ 96)] at h
  exact h

lemma oddIndices {i j : ℕ} {m n : ℤ} (h : m%2 ≠ n%2)
    (hj : (Nat.fib j : ℤ) = Nat.fib (i.gcd j) * (m^2+n^2))
    (he : (Nat.fib i : ℤ) = 2 * Nat.fib (i.gcd j) * (m^2-n^2))
    (ii : i%6 = 3) (jj : j%3 ≠ 0) (nj : ¬ 4 ∣ j) :
    (i%24=3 ∨ i%24=21) ∧ (j%24=1 ∨ j%24=2 ∨ j%24=23) := by
  have go : (i.gcd j)%2=1 := by
    have nd : ¬ 2 ∣ i.gcd j := fun t => (show ¬ 2 ∣ i by omega) (t.trans (Nat.gcd_dvd_left i j))
    omega
  have gn : (i.gcd j)%3≠0 := by
    intro e
    exact jj (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero e).trans (Nat.gcd_dvd_right i j)))
  have fj : Nat.fib j%4=1 := by
    have q : (Nat.fib j : ℤ)%4=1 := by
      rw [hj,Int.mul_emod,fourOdd _ go gn,(params _ _ h).1]
      decide
    omega
  have fj' : Nat.fib (j%24)%4=1 := by
    have tab : ∀ r : Fin 48, Nat.fib r.val%4 = Nat.fib (r.val%24)%4 := by decide +kernel
    have ht := tab ⟨j%48,by omega⟩
    dsimp only at ht
    rw [Nat.mod_mod_of_dvd _ (by decide : 24 ∣ 48)] at ht
    have hp := periodic j
    omega
  obtain ⟨w,hw⟩ := height hj he
  exact sieve24 ⟨i%24,by omega⟩ ⟨j%24,by omega⟩ (by dsimp;omega) (by dsimp;omega)
    fj' (candidate (p:=7) (by decide) (by decide) i j w hw)
      (candidate (p:=9) (by decide) (by decide) i j w hw)
      (candidate (p:=23) (by decide) (by decide) i j w hw)

theorem main : H1 → H2 → OMA.R_oeis_a236539_R1_H2_R1.H1 := by
  intro odd even i j m n lt gap dy _ h hj he
  have bound := near (by omega) lt hj he
  have sqs :
      IsSquare ((2 * (Nat.fib j : ℤ) + Nat.fib i) * Nat.fib (i.gcd j)) ∧
      IsSquare ((2 * (Nat.fib j : ℤ) - Nat.fib i) * Nat.fib (i.gcd j)) := by
    refine ⟨⟨2 * Nat.fib (i.gcd j) * m,?_⟩, ⟨2 * Nat.fib (i.gcd j) * n,?_⟩⟩ <;>
      rw [hj,he] <;> ring
  rcases splitIndex h hj he with ⟨hi,hj'⟩|⟨hi,hg⟩
  · have nj : ¬ 4 ∣ j := fun hj4 => (show ¬ 4 ∣ i by omega) (dy 0 hj4)
    obtain ⟨u,v⟩ := oddIndices h hj he hi hj' nj
    exact odd i j lt bound u v sqs
  · have hj12 := (Nat.dvd_of_mod_eq_zero hg).trans (Nat.gcd_dvd_right i j)
    exact even i j lt bound (Nat.dvd_of_mod_eq_zero hi) hj12 dy sqs

end OMA.R_oeis_a236539_R1_H2_R1_H1_R1
