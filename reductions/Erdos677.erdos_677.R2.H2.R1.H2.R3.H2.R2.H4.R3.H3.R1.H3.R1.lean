import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1

-- Credit: @KoukiHama
/-!
A global divisor test for the surviving ratio-four directions, k=7.

The two projective equations in the parent force F(y)=4F(x), F(x)=x(x²-1)(x²-4)(x²-9).
Set h=gcd(x,y), t=(4x-y)/h and use the reduced slope p/q=(y²-4)/(x²-4).
This reduction isolates two independent new arithmetic steps and a remaining
exclusion. The full infinite-range exclusion is open.

1. Simultaneous sizes at the tangent. Use the order-one translated septic bound
   at the origin and at (x²,y²)=(1/3,16/3),(7/13,112/13), and the order-two
   bound at (4,4). The intended bounds on the four gcds, after scaling them
   by 2^64 and raising them to power 1000, are x^146, x^292, x^292 and x^575.
   The tangent identity F(4x)-4F(x)=420 x³ (3x²-1)(13x²-7) couples the
   three divisors, so the complementary exponent is 1000-5*146=270.
2. Overlap. For L=p-q,7(11p+4q),15(3p+4q), d=gcd(L,t), a first-order
   expansion modulo d*gcd(d,L/d) gives bounds 540,20744640,226699200
   on the three gcds. This step only needs the product equation.
3. Exclude directions in the simultaneous local image passing the resulting
   global size and prime-power tests. The local realization premise can be
   dropped here since the image step already supplies arbitrary local lifts.

The proof below combines the two arithmetic steps, including the normalization
by 7 and 15. Even after removing these constants none of the three remaining
forms can be a prime power. No external numerical certificate is assumed.
Background: Julsgaard, aiXiv 2612.03214, §10.3 (projective direction).
Wang, Erdos 677 Partial Results, §6 (44), (48)-(49) (auxiliary polynomial).
-/
namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1_H3_R1
open Finset

theorem keep {d x : ℤ} (hx : d ∣ x) (y : ℤ) : d ∣ x*y := by
  obtain ⟨z,rfl⟩ := hx
  exact ⟨z*y, mul_assoc _ _ _⟩

theorem extract {d x y : ℤ} (hy : d ∣ x*y) : d ∣ (Int.gcd x d:ℤ) * y := by
  rw [Int.gcd_eq_gcd_ab, add_mul]
  apply Int.dvd_add
  · rw [mul_right_comm]
    exact keep hy _
  · exact keep (Int.dvd_mul_right _ _) _

theorem compareG {p m : ℕ} (hp : Nat.Prime p) (d e : ℤ) :
    (Int.gcd ((p:ℤ)^m) d:ℤ) ∣ (Int.gcd ((p:ℤ)^m) e:ℤ) ∨ (Int.gcd ((p:ℤ)^m) e:ℤ) ∣ (Int.gcd ((p:ℤ)^m) d:ℤ) := by
  have lemma1 (u : ℤ) : Int.gcd ((p:ℤ)^m) u ∣ p^m := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_pow]
    exact Int.gcd_dvd_left _ _
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (lemma1 d)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (lemma1 e)
  rw [hi,hj,Nat.cast_pow,Nat.cast_pow]
  exact (le_total i j).imp (pow_dvd_pow _ ·) (pow_dvd_pow _ ·)

theorem forbidPower {d e N R : ℤ}
    (hd : 2^80 < d) (he : 2^80 < e)
    (hr : 0 < R) (hr' : R ≤ 2^18)
    (hs : ∀ k : ℤ, k ∣ d → k ∣ e → k ≤ 2^61) (eq : d*e = N*R)
    {p : ℕ} (hp : Nat.Prime p) (m : ℕ) : N ≠ (p:ℤ)^m := by
  intro hu
  rw [hu] at eq
  have hN : 0 < (p:ℤ)^m := pow_pos (by exact_mod_cast hp.pos) _
  have lim (z : ℤ) (hz : 2^80 < z) (dv : z ∣ (p:ℤ)^m*R)
      (hc : (Int.gcd ((p:ℤ)^m) z:ℤ) ≤ 2^61) : False := by
    have pos : 0 < (Int.gcd ((p:ℤ)^m) z:ℤ) := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_left z hN.ne'
    have ub := Int.le_of_dvd (mul_pos pos hr) (extract dv)
    have zz := ub.trans (mul_le_mul hc hr' hr.le (by positivity))
    exact (not_lt_of_ge (zz.trans (by decide))) hz
  rcases compareG (m:=m) hp d e with h|h
  · exact lim d hd ⟨e,eq.symm⟩ (hs _ (Int.gcd_dvd_right _ _) (Int.dvd_trans h (Int.gcd_dvd_right _ _)))
  · exact lim e he ⟨d,eq.symm.trans (mul_comm _ _)⟩ (hs _ (Int.dvd_trans h (Int.gcd_dvd_right _ _)) (Int.gcd_dvd_right _ _))

def H1 : Prop :=
  let Z := fun x : ℕ => x^2-4
  let Q := fun x : ℕ => x*(x^2-1)*(x^2-9)
  ∀ E : ℕ, E=251840000 →
  ∀ x y p q : ℕ, 4≤x → x+7≤y → Nat.gcd q p=1 →
    Z x*p=Z y*q → Q y*p=4*Q x*q → 2^E+4<x →
    ∃ t : ℤ, 0<t ∧ (Nat.gcd x y:ℤ)*t=4*(x:ℤ)-y ∧
      ∀ n r : ℤ, ((n=p-(q:ℤ) ∧ r=1) ∨ (n=11*(p:ℤ)+4*q ∧ r=7) ∨
          (n=3*(p:ℤ)+4*q ∧ r=15)) →
        ∃ d e : ℤ, d=(Int.gcd (n*r) t:ℤ) ∧ n*r=d*e ∧ 0<d ∧
          (x:ℤ)^270<d^1000 ∧ d^1000<(x:ℤ)^292 ∧ 0<e ∧ (x:ℤ)^133<e^1000

def H2 : Prop :=
  let Z := fun x : ℕ => x^2-4
  let Q := fun x : ℕ => x*(x^2-1)*(x^2-9)
  ∀ x y p q : ℕ, 4≤x → x+7≤y → Nat.gcd q p=1 →
    Z x*p=Z y*q → Q y*p=4*Q x*q → 
    ∀ t : ℤ, (Nat.gcd x y:ℤ)*t=4*(x:ℤ)-y →
      ∀ n r : ℤ, ((n=p-(q:ℤ) ∧ r=1) ∨ (n=11*(p:ℤ)+4*q ∧ r=7) ∨
          (n=3*(p:ℤ)+4*q ∧ r=15)) →
        ∀ d e : ℤ, d=(Int.gcd (n*r) t:ℤ) → n*r=d*e →
          ∀ k : ℤ, k ∣ d → k ∣ e → k ≤ 2^61

def H3 : Prop :=
  let Z := fun x : ℕ => x^2-4
  let Q := fun x : ℕ => x*(x^2-1)*(x^2-9)
  let tagged := fun (u v a b c d : ℕ) =>
    (u,v)∈[(0,1),(0,3),(0,13),(0,15),(8,5),(8,7),(8,9),(8,11)] ∧
    (((a,b)∈[(0,0),(0,3),(0,6),(1,7),(3,0),(3,3),(3,6),(6,0),(6,3),(6,6),(8,2)] ∧
      (c,d)∈[(2,3),(3,2),(7,18),(8,17),(17,8),(18,7),(22,23),(23,22)]) ∨
     ((a,b)∈[(1,8),(2,7),(2,8),(7,1),(7,2),(8,1)] ∧
      (c,d)∈[(0,0),(5,20),(10,15),(15,10),(20,5)]))
  let V := ℕ×ℕ×ℕ×ℕ
  let T := V×V×V
  let test := fun (P d h : ℕ) (w:V) =>
    let a := w.2.2.1
    let b := w.2.2.2
    ((a<h ∧ b=1) ∨ (a=1 ∧ b<h ∧ b%P=0)) ∧
      ∃ x y : ℕ, 4≤x ∧ 4≤y ∧ x%d=w.1 ∧ y%d=w.2.1 ∧
        Z x*a ≡ Z y*b [MOD h] ∧ Q y*a ≡ 4*Q x*b [MOD h]
  let ok := fun (k:T) =>
    tagged k.1.1 k.1.2.1 k.2.1.1 k.2.1.2.1 k.2.2.1 k.2.2.2.1 ∧
      test 2 16 128 k.1 ∧ test 3 9 9 k.2.1 ∧ test 5 25 125 k.2.2
  let hit := fun (d h x y p q : ℕ) (w:V) =>
    w.1=x%d ∧ w.2.1=y%d ∧ p*w.2.2.2 ≡ w.2.2.1*q [MOD h]
  let all := fun (x y p q : ℕ) (k:T) =>
    hit 16 128 x y p q k.1 ∧ hit 9 9 x y p q k.2.1 ∧
      hit 25 125 x y p q k.2.2
  ∀ k, ok k → ∀ x y p q : ℕ, 4≤x → x+7≤y → Nat.gcd q p=1 →
    Z x*p=Z y*q → Q y*p=4*Q x*q → all x y p q k →
    (∃ t : ℤ, 0<t ∧ (Nat.gcd x y:ℤ)*t=4*(x:ℤ)-y ∧
      ∀ n r : ℤ, ((n=p-(q:ℤ) ∧ r=1) ∨ (n=11*(p:ℤ)+4*q ∧ r=7) ∨
          (n=3*(p:ℤ)+4*q ∧ r=15)) →
        (∀ P : ℕ, Nat.Prime P → ∀ j : ℕ, n≠(P:ℤ)^j) ∧
        ∃ d e : ℤ, d=(Int.gcd (n*r) t:ℤ) ∧ n*r=d*e ∧ 0<d ∧
          (x:ℤ)^270<d^1000 ∧ d^1000<(x:ℤ)^292 ∧ 0<e ∧ (x:ℤ)^133<e^1000) →
    x≤2^251840000+4

theorem bigFactor {x d : ℤ} {E l : ℕ} (hx : 2^E ≤ x) (hb : 80*1000 ≤ E)
    (hl : 1 ≤ l) (hd : x^l < d^1000) (hp : 0<d) : 2^80 < d := by
  have hx1 : 1 ≤ x := (one_le_pow₀ (by decide : (1:ℤ)≤2)).trans hx
  apply lt_of_pow_lt_pow_left₀ 1000 hp.le
  rw [←pow_mul]
  exact lt_of_le_of_lt ((pow_le_pow_right₀ (by decide : (1:ℤ)≤2) hb).trans
    (hx.trans (le_self_pow₀ hx1 (by omega : l ≠ 0)))) hd

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1900000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1.H3 := by
  intro sizes overlaps exclude k hok _live x y p q hx hh hpq hz hq hk
  apply Classical.byContradiction
  intro hn
  have high := Nat.lt_of_not_ge hn
  obtain ⟨t,ht,et,hs⟩ := sizes 251840000 rfl x y p q hx hh hpq hz hq high
  apply hn
  refine exclude k hok x y p q hx hh hpq hz hq hk ⟨t,ht,et,?_⟩
  intro n r hn
  obtain ⟨d,e,hd,he,pd,ld,ud,pe,le⟩ := hs n r hn
  refine ⟨?_,d,e,hd,he,pd,ld,ud,pe,le⟩
  have hlarge : ∀ E x : ℕ, 2^E+4<x → (2:ℤ)^E ≤ (x:ℤ) := by
    intro E w hw
    exact_mod_cast (Nat.le_trans (Nat.le_add_right _ 4) hw.le)
  have low := hlarge _ _ high
  have dr := bigFactor low (by decide) (by decide) ld pd
  have er := bigFactor low (by decide) (by decide) le pe
  have cap := overlaps x y p q hx hh hpq hz hq t et n r hn d e hd he
  have hr : 0 < r ∧ r ≤ 2^18 := by
    rcases hn with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  intro P prime j
  exact forbidPower dr er hr.1 hr.2 cap he.symm prime j

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1_H3_R1
