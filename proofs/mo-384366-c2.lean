import OMAStatements.S_mo_384366_c2

open OMA.S_mo_384366_c2

open OMA.S_mo_384366_c2 renaming value → fv
open Int renaming toNat_of_nonneg → tn
open _root_ renaming sq_nonneg → sqN, mul_nonpos_of_nonneg_of_nonpos → mulNP,
  sq_pos_of_ne_zero → sqP, mul_nonneg → mN, mul_pos → mP

/-!
Adapted from the mo-384366 proof in open-math-agents, in particular its
descent by the norm-one unit 79 + 4√390. We extend the obstruction to
all indices 9^n by separating the powers of 3 before the local tests.
-/
open OMA.S_mo_384366_c2 renaming discSize → disc

private lemma discEq {f g : Form} (h : proper f g) : disc f = disc g := by
  obtain ⟨p,q,r,s,hd,h1,h2,h3⟩ := h
  unfold disc
  rw [h1,h2,h3]
  unfold fv
  linear_combination -(4*f.1*f.2.2-f.2.1^2)*(p*s-q*r+1)*hd

private def mvF (n : ℕ) [NeZero n] (f : Form) (x y : ZMod n) : ZMod n :=
  (f.1 : ZMod n)*x^2 + (f.2.1 : ZMod n)*x*y + (f.2.2 : ZMod n)*y^2

private lemma pellR (a : ℤ) (h : (2*a)%3=2) : (a : ZMod 3) = 1 := by
  have he : (2 : ZMod 3) * (a : ZMod 3) = 2 := by
    have eq : ((2*a : ℤ) : ZMod 3) = ((2:ℤ) : ZMod 3) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (show (2*a)%3 = (2:ℤ)%3 from h)
    simpa using eq
  exact (by decide : ∀ u : ZMod 3, 2*u=2 → u=1) _ he

private lemma gapF {X a : ℤ} (k : ℤ) (hx : 0 < X) (he : X^2 - a = 4)
    (hk : 0 ≤ k := by decide) (lo : k^2 < a+4 := by decide) (hi : a+4 < (k+1)^2 := by decide) : False := by
  by_cases h : X ≤ k
  · nlinarith only [he, lo, mN (show 0 ≤ k-X by omega) (show 0 ≤ k+X by omega)]
  · nlinarith only [he, hi, mN (show 0 ≤ X-(k+1) by omega) (show 0 ≤ X+(k+1) by omega)]

private lemma pell14 (n : ℕ) (X : ℤ) (hx : 0 < X)
    (he : X^2-390*(n : ℤ)^2=4) : X % 3 = 2 := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hn : n < 8
    · interval_cases n
      · norm_num at he
        have lo : (2 : ℤ) ≤ X := by nlinarith
        have hi : X ≤ (2 : ℤ) := by nlinarith
        omega
      · exact (gapF 19 hx he).elim
      · exact (gapF 39 hx he).elim
      · exact (gapF 59 hx he).elim
      · exact (gapF 79 hx he).elim
      · exact (gapF 98 hx he).elim
      · exact (gapF 118 hx he).elim
      · exact (gapF 138 hx he).elim
    · let Y : ℤ := n
      let Z := 79*Y-4*X
      let W := 79*X-1560*Y
      have hy : 8 ≤ Y := by dsimp [Y]; omega
      change X^2 - 390*Y^2 = 4 at he
      have hz : 0 ≤ Z := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mP (show 0 < 4*X-79*Y by omega) (show 0 < 4*X+79*Y by omega), mN (show 0 ≤ Y-8 by omega) (show 0 ≤ Y+8 by omega)]
      have hzlt : Z < Y := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mN (show 0 ≤ (79-1)*Y-4*X by linarith) (show 0 ≤ (79-1)*Y+4*X by linarith)]
      have hw : 0 < W := by
        dsimp [W]
        by_contra! contra
        nlinarith [mN (show 0 ≤ 1560*Y-79*X by linarith) (show 0 ≤ 1560*Y+79*X by linarith)]
      have he' : W^2 - 390*Z^2 = 4 := by dsimp [W,Z]; linear_combination he
      have hh := ih Z.toNat (by dsimp [Y] at hzlt; omega) W hw (by simpa [tn hz] using he')
      dsimp [W] at hh
      omega

private def vals14_3 : List (ZMod 3) := [0,2]
private lemma fa3 : ∀ x y, mvF 3 (14,8,29) x y ∈ vals14_3 := by decide
private lemma fa4 : ∀ x y, mvF 4 (14,8,29) x y ∈ [0,1,2,3] := by decide
private lemma fa5 : ∀ x y, mvF 5 (14,8,29) x y ∈ [0,1,4] := by decide
private lemma fa13 : ∀ x y, mvF 13 (14,8,29) x y ∈ [0,1,3,4,9,10,12] := by decide
private lemma fa16 : ∀ x y, mvF 16 (14,8,29) x y ∈ [0,2,3,4,5,8,11,12,13,14] := by decide
private lemma four14 : orderFour (14,8,29) := by
  refine ⟨29, 514, 79, ⟨195, -11, by norm_num⟩,
    ⟨0,-1,1,9, by norm_num [fv]⟩,
    ⟨13,-4,-42,13, by norm_num [fv]⟩, ?_⟩
  rintro ⟨x,y,h⟩
  let X := (7 : ℤ)*x+(2)*y
  let Y := (3 : ℤ)*x+(1)*y
  have eq : 10*X^2+39*Y^2=1 := by
    dsimp [X,Y]
    change (29:ℤ)^2*x^2+(514:ℤ)*x*y+79*y^2=1 at h
    linear_combination h
  by_cases hn : X = 0
  · rw [hn] at eq
    omega
  · nlinarith [sqP hn,sqN Y]


/- In a nice basis the discriminant magnitude factors as c*d, where
d = 4a² - m²c. Primitivity at 3 forces the whole extra factor 81^n
onto one side. When it lands on c it can be absorbed into m². -/
private lemma splitPower (c d : ℤ) (n : ℕ) (h : c*d = 1560*81^n)
    (hp : 3 ∣ c → ¬ 3 ∣ d) :
    ∃ u v : ℤ, ∃ i j : ℕ, c = u*81^i ∧ d = v*81^j ∧ u*v = 1560 ∧
      (3 ∣ u → j = 0) := by
  have strip (x y : ℤ) (hx : ¬ 3 ∣ x) (he : x*y = 1560*81^n) :
      ∃ z : ℤ, y = z*81^n ∧ x*z = 1560 := by
    have co : IsCoprime x (3 : ℤ) := by
      rcases (show x%3 = 1 ∨ x%3 = 2 by omega) with h1|h1
      · exact ⟨1,-(x/3), by linarith [show x - 3*(x/3) = 1 by omega]⟩
      · exact ⟨-1,x/3+1, by linarith [show x - 3*(x/3) = 2 by omega]⟩
    have co' : IsCoprime (81^n : ℤ) x := (show IsCoprime ((3:ℤ)^4) x from co.symm.pow_left).pow_left
    obtain ⟨z,hz⟩ := co'.dvd_of_dvd_mul_left (show (81:ℤ)^n ∣ x*y by rw [he]; exact dvd_mul_left _ _)
    refine ⟨z, by rw [hz,mul_comm], mul_right_cancel₀ (show (81:ℤ)^n ≠ 0 by positivity) ?_⟩
    rw [hz] at he
    linear_combination he
  by_cases hc : 3 ∣ c
  · obtain ⟨z,hz,he⟩ := strip d c (hp hc) (by rw [mul_comm,h])
    exact ⟨z,d,n,0,hz,by simp,by rw [mul_comm,he],fun _ => rfl⟩
  · obtain ⟨z,hz,he⟩ := strip c d hc h
    exact ⟨c,z,0,n,by simp,hz,he,fun h' => (hc h').elim⟩

private lemma powers {n : ℕ} [NeZero n] {T : List (ZMod n)}
    (one : 1 ∈ T) (step : ∀ x ∈ T, x*81 ∈ T) (i : ℕ) : (81:ZMod n)^i ∈ T := by
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ]; exact step _ ih

private lemma exc {a m u v : ℤ} {i j : ℕ} {n : ℕ} [NeZero n]
    {R T : List (ZMod n)} (hr : ∀ x y, mvF n (14,8,29) x y ∈ R)
    (ht : ∀ k : ℕ, (81:ZMod n)^k ∈ T)
    (va : ∃ x y, a = fv (14,8,29) x y)
    (vb : ∃ x y, a*(u*81^i) = fv (14,8,29) x y)
    (he : 4*a^2 = m^2*u+v*81^j) (pu : u*v = 1560) (hu : 0 < u)
    (U V : ℤ) (e : u.toNat = U.toNat) (hU : 0 < U := by decide)
    (hV : U*V = 1560 := by decide)
    (h : ∀ l ∈ T, ∀ r ∈ T, ∀ b ∈ R, b*((U:ZMod n)*l) ∈ R →
      ∀ t : ZMod n, 4*b^2 ≠ t^2*(U:ZMod n)+(V:ZMod n)*r := by decide) : False := by
  have eu : u = U := by omega
  subst u
  have ev : v = V := mul_left_cancel₀ hu.ne' (pu.trans hV.symm)
  subst v
  obtain ⟨x,y,ha⟩ := va
  obtain ⟨z,w,hb⟩ := vb
  have mem (x y : ℤ) : ((fv (14,8,29) x y : ℤ) : ZMod n) ∈ R := by
    simpa [mvF, fv] using hr (x : ZMod n) (y : ZMod n)
  have hm := mem z w
  rw [← hb] at hm
  push_cast at hm
  apply h _ (ht i) _ (ht j) _ (ha ▸ mem x y) hm (m : ZMod n)
  exact_mod_cast congrArg (fun t : ℤ => (t : ZMod n)) he

private lemma bad3 {u v a m : ℤ} {j : ℕ}
    (he : 4*a^2 = m^2*u+v*81^j) (pu : u*v = 1560) (hu : 0 < u)
    (hj : 3 ∣ u → j = 0) (e : u.toNat = 6 ∨ u.toNat = 15) : False := by
  have h : u = 6 ∨ u = 15 := by omega
  rw [hj (by omega)] at he
  have em := congrArg (fun t : ℤ => (t : ZMod 3)) he
  rcases h with h|h
  · subst u
    have : v = 260 := by omega
    subst v
    norm_num at em
    revert em
    generalize (a : ZMod 3) = b
    generalize (m : ZMod 3) = t
    revert b t
    decide
  · subst u
    have : v = 104 := by omega
    subst v
    norm_num at em
    revert em
    generalize (a : ZMod 3) = b
    generalize (m : ZMod 3) = t
    revert b t
    decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma eliminate {a m u v : ℤ} {i j : ℕ}
    (va : ∃ x y, a = fv (14,8,29) x y)
    (vb : ∃ x y, a*(u*81^i) = fv (14,8,29) x y)
    (ha : 0 < a) (he : 4*a^2 = m^2*u+v*81^j) (pu : u*v = 1560)
    (hu : 0 < u) (hj : 3 ∣ u → j = 0) : False := by
  have hv : 0 < v := by by_contra! h; nlinarith [mulNP hu.le h]
  have dv : u.toNat ∣ 1560 := by
    refine ⟨v.toNat, ?_⟩
    exact_mod_cast (show (1560 : ℤ) = (u.toNat : ℤ) * (v.toNat : ℤ) by simpa [tn hu.le,tn hv.le] using pu.symm)
  have hdiv : u.toNat ∈ (1560 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dv, by decide⟩
  rw [show (1560 : ℕ).divisors = {1,2,3,4,5,6,8,10,12,13,15,20,24,26,30,39,40,52,60,65,78,104,120,130,156,195,260,312,390,520,780,1560} by decide] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  have t4 : ∀ k : ℕ, (81:ZMod 4)^k ∈ [1] := powers (by decide) (by decide)
  have e4 := @exc _ _ _ _ _ _ _ _ _ _ fa4 t4 va vb he pu hu
  have t5 : ∀ k : ℕ, (81:ZMod 5)^k ∈ [1] := powers (by decide) (by decide)
  have e5 := @exc _ _ _ _ _ _ _ _ _ _ fa5 t5 va vb he pu hu
  have t13 : ∀ k : ℕ, (81:ZMod 13)^k ∈ [1,3,9] := powers (by decide) (by decide)
  have e13 := @exc _ _ _ _ _ _ _ _ _ _ fa13 t13 va vb he pu hu
  have t16 : ∀ k : ℕ, (81:ZMod 16)^k ∈ [1] := powers (by decide) (by decide)
  have e16 := @exc _ _ _ _ _ _ _ _ _ _ fa16 t16 va vb he pu hu
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact e16 1 1560 h
  · exact e16 2 780 h
  · exact e16 3 520 h
  · exact e4 4 390 h
  · exact e5 5 312 h
  · exact bad3 he pu hu hj (Or.inl h)
  · exact e4 8 195 h
  · exact e5 10 156 h
  · exact e4 12 130 h
  · exact e13 13 120 h
  · exact bad3 he pu hu hj (Or.inr h)
  · exact e4 20 78 h
  · exact e4 24 65 h
  · exact e13 26 60 h
  · exact e5 30 52 h
  · exact e13 39 40 h
  · exact e4 40 39 h
  · exact e4 52 30 h
  · exact e4 60 26 h
  · exact e13 65 24 h
  · exact e13 78 20 h
  · exact e4 104 15 h
  · exact e4 120 13 h
  · exact e5 130 12 h
  · exact e4 156 10 h
  · exact e5 195 8 h
  · exact e4 260 6 h
  · exact e4 312 5 h
  · have eu : u = 390 := by omega
    subst u
    have ev : v = 4 := by omega
    rw [hj (by decide), ev, pow_zero, mul_one] at he
    have hp := pell14 m.natAbs (2*a) (by omega)
      (by rw [Int.natCast_natAbs, sq_abs]; nlinarith only [he])
    obtain ⟨x,y,hxy⟩ := va
    have hm : (a : ZMod 3) ∈ vals14_3 := by
      rw [hxy]
      simpa [fv, mvF] using fa3 (x : ZMod 3) (y : ZMod 3)
    rw [pellR a hp] at hm
    exact (by decide : (1 : ZMod 3) ∉ vals14_3) hm
  · exact e4 520 3 h
  · exact e4 780 2 h
  · exact e4 1560 1 h

private lemma positiveSub {n f} (hf : subform n f) (x y : ℤ) (hn : x ≠ 0 ∨ y ≠ 0) :
    0 < fv f x y := by
  obtain ⟨_,p,q,r,s,hd,h⟩ := hf
  rw [h]
  have hxy : p*x+q*y ≠ 0 ∨ r*x+s*y ≠ 0 := by
    by_contra! e
    have nz : p*s-q*r ≠ 0 := by rw [hd]; positivity
    rcases hn with hx|hy
    · apply hx
      apply (mul_eq_zero.mp (show (p*s-q*r)*x = 0 by linear_combination s*e.1 - q*e.2)).resolve_left nz
    · apply hy
      apply (mul_eq_zero.mp (show (p*s-q*r)*y = 0 by linear_combination p*e.2 - r*e.1)).resolve_left nz
  generalize p*x+q*y = X, r*x+s*y = Y at *
  change 0 < 14*X^2+8*X*Y+29*Y^2
  rcases hxy with h'|h' <;> nlinarith only [sqN (X+Y), sqN X, sqN Y, sqP h']

private lemma discSub {n f} (hf : subform n f) : disc f = 1560*81^n := by
  obtain ⟨_,p,q,r,s,hd,h⟩ := hf
  have ha := h 1 0
  have hb := h 1 1
  have hc := h 0 1
  norm_num [fv] at ha hb hc
  have mid : f.2.1 = 28*p*q + 8*(p*s+q*r) + 58*r*s := by linarith
  unfold disc
  rw [ha,mid,hc,show (81:ℤ)^n = (p*s-q*r)^2 by rw [hd,← pow_mul,mul_comm, pow_mul]; norm_num]
  ring

private lemma unitAtThree {f : Form} {a m c : ℤ} (h : proper f (a,m*c,a*c))
    (hf : ∃ x y, ¬ 3 ∣ fv f x y) (hc : 3 ∣ c) : ¬ 3 ∣ a := by
  obtain ⟨p,q,r,s,hd,ha,hb,he⟩ := h
  obtain ⟨x,y,hxy⟩ := hf
  change a = fv f p r at ha
  change m*c = 2*f.1*p*q + f.2.1*(p*s+q*r) + 2*f.2.2*r*s at hb
  change a*c = fv f q s at he
  have eq : fv f x y = a*(s*x-q*y)^2 + m*c*(s*x-q*y)*(p*y-r*x) + a*c*(p*y-r*x)^2 := by
    rw [he,hb,ha]
    unfold fv
    linear_combination -(f.1*x^2+f.2.1*x*y+f.2.2*y^2)*(p*s-q*r+1)*hd
  intro h
  apply hxy
  rw [eq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc _) _) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)

private lemma obstruction {n f} (hf : subform n f) : ¬ nice f := by
  rintro ⟨a,m,c,h⟩
  have hd := (discEq h).symm.trans (discSub hf)
  change 4*a*(a*c)-(m*c)^2 = 1560*81^n at hd
  have h3 := unitAtThree h hf.1
  obtain ⟨p,q,r,s,hdet,hp,_,hq⟩ := h
  change a = fv f p r at hp
  change a*c = fv f q s at hq
  have ha : 0 < a := hp.symm ▸ positiveSub hf p r (by by_contra! e; simp [e.1,e.2] at hdet)
  have hac : 0 < a*c := by
    rw [hq]
    exact positiveSub hf q s (by by_contra! e; simp [e.1,e.2] at hdet)
  have hc : 0 < c := by by_contra! h; exact hac.not_ge (mulNP ha.le h)
  let d := 4*a^2-m^2*c
  have hd' : c*d = 1560*81^n := by dsimp [d]; linear_combination hd
  have hp3 : 3 ∣ c → ¬ 3 ∣ d := by
    intro h' hdv
    have hh : 3 ∣ 4*a^2 := by
      rw [show 4*a^2 = d+m^2*c by dsimp [d]; ring]
      exact dvd_add hdv (dvd_mul_of_dvd_right h' (m^2))
    have pr : Prime (3:ℤ) := by norm_num
    exact h3 h' (pr.dvd_of_dvd_pow ((pr.dvd_or_dvd hh).resolve_left (by decide)))
  obtain ⟨u,v,i,j,eu,ev,pu,hj⟩ := splitPower c d n hd' hp3
  have hu : 0 < u := by
    rw [eu] at hc
    by_contra! h
    exact hc.not_ge (mul_nonpos_of_nonpos_of_nonneg h (by positivity))
  obtain ⟨_,P,Q,R,S,_,H⟩ := hf
  apply eliminate (i := i) (m := m*9^i) _ _ ha _ pu hu hj
  · exact ⟨_,_,hp.trans (H p r)⟩
  · rw [← eu]
    exact ⟨_,_,hq.trans (H q s)⟩
  · have hi : (81:ℤ)^i = (9^i : ℤ)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    dsimp [d] at ev
    rw [eu,hi] at ev
    linear_combination ev

private lemma noOne {X Y D : ℤ} (hd : 1 < D) (h : 10*X^2+D*Y^2 = 1) : False := by
  by_cases hy : Y = 0
  · rw [hy] at h
    norm_num at h
    omega
  · have h1 : 1 ≤ Y^2 := by have := sqP hy; omega
    nlinarith only [sqN X, h, hd, mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ D)]

/- Choose bases with last coefficient u*w. The squared forms diagonalize
as 10 X² + 39·81^n Y². Conjugating reflection in a diagonal axis and
reversing the second input gives the proper equivalences below. -/
private lemma examples (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 4) :
    ∃ f, subform n f ∧ orderFour f := by
  interval_cases n
  · refine ⟨(179,-21234,629901), ⟨⟨1,0,by decide⟩,3,-180,1,-57,by decide,?_⟩,
      179,-21234,3519,⟨-949,-8,by norm_num⟩,⟨1,0,0,1,by norm_num [fv]⟩,
      ⟨37,12,114,37,by norm_num [fv]⟩,?_⟩
    · intro X Y
      simp only [fv]
      ring
    · rintro ⟨X,Y,H⟩
      simp only [fv] at H
      apply noOne (X := (19)*X-(6)*Y) (Y := (1)*Y-(3)*X)
        (D := 3159) (by decide)
      linear_combination H
  · refine ⟨(1589,1684274,446316731), ⟨⟨1,0,by decide⟩,-6,-3189,7,3707,by decide,?_⟩,
      1589,1684274,280879,⟨331767,-313,by norm_num⟩,⟨1,0,0,1,by norm_num [fv]⟩,
      ⟨-299,100,894,-299,by norm_num [fv]⟩,?_⟩
    · intro X Y
      simp only [fv]
      ring
    · rintro ⟨X,Y,H⟩
      simp only [fv] at H
      apply noOne (X := (149)*X-(-50)*Y) (Y := (-1)*Y-(3)*X)
        (D := 255879) (by decide)
      linear_combination H
  · refine ⟨(20459,-279079234,951723198581), ⟨⟨1,0,by decide⟩,-39,265998,5,-34121,by decide,?_⟩,
      20459,-279079234,46518559,⟨97150511,7122,by norm_num⟩,⟨1,0,0,1,by norm_num [fv]⟩,
      ⟨-9635,-3212,-28902,-9635,by norm_num [fv]⟩,?_⟩
    · intro X Y
      simp only [fv]
      ring
    · rintro ⟨X,Y,H⟩
      simp only [fv] at H
      apply noOne (X := (-4817)*X-(-1606)*Y) (Y := (1)*Y-(3)*X)
        (D := 20726199) (by decide)
      linear_combination H
  · refine ⟨(321389,68861218914,3688573247986851), ⟨⟨1,0,by decide⟩,-132,-14141277,73,7820505,by decide,?_⟩,
      321389,68861218914,11476974159,⟨15598435535,-72801,by norm_num⟩,⟨1,0,0,1,by norm_num [fv]⟩,
      ⟨-187811,62604,563430,-187811,by norm_num [fv]⟩,?_⟩
    · intro X Y
      simp only [fv]
      ring
    · rintro ⟨X,Y,H⟩
      simp only [fv] at H
      apply noOne (X := (93905)*X-(-31302)*Y) (Y := (-1)*Y-(3)*X)
        (D := 1678822119) (by decide)
      linear_combination H

theorem OMA.solution : type_of% @OMA.S_mo_384366_c2.main := by
  have base : subform 0 (14,8,29) := by
    refine ⟨⟨1,0,by decide⟩,1,0,0,1,by decide,?_⟩
    simp
  refine ⟨⟨four14, obstruction base⟩, fun _ _ hf => ⟨discSub hf, obstruction hf⟩, ?_⟩
  intro n lo hi
  obtain ⟨f,hf,ho⟩ := examples n lo hi
  refine ⟨f,hf,positiveSub hf,ho,?_,obstruction hf⟩
  intro h
  have hd := (discEq h).trans (discSub hf)
  interval_cases n <;> norm_num [disc] at hd
