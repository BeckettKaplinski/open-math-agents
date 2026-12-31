import OMAReductions.R_oeis_a210484_R1_H2_R2
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a210484_R1_H2_R2_H2_R1

/-!
# A210484: the nonintegral ratio and two coefficient tests

The norm model comes from @minimumnz and the target from @PythonProgrammer77.
We extend the integral-ratio cubic descent of #423064. The new issue is
that translating r³a and r³b directly does not give primitive roots.

In a collision, d = g e with g a unitary divisor of r and e coprime
to rs. Write r = g h and j = r²h. Translate ja and jb by t = s³e.
After extracting e³ the gaps become Au³, Bv³, Cw³. For each r,s there
are finitely many coefficient choices. The prime factors of r and s
are all 1 mod 3. At s one tests a sum of two unit cubes. At j one
tests two separate cube congruences and their product constraint.
Neither test requires knowing a point on the cubic.
-/

/-- Descent with a common multiplier j coprime to the extracted part. -/
def H1 : Prop :=
  ∀ a b j x y z e t k : ℕ, 0 < x → 0 < y → 0 < z → 0 < e → e ∣ t →
    e ∣ a*b*(a+b) → e.Coprime j → a.Coprime b →
    j*a = x+t → j*b = y+t → z = j*(a+b)+t → x*y*z = k*e^3 →
    ∃ A B C u v w : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A*B*C = k ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ u.Coprime v ∧ u.Coprime w ∧ v.Coprime w ∧
      u*v*w = e ∧ A*u^3 = x ∧ B*v^3 = y ∧ C*w^3 = z

/-- The remaining square condition over the surviving plane cubics. -/
def H2 : Prop :=
  ∀ r s g h A B C : ℕ, 1 < r → r < s → r.Coprime s →
    (∀ p : ℕ, p.Prime → p ∣ r*s → p%3 = 1) →
    g*h = r → g.Coprime h → 0 < A → 0 < B → 0 < C → A*B*C+s*r^8 = s^9 →
    let j := r^2*h
    (∃ i l : ℕ, i < s ∧ l < s ∧ i.Coprime s ∧ l.Coprime s ∧
      A*i^3+B*l^3 ≡ C [MOD s]) →
    (∃ i l : ℕ, i < j ∧ l < j ∧ i.Coprime j ∧ l.Coprime j ∧
      j ∣ A*i^3+C ∧ j ∣ B*l^3+C ∧ C ≡ s^3*i*l [MOD j]) →
    ∀ u v w : ℕ, 0 < u → 0 < v → 0 < w → u.Coprime v → u.Coprime w → v.Coprime w →
    2*B*v^2 < s^3*u*w → B*v^3 ≤ A*u^3 → A*u^3+B*v^3+3*s^3*u*v*w = C*w^3 →
    let e := u*v*w
    e.Coprime (r*s) →
    ∀ a b D : ℕ, j*a = A*u^3+s^3*e → j*b = B*v^3+s^3*e →
    a.Coprime b → a^2+a*b+b^2 = D*r^2 → ¬IsSquare (D*r^2) →
    (D*s^2).Coprime (g*e) →
    (∃ i : ℕ, i < g*e ∧ i.Coprime (g*e) ∧ i^2 ≡ D [MOD g*e]) →
    ∀ n : ℕ, n^2+3*(g*e)^2 ≠ 4*D*s^2

variable {a b c d t x y z D r s k e j g h : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423064
-- Credit: @kumagi

lemma shift {g m : ℕ} (hd : g ∣ t) : g.Coprime (m+t) ↔ g.Coprime m := by
  obtain ⟨j,rfl⟩ := hd
  exact Nat.coprime_add_mul_left_right _ _ _

/-- Each gcd extracts a whole cube. -/
lemma extract {g : ℕ} (hg : g ∣ d) (hx : 0 < x)
    (hy : g.Coprime y) (hz : g.Coprime z) (h : x*y*z = k*d^3) :
    ∃ A : ℕ, 0 < A ∧ A*g^3 = x := by
  have hh : g^3 ∣ x*y*z := by
    rw [h]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg 3) _
  obtain ⟨A,hA⟩ := (hy.pow_left 3).dvd_of_dvd_mul_right
    ((hz.pow_left 3).dvd_of_dvd_mul_right hh)
  exact ⟨A,Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hA; omega),
    (mul_comm _ _).trans hA.symm⟩

theorem descend : H1 := by
  intro a b j x y z d t k hx hy hz hd ht hab hj hc ex ey ez hp
  have ha : (a*b).Coprime (a+b) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.coprime_self_add_right.mpr hc,
      by rw [add_comm]; exact Nat.coprime_self_add_right.mpr hc.symm⟩
  let u := d.gcd a
  let v := d.gcd b
  let w := d.gcd (a+b)
  have eu : u ∣ a := Nat.gcd_dvd_right _ _
  have ev : v ∣ b := Nat.gcd_dvd_right _ _
  have ew : w ∣ a+b := Nat.gcd_dvd_right _ _
  have du : u ∣ d := Nat.gcd_dvd_left _ _
  have dv : v ∣ d := Nat.gcd_dvd_left _ _
  have dw : w ∣ d := Nat.gcd_dvd_left _ _
  have ed : u*v*w = d := by
    unfold u v w
    rw [← hc.gcd_mul d,← ha.gcd_mul d,Nat.gcd_eq_left hab]
  have hu : u.Coprime b := hc.of_dvd_left eu
  have hv : v.Coprime a := hc.symm.of_dvd_left ev
  have ha' := Nat.coprime_mul_iff_left.mp ha
  have hw := ha.symm.of_dvd_left ew
  have hz' {g : ℕ} (h : g ∣ d) (co : g.Coprime (a+b)) : g.Coprime z := by
    rw [ez]
    exact (shift (h.trans ht)).mpr ((hj.of_dvd_left h).mul_right co)
  obtain ⟨A,hA,h₁⟩ := extract du hx ((shift (du.trans ht)).mp
    (ey ▸ (hj.of_dvd_left du).mul_right hu : u.Coprime (y+t)))
    (hz' du (ha'.1.of_dvd_left eu)) hp
  obtain ⟨B,hB,h₂⟩ := extract dv hy ((shift (dv.trans ht)).mp
    (ex ▸ (hj.of_dvd_left dv).mul_right hv : v.Coprime (x+t)))
    (hz' dv (ha'.2.of_dvd_left ev)) (by rw [mul_comm y x]; exact hp : y*x*z = k*d^3)
  obtain ⟨h₁',h₂'⟩ := Nat.coprime_mul_iff_right.mp hw
  obtain ⟨C,hC,h₃⟩ := extract dw hz ((shift (dw.trans ht)).mp
    (ex ▸ (hj.of_dvd_left dw).mul_right h₁' : w.Coprime (x+t)))
    ((shift (dw.trans ht)).mp
    (ey ▸ (hj.of_dvd_left dw).mul_right h₂' : w.Coprime (y+t))) (by rw [mul_assoc,mul_comm z]; exact hp : z*x*y = k*d^3)
  refine ⟨A,B,C,u,v,w,hA,hB,hC,?_,Nat.gcd_pos_of_pos_left _ hd,
    Nat.gcd_pos_of_pos_left _ hd,Nat.gcd_pos_of_pos_left _ hd,hu.of_dvd_right ev,
    (h₁'.of_dvd_right eu).symm,(h₂'.of_dvd_right ev).symm,ed,h₁,h₂,h₃⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < d^3 by positivity)
  calc
    A*B*C*d^3 = A*u^3*(B*v^3)*(C*w^3) := by rw [← ed]; ring
    _ = _ := by rw [h₁,h₂,h₃,hp]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a210484.R1.lean#L58-L98
-- Credit: @minimumnz
private theorem norm_prime {m n p : ℕ} (co : m.Coprime n) (hp : p.Prime)
    (hd : p^2 ∣ m^2+m*n+n^2) : p % 3 = 1 := by
  have hd1 : p ∣ m^2+m*n+n^2 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
  have hp3 : p ≠ 3 := by
    rintro rfl
    have finite : ∀ a b : Fin 9, 9 ∣ a.val^2+a.val*b.val+b.val^2 →
        3 ∣ a.val ∧ 3 ∣ b.val := by decide
    have hmod : m^2+m*n+n^2 ≡ (m%9)^2+(m%9)*(n%9)+(n%9)^2 [MOD 9] :=
      ((Nat.mod_modEq m 9).symm.pow 2 |>.add ((Nat.mod_modEq m 9).symm.mul
        (Nat.mod_modEq n 9).symm)).add ((Nat.mod_modEq n 9).symm.pow 2)
    have ⟨h1,h2⟩ := finite ⟨m%9,Nat.mod_lt _ (by decide)⟩ ⟨n%9,Nat.mod_lt _ (by decide)⟩
      (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
    have hg : 3 ∣ m.gcd n := Nat.dvd_gcd (by change 3 ∣ m%9 at h1; omega)
      (by change 3 ∣ n%9 at h2; omega)
    rw [co] at hg
    omega
  let : Fact p.Prime := ⟨hp⟩
  have heq : (m:ZMod p)^2+m*n+n^2=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (m^2+m*n+n^2) p).2 hd1
  have hn : (n:ZMod p) ≠ 0 := by
    intro h
    have hm : (m:ZMod p) = 0 := by simpa [h] using heq
    have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff m p).mp hm) ((ZMod.natCast_eq_zero_iff n p).mp h)
    rw [co] at hg
    exact hp.not_dvd_one hg
  let x : ZMod p := m/n
  have hx : x^2+x+1 = 0 := by dsimp [x]; field_simp; linear_combination heq
  have hx1 : x ≠ 1 := by
    intro h
    have h3 : ((3:ℕ) : ZMod p) = 0 := by rw [h] at hx; linear_combination hx
    rcases (Nat.dvd_prime Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h3) with hh|hh
    · exact hp.ne_one hh
    · exact hp3 hh
  have hx3 : x^3=1 := by linear_combination (x-1)*hx
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx3
  have ho : orderOf x = 3 := ((Nat.dvd_prime Nat.prime_three).mp
    (orderOf_dvd_of_pow_eq_one hx3)).resolve_left (fun h => hx1 (orderOf_eq_one_iff.mp h))
  have hd3 := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at hd3
  have := hp.two_le
  omega

/-- The part of d supported on r is an entire unitary divisor of r.
In particular removing only g, rather than a divisor of r³, suffices. -/
theorem unitary_split (hr : 0 < r) (hd : 0 < d)
    (rs : r.Coprime s) (ab : a.Coprime b) (cd : c.Coprime d)
    (hu : a^2+a*b+b^2 = D*r^2) (hv : c^2+c*d+d^2 = D*s^2)
    (he : r*(a*b*(a+b)) = s*(c*d*(c+d))) :
    ∃ g h e : ℕ, 0 < g ∧ 0 < h ∧ 0 < e ∧ g*h = r ∧ g*e = d ∧
      g.Coprime h ∧ e.Coprime (r*s) ∧ e ∣ a*b*(a+b) := by
  have hl := OMA.R_oeis_a210484_R1_H2_R2.coprime_norm ab
  have hm := OMA.R_oeis_a210484_R1_H2_R2.coprime_norm cd
  rw [hu] at hl
  rw [hv] at hm
  have hF : (a*b*(a+b)).Coprime r := hl.of_dvd_right
    (dvd_mul_of_dvd_right (dvd_pow_self r (by decide : 2 ≠ 0)) _)
  have hd' : d ∣ c*d*(c+d) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hds : d.Coprime s := (hm.of_dvd_left hd').of_dvd_right
    (dvd_mul_of_dvd_right (dvd_pow_self s (by decide : 2 ≠ 0)) _)
  obtain ⟨g,e,hg,he',hge⟩ := Nat.dvd_mul.mp
    (show d ∣ r*(a*b*(a+b)) by rw [he]; exact dvd_mul_of_dvd_right hd' _)
  obtain ⟨h,hgh⟩ := hg
  have gp : 0 < g := Nat.pos_of_dvd_of_pos ⟨h,hgh⟩ hr
  have hp : 0 < h := Nat.pos_of_dvd_of_pos (hgh.symm ▸ dvd_mul_left _ _) hr
  have ep : 0 < e := Nat.pos_of_dvd_of_pos (hge ▸ dvd_mul_left _ _) hd
  have er := hF.of_dvd_left he'
  have eh : e.Coprime h := er.of_dvd_right (by rw [hgh]; exact dvd_mul_left _ _)
  have hr' : r ∣ c*d*(c+d) := rs.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_right _ _)
  have hh : h ∣ c*(c+d) := by
    apply eh.symm.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gp
    rw [← hgh,← mul_assoc g e,hge,show d*(c*(c+d)) = c*d*(c+d) by ring]
    exact hr'
  have hdc : d.Coprime (c*(c+d)) := cd.symm.mul_right
    (by rw [add_comm c d]; exact Nat.coprime_self_add_right.mpr cd.symm)
  have gh := (hdc.of_dvd_right hh).of_dvd_left (show g ∣ d by rw [← hge]; exact dvd_mul_right _ _)
  exact ⟨g,h,e,gp,hp,ep,hgh.symm,hge,gh,er.mul_right
    (hds.of_dvd_left (by rw [← hge]; exact dvd_mul_left _ _)),he'⟩

/-- Evaluate the monic cubic at the translation, keeping a factor
of g³ outside the product so that both implications are available. -/
lemma translate (hv : c^2+c*d+d^2 = D*s^2)
    (hu : a^2+a*b+b^2 = D*r^2) (hj : g*j = r^3) (hd : g*e = d)
    (ha : j*a = x+s^3*e) (hb : j*b = y+s^3*e) :
    g^3*(x*y*(j*(a+b)+s^3*e)) + s*r^8*d^3 + r^8*(s*(c*d*(c+d))) =
      s^9*d^3 + r^8*(r*(a*b*(a+b))) := by
  have h₁ : g*x+s^3*d = r^3*a := by rw [← hd,← hj,mul_assoc g j,ha]; ring
  have h₂ : g*y+s^3*d = r^3*b := by rw [← hd,← hj,mul_assoc g j,hb]; ring
  have h₃ : g^3*(x*y*(j*(a+b)+s^3*e)) =
      g*x*(g*y)*(r^3*(a+b)+s^3*d) := by rw [← hd,← hj]; ring
  rw [h₃]
  have id (X Y T U V : ℕ) (h : X+T = U) (h' : Y+T = V) :
      X*Y*(U+V+T)+T*(U^2+U*V+V^2) = T^3+U*V*(U+V) := by
    rw [← h,← h']; ring
  rw [mul_add (r^3) a b]
  linear_combination id _ _ _ _ _ h₁ h₂ - s^3*d*r^6*hu + r^8*s*d*hv

lemma narrow (hd : 0 < d) (hs : 0 < s) (ha : b ≤ a)
    (hv : c^2+c*d+d^2 = D*s^2) (hu : a^2+a*b+b^2 = D*r^2)
    (hj : g*j = r^3) (hg : g*e = d) (hy : j*b = y+s^3*e)
    (he : r*(a*b*(a+b)) = s*(c*d*(c+d))) :
    2*y < s^3*e := by
  have h : D*(r^3*b) + s*d^3 = D*(s^3*d) + r*b^3 := by
    linear_combination he - r*b*hu + s*d*hv
  have hh : 3*b^2 ≤ D*r^2 := by rw [← hu]; nlinarith
  have ht : 2*(r^3*b) < 3*(s^3*d) := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    linarith only [h,Nat.mul_le_mul_right (r*b) hh,show 0 < s*d^3 by positivity]
  rw [← hj,← hg,mul_assoc g j,hy] at ht
  exact Nat.lt_of_mul_lt_mul_left (show g*(2*y) < g*(s^3*e) by linarith only [ht])

/-- An inexpensive test on the coefficients alone. Normalize by w
before looking for unit cubes. Can use any modulus dividing s³. -/
theorem sieve {A B C u v w m : ℕ} (hm : 1 < m) (hdiv : m ∣ s^3)
    (hco : (u*v*w).Coprime m)
    (he : A*u^3+B*v^3+3*s^3*u*v*w = C*w^3) :
    ∃ i j : ℕ, i < m ∧ j < m ∧ i.Coprime m ∧ j.Coprime m ∧
      A*i^3+B*j^3 ≡ C [MOD m] := by
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left] at hco
  obtain ⟨l,_,hl⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco.2 hm
  have hw : w*l ≡ 1 [MOD m] := hl.trans (Nat.mod_eq_of_lt hm).symm
  have hc : l.Coprime m := (Nat.coprime_mul_iff_left.mp
    (show (w*l).Coprime m from hw.gcd_eq.trans (Nat.gcd_one_left m))).2
  have hv (x : ℕ) (h : x.Coprime m) : (x*l%m).Coprime m :=
    (Nat.mod_modEq _ m).gcd_eq.trans (h.mul_left hc).gcd_eq_one
  refine ⟨u*l%m,v*l%m,Nat.mod_lt _ (by omega),Nat.mod_lt _ (by omega),
    hv u hco.1.1,hv v hco.1.2,?_⟩
  have he' : A*u^3+B*v^3 ≡ C*w^3 [MOD m] := by
    rw [← he]
    have hz : 3*s^3*u*v*w ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr
      (by rw [show 3*s^3*u*v*w = s^3*(3*u*v*w) by ring]; exact dvd_mul_of_dvd_left hdiv _)
    simpa only [add_zero] using hz.symm.add_left (A*u^3+B*v^3)
  calc
    _ ≡ A*(u*l)^3+B*(v*l)^3 [MOD m] :=
      (((Nat.mod_modEq _ _).pow 3).mul_left A).add (((Nat.mod_modEq _ _).pow 3).mul_left B)
    _ = (A*u^3+B*v^3)*l^3 := by ring
    _ ≡ C*w^3*l^3 [MOD m] := he'.mul_right _
    _ = C*(w*l)^3 := by ring
    _ ≡ C [MOD m] := by simpa using (hw.pow 3).mul_left C

/-- At the denominator j the two translated sides both vanish
modulo j before subtracting the shift. Thus the coefficient tests
are separate, with specified product of the cube roots. -/
theorem denominator_sieve {A B C u v w : ℕ} (hj : 1 < j)
    (hco : (u*v*w).Coprime j)
    (ha : j*a = A*u^3+s^3*(u*v*w)) (hb : j*b = B*v^3+s^3*(u*v*w))
    (hz : j*(a+b)+s^3*(u*v*w) = C*w^3) :
    ∃ i l : ℕ, i < j ∧ l < j ∧ i.Coprime j ∧ l.Coprime j ∧
      j ∣ A*i^3+C ∧ j ∣ B*l^3+C ∧ C ≡ s^3*i*l [MOD j] := by
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left] at hco
  obtain ⟨m,_,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco.2 hj
  have hw : w*m ≡ 1 [MOD j] := hm.trans (Nat.mod_eq_of_lt hj).symm
  have hc : m.Coprime j := (Nat.coprime_mul_iff_left.mp
    (show (w*m).Coprime j from hw.gcd_eq.trans (Nat.gcd_one_left j))).2
  have hv (x : ℕ) (h : x.Coprime j) : (x*m%j).Coprime j :=
    (Nat.mod_modEq _ j).gcd_eq.trans (h.mul_left hc).gcd_eq_one
  have eq : C*w^3 ≡ s^3*(u*v*w) [MOD j] := by
    rw [← hz]
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right j (a+b))).add_right (s^3*(u*v*w))
  have one (T x q : ℕ) (h : j*q = T*x^3+s^3*(u*v*w)) :
      j ∣ T*(x*m%j)^3+C := by
    have hh : T*x^3+C*w^3 ≡ 0 [MOD j] :=
      (eq.add_left _).trans (Nat.modEq_zero_iff_dvd.mpr ⟨q,h.symm⟩)
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      _ ≡ T*(x*m)^3+C*(w*m)^3 [MOD j] :=
        (((Nat.mod_modEq _ _).pow 3).mul_left T).add
          (by simpa using (hw.symm.pow 3).mul_left C)
      _ = (T*x^3+C*w^3)*m^3 := by ring
      _ ≡ 0 [MOD j] := by simpa using hh.mul_right (m^3)
  refine ⟨u*m%j,v*m%j,Nat.mod_lt _ (by omega),Nat.mod_lt _ (by omega),
    hv u hco.1.1,hv v hco.1.2,one A u a ha,one B v b hb,?_⟩
  calc
    C ≡ C*(w*m)^3 [MOD j] := by simpa using (hw.symm.pow 3).mul_left C
    _ = C*w^3*m^3 := by ring
    _ ≡ s^3*(u*v*w)*m^3 [MOD j] := eq.mul_right _
    _ = s^3*(u*m)*(v*m)*(w*m) := by ring
    _ ≡ s^3*(u*m%j)*(v*m%j) [MOD j] := by
      simpa only [mul_one] using ((((Nat.mod_modEq (u*m) j).symm.mul_left
        (s^3)).mul (Nat.mod_modEq (v*m) j).symm).mul hw)

/-- There is another filter after recovering D. In particular
D has to be a unit square modulo every prime power in g. -/
lemma norm_residue (hd : 0 < d) (cd : c.Coprime d)
    (hv : c^2+c*d+d^2 = D*s^2) (hco : (D*s^2).Coprime d) :
    ∃ i : ℕ, i < d ∧ i.Coprime d ∧ i^2 ≡ D [MOD d] := by
  by_cases hd' : d = 1
  · subst d; exact ⟨0,by decide,by decide,by simp [Nat.ModEq,Nat.mod_one]⟩
  have hs := (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
    (Nat.coprime_mul_iff_left.mp hco).2
  obtain ⟨m,_,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hs (by omega)
  have he : s*m ≡ 1 [MOD d] := hm.trans (Nat.mod_eq_of_lt (by omega)).symm
  have hc : m.Coprime d := (Nat.coprime_mul_iff_left.mp
    (show (s*m).Coprime d from he.gcd_eq.trans (Nat.gcd_one_left d))).2
  refine ⟨c*m%d,Nat.mod_lt _ hd,(Nat.mod_modEq _ d).gcd_eq.trans
    (cd.mul_left hc).gcd_eq_one,?_⟩
  have hh : c^2 ≡ D*s^2 [MOD d] := by
    rw [← hv,show c^2+c*d+d^2 = c^2+(c+d)*d by ring]
    simpa only [add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d (c+d))).symm.add_left (c^2)
  calc
    _ ≡ (c*m)^2 [MOD d] := (Nat.mod_modEq _ _).pow 2
    _ = c^2*m^2 := mul_pow _ _ _
    _ ≡ D*s^2*m^2 [MOD d] := hh.mul_right _
    _ = D*(s*m)^2 := by ring
    _ ≡ D [MOD d] := by simpa using (he.pow 2).mul_left D

/-- A genuine positive point with r = 7, s = 13, g = 7, (u,v,w) = (1,3,1).
Both coefficient tests pass with (i,l) = (1,3). The first pair is
(319,156), but D is not a square modulo 7. -/
theorem obstructed_point :
    (9040:ℕ)*39*29866+13*7^8 = 13^9 ∧
    9040+39*3^3+3*13^3*3 = (29866:ℕ) ∧
    9040+39*3^3 ≡ 29866 [MOD 13] ∧
    (49:ℕ) ∣ 9040+29866 ∧ (49:ℕ) ∣ 39*3^3+29866 ∧
    29866 ≡ 13^3*3 [MOD 49] ∧
    (49:ℕ)*319 = 9040+13^3*3 ∧ (49:ℕ)*156 = 39*3^3+13^3*3 ∧
    (319:ℕ).Coprime 156 ∧ (319:ℕ)^2+319*156+156^2 = 3589*7^2 ∧
    ¬∃ i : ℕ, i^2 ≡ 3589 [MOD 21] := by
  have obs : ∀ i : Fin 7, ¬ i.val^2 ≡ 3589 [MOD 7] := by decide
  have hn : ¬∃ i : ℕ, i^2 ≡ 3589 [MOD 21] := by
    rintro ⟨i,hi⟩
    exact obs ⟨i%7,Nat.mod_lt _ (by decide)⟩
      (((Nat.mod_modEq i 7).pow 2).trans (hi.of_dvd (by decide)))
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,hn⟩

theorem main : H1 → H2 → OMA.R_oeis_a210484_R1_H2_R2.H2 := by
  intro divide exclude a b c d D r s _ hb hba ab hd _ cd _ hr hrs rs _ hu hv hn _ _ _ _ _ _ hgap _ heq
  have rp : 0 < r := by omega
  have sp : 0 < s := by omega
  obtain ⟨g,h,e,gp,hp,ep,gh,ge,co,ce,de⟩ :=
    unitary_split rp hd rs ab cd hu hv heq
  let j := r^2*h
  have hj : g*j = r^3 := by unfold j; rw [← gh]; ring
  have jp : 1 < j := by
    unfold j
    exact lt_of_lt_of_le (by nlinarith : 1 < r^2) (Nat.le_mul_of_pos_right _ hp)
  have ej : e.Coprime j := by
    have er := (Nat.coprime_mul_iff_right.mp ce).1
    exact (er.pow_right 2).mul_right
      (er.of_dvd_right (show h ∣ r by rw [← gh]; exact dvd_mul_left _ _))
  have ht : s^3*e < j*b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=g)
    rwa [mul_left_comm g (s^3),ge,← mul_assoc g j,hj]
  have hh : j*b ≤ j*a := Nat.mul_le_mul_left _ hba
  obtain ⟨x,ha⟩ := Nat.exists_eq_add_of_le (ht.le.trans hh)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le ht.le
  rw [add_comm] at ha hy
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show s*r^8 ≤ s^9 by
    rw [show s^9 = s*s^8 by ring]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrs.le _))
  let z := j*(a+b)+s^3*e
  have hz : 0 < z := by unfold z; positivity
  have hprod : x*y*z = k*e^3 := by
    have h := translate hv hu hj ge ha hy
    change g^3*(x*y*z) + _ + _ = _ at h
    rw [heq,hk] at h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g^3 by positivity)
    rw [show g^3*(k*e^3) = k*d^3 by rw [← ge]; ring]
    linarith only [h]
  obtain ⟨A,B,C,u,v,w,hA,hB,hC,hk',h₁,h₂,h₃,h₄,h₅,h₆,h₇,hx',hy',hz'⟩ :=
    divide a b j x y z e (s^3*e) k (by omega) (by omega) hz ep
      (dvd_mul_left _ _) de ej ab ha hy rfl hprod
  have hxyz : A*u^3+B*v^3+3*s^3*u*v*w = C*w^3 := by
    rw [hx',hy',hz',show 3*s^3*u*v*w = 3*(s^3*e) by rw [← h₇]; ring]
    unfold z
    rw [mul_add]
    omega
  have test₁ := sieve (show 1 < s by omega) (dvd_pow_self s (by decide : 3 ≠ 0))
    (show (u*v*w).Coprime s by rw [h₇]; exact (Nat.coprime_mul_iff_right.mp ce).2) hxyz
  have test₂ := denominator_sieve (s:=s) (A:=A) (B:=B) (C:=C) (a:=a) (b:=b) jp
    (show (u*v*w).Coprime j by rw [h₇]; exact ej)
    (by rw [h₇,hx',ha]) (by rw [h₇,hy',hy]) (by rw [h₇,hz'])
  have bound : 2*B*v^2 < s^3*u*w := by
    have le := narrow hd sp hba hv hu hj ge hy heq
    rw [← hy',← h₇] at le
    exact Nat.lt_of_mul_lt_mul_right (show 2*B*v^2*v < s^3*u*w*v by linarith only [le])
  have mods (p : ℕ) (pr : p.Prime) (pd : p ∣ r*s) : p%3 = 1 := by
    rcases pr.dvd_mul.mp pd with h|h
    · apply norm_prime ab pr
      rw [hu]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _
    · apply norm_prime cd pr
      rw [hv]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _
  have hm : (D*s^2).Coprime d := by
    rw [← hv,show c^2+c*d+d^2 = c^2+(c+d)*d by ring]
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr (cd.pow_left 2)
  have hf := exclude r s g h A B C hr hrs rs mods gh co hA hB hC (by omega) test₁ test₂
    u v w h₁ h₂ h₃ h₄ h₅ h₆ bound (by omega) hxyz
  dsimp only at hf
  rw [h₇,hx',hy',ge] at hf
  apply hf ce a b D ha hy ab hu hn hm (norm_residue hd cd hv hm) (2*c+d)
  linarith only [hv]

lemma recover {n : ℕ} (hd : 0 < d) (hl : 3*d^2 ≤ D*s^2)
    (hc : (D*s^2).Coprime d) (e : n^2+3*d^2 = 4*D*s^2) :
    ∃ c : ℕ, d ≤ c ∧ c.Coprime d ∧ c^2+c*d+d^2 = D*s^2 := by
  have hn : 3*d ≤ n := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (show (3*d)^2 ≤ n^2 by linarith only [e,hl])
  have par (m : ℕ) : m^2 % 4 = m%2 := by
    obtain ⟨k,rfl|rfl⟩ : ∃ k : ℕ, m = 2*k ∨ m = 2*k+1 := ⟨m/2,by omega⟩
    · rw [show (2*k)^2 = 4*(k*k) by ring]; omega
    · rw [show (2*k+1)^2 = 4*(k*k+k)+1 by ring]; omega
  have hp : n%2 = d%2 := by
    rw [show 4*D*s^2 = 4*(D*s^2) by ring] at e
    have := par n
    have := par d
    omega
  let c := (n-d)/2
  have ec : n = 2*c+d := by unfold c; omega
  have hm : c^2+c*d+d^2 = D*s^2 := by
    rw [ec] at e
    linarith only [e]
  have hc' : (c^2).Coprime d := by
    apply (Nat.coprime_add_mul_right_left (c^2) d (c+d)).mp
    rw [show c^2+(c+d)*d = D*s^2 by linarith only [hm]]
    exact hc
  exact ⟨c,by omega,(Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp hc',hm⟩

/-- The square test suffices to recover the second primitive pair.
Here e = uvw, j = r²h and d = ge. -/
theorem lift_point {A B C u v w n : ℕ} (hr : 0 < r) (hrs : r < s) (hd : 0 < d)
    (hj : g*j = r^3) (hg : g*e = d)
    (hprod : A*B*C+s*r^8 = s^9) (hxyz : u*v*w = e)
    (hord : B*v^3 ≤ A*u^3) (he : A*u^3+B*v^3+3*s^3*u*v*w = C*w^3)
    (ha : j*a = A*u^3+s^3*e) (hb : j*b = B*v^3+s^3*e)
    (hu : a^2+a*b+b^2 = D*r^2) (hc : (D*s^2).Coprime d)
    (eq : n^2+3*d^2 = 4*D*s^2) :
    ∃ c : ℕ, d ≤ c ∧ c.Coprime d ∧ c^2+c*d+d^2 = D*s^2 ∧
      r*(a*b*(a+b)) = s*(c*d*(c+d)) := by
  have hd' : d ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r^3 by positivity)
    calc
      _ ≤ s^3*d := Nat.mul_le_mul_right d (Nat.pow_le_pow_left hrs.le _)
      _ = g*(s^3*e) := by rw [← hg]; ring
      _ ≤ g*(j*b) := Nat.mul_le_mul_left _ (by rw [hb]; omega)
      _ = _ := by rw [← mul_assoc,hj]
  have jp : 0 < j := Nat.pos_of_ne_zero (fun je => by
    rw [je,mul_zero] at hj
    exact (show 0 < r^3 by positivity).ne hj)
  have hab : b ≤ a := Nat.le_of_mul_le_mul_left (by rw [ha,hb]; omega : j*b ≤ j*a) jp
  have hl : 3*d^2 ≤ D*s^2 := by
    apply le_trans _ (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hrs.le 2))
    rw [← hu]
    nlinarith [Nat.pow_le_pow_left hd' 2]
  obtain ⟨c,h₁,h₂,h₃⟩ := recover hd hl hc eq
  refine ⟨c,h₁,h₂,h₃,?_⟩
  have hz : j*(a+b)+s^3*e = C*w^3 := by rw [← he,mul_add,ha,hb,← hxyz]; ring
  have h : g^3*(A*u^3*(B*v^3)*(j*(a+b)+s^3*e)) + s*r^8*d^3 = s^9*d^3 := by
    rw [hz,← hprod,← hg,← hxyz]
    ring
  apply Nat.eq_of_mul_eq_mul_left (show 0 < r^8 by positivity)
  linarith only [h,translate h₃ hu hj hg ha hb]

/-- The plane cubics are nonsingular in characteristic zero.
After division by three the equations are the three partial
derivatives. This also rules out singular points at infinity. -/
theorem smooth {K : Type*} [Field K] [CharZero K] {r s A B C : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hp : A*B*C+s*r^8 = s^9) (u v w : K)
    (hx : A*u^2+s^3*v*w = 0) (hy : B*v^2+s^3*u*w = 0)
    (hz : C*w^2 = s^3*u*v) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have ca : (A : K) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have cb : (B : K) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have cc : (C : K) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have cs : (s : K)*r^8 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hs.ne') (pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.ne'))
  have ht : (A : K)*B*C+s*r^8 = (s : K)^9 := by exact_mod_cast hp
  have he : ((A : K)*B*C)*(u*v*w)^2 = (s : K)^9*(u*v*w)^2 := by
    calc
      _ = (A*u^2)*(B*v^2)*(C*w^2) := by ring
      _ = _ := by rw [eq_neg_of_add_eq_zero_left hx,eq_neg_of_add_eq_zero_left hy,hz]; ring
  have hc : (s : K)*r^8*(u*v*w)^2 = 0 := by rw [← ht,add_mul] at he; exact (add_eq_left.mp he.symm)
  have hm : u*v*w = 0 := by simpa only [sq_eq_zero_iff] using (mul_eq_zero.mp hc).resolve_left cs
  rcases mul_eq_zero.mp hm with huv|h
  · have hw : w = 0 := by
      rw [mul_assoc _ u v,huv,mul_zero] at hz
      simpa only [sq_eq_zero_iff] using (mul_eq_zero.mp hz).resolve_left cc
    simp [hw,ca,cb] at hx hy
    exact ⟨hx,hy,hw⟩
  · simp [h,ca,cb] at hx hy
    exact ⟨hx,hy,h⟩

end OMA.R_oeis_a210484_R1_H2_R2_H2_R1
