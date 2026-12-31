import OMAReductions.R_oeis_a210484_R1_H2_R2
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a210484_R1_H2_R2_H1_R1

/-!
# Cubic descent in the integral ratio case of A210484

The area parameters and the integral ratio case come from @minimumnz
and @PythonProgrammer77 (the two ancestor reductions). Put t = s³d.
Evaluating the cubic with roots a,b,−a−b at t produces three positive
gaps whose product is (s⁹−s)d³. Their factors supported on d can be
separated even when the gaps themselves are not pairwise coprime.

For each fixed s this leaves finitely many plane cubics of Hesse form,
with a square condition on each. The coefficient test uses unit cubes modulo s before any point search.
The point coordinates u,v,w need not
be bounded. The lemma lift_point also proves the reverse construction.
-/

/-- A general descent for translated cubics. -/
def H1 : Prop :=
  ∀ x y z d t k : ℕ, 0 < x → 0 < y → 0 < z → 0 < d → d ∣ t →
    x+y+3*t = z → (x+t).Coprime (y+t) → x*y*z = k*d^3 →
    ∃ A B C u v w : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A*B*C = k ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ u.Coprime v ∧ u.Coprime w ∧ v.Coprime w ∧
      u*v*w = d ∧ A*u^3 = x ∧ B*v^3 = y ∧ C*w^3 = z

/-- Exclude primitive positive points on the following finite list
for each s, subject to the nonsquare norm and a square test. -/
def H2 : Prop :=
  ∀ s A B C u v w : ℕ, 7 ≤ s → 0 < A → 0 < B → 0 < C → A*B*C+s = s^9 →
    (∃ i j : ℕ, i < s ∧ j < s ∧ i.Coprime s ∧ j.Coprime s ∧
      A*i^3+B*j^3 ≡ C [MOD s]) →
    0 < u → 0 < v → 0 < w → u.Coprime v → u.Coprime w → v.Coprime w →
    2*B*v^2 < s^3*u*w → B*v^3 ≤ A*u^3 → A*u^3+B*v^3+3*s^3*u*v*w = C*w^3 →
    let d := u*v*w
    let a := A*u^3+s^3*d
    let b := B*v^3+s^3*d
    let D := a^2+a*b+b^2
    a.Coprime b → (D*s^2).Coprime d → ¬IsSquare D →
    ∀ n : ℕ, n^2+3*d^2 ≠ 4*D*s^2

variable {a b c d t x y z D s k : ℕ}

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
  intro x y z d t k hx hy hz hd ht he hc hp
  let a := x+t
  let b := y+t
  have ha : (a*b).Coprime (a+b) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.coprime_self_add_right.mpr hc,
      by rw [add_comm]; exact Nat.coprime_self_add_right.mpr hc.symm⟩
  have hab : d ∣ a*b*(a+b) := by
    have e : a*b*(a+b) = x*y*z+t*(x^2+x*y+y^2+3*t*(x+y)+2*t^2) := by
      unfold a b
      rw [← he]
      ring
    rw [e,hp]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self d (by decide : 3 ≠ 0)) _)
      (dvd_mul_of_dvd_left ht _)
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
    rw [show z = a+b+t by unfold a b; omega]
    exact (shift (h.trans ht)).mpr co
  obtain ⟨A,hA,h₁⟩ := extract du hx ((shift (du.trans ht)).mp hu)
    (hz' du (ha'.1.of_dvd_left eu)) hp
  obtain ⟨B,hB,h₂⟩ := extract dv hy ((shift (dv.trans ht)).mp hv)
    (hz' dv (ha'.2.of_dvd_left ev)) (by rw [mul_comm y x]; exact hp : y*x*z = k*d^3)
  obtain ⟨h₁',h₂'⟩ := Nat.coprime_mul_iff_right.mp hw
  obtain ⟨C,hC,h₃⟩ := extract dw hz ((shift (dw.trans ht)).mp h₁')
    ((shift (dw.trans ht)).mp h₂') (by rw [mul_assoc,mul_comm z]; exact hp : z*x*y = k*d^3)
  refine ⟨A,B,C,u,v,w,hA,hB,hC,?_,Nat.gcd_pos_of_pos_left _ hd,
    Nat.gcd_pos_of_pos_left _ hd,Nat.gcd_pos_of_pos_left _ hd,hu.of_dvd_right ev,
    (h₁'.of_dvd_right eu).symm,(h₂'.of_dvd_right ev).symm,ed,h₁,h₂,h₃⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < d^3 by positivity)
  calc
    A*B*C*d^3 = A*u^3*(B*v^3)*(C*w^3) := by rw [← ed]; ring
    _ = _ := by rw [h₁,h₂,h₃,hp]

lemma translate (hv : c^2+c*d+d^2 = D*s^2)
    (hu : a^2+a*b+b^2 = D) (ha : a = x+s^3*d) (hb : b = y+s^3*d) :
    x*y*(a+b+s^3*d) + s*(c*d*(c+d)) + s*d^3 =
      s^9*d^3 + a*b*(a+b) := by
  rw [ha,hb] at hu ⊢
  linear_combination s*d*hv - s^3*d*hu

/-- Complete the square for the second norm in the reverse direction.
The height bound makes c at least d, and parity is forced mod 4. -/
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

/-- A point surviving the square test recovers a coprime second
pair and the required equality of cubic factors. -/
theorem lift_point {A B C u v w n : ℕ} (hs : 1 < s) (hd : 0 < d)
    (hprod : A*B*C+s = s^9) (hxyz : u*v*w = d)
    (hord : B*v^3 ≤ A*u^3) (he : A*u^3+B*v^3+3*s^3*u*v*w = C*w^3)
    (ha : a = A*u^3+s^3*d) (hb : b = B*v^3+s^3*d)
    (hu : a^2+a*b+b^2 = D) (hc : (D*s^2).Coprime d)
    (eq : n^2+3*d^2 = 4*D*s^2) :
    ∃ c : ℕ, d ≤ c ∧ c.Coprime d ∧ c^2+c*d+d^2 = D*s^2 ∧
      a*b*(a+b) = s*(c*d*(c+d)) := by
  have hd' : d ≤ b := (Nat.le_mul_of_pos_left d (show 0 < s^3 by positivity)).trans
    (by rw [hb]; omega)
  have hab : b ≤ a := by omega
  have hl : 3*d^2 ≤ D*s^2 := by
    apply le_trans _ (Nat.le_mul_of_pos_right D (show 0 < s^2 by positivity))
    rw [← hu]
    nlinarith [Nat.pow_le_pow_left hd' 2]
  obtain ⟨c,h₁,h₂,h₃⟩ := recover hd hl hc eq
  refine ⟨c,h₁,h₂,h₃,?_⟩
  have hz : a+b+s^3*d = C*w^3 := by rw [← he,ha,hb,← hxyz]; ring
  have h : A*u^3*(B*v^3)*(a+b+s^3*d) + s*d^3 = s^9*d^3 := by
    rw [hz,← hprod,← hxyz]
    ring
  linarith only [h,translate h₃ hu ha hb]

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

lemma narrow (hd : 0 < d) (hs : 1 < s) (ha : b ≤ a)
    (hv : c^2+c*d+d^2 = D*s^2) (hu : a^2+a*b+b^2 = D)
    (hy : b = y+s^3*d) (he : a*b*(a+b) = s*(c*d*(c+d))) :
    2*y < s^3*d := by
  have h : D*y+s*d^3 = b^3 := by
    rw [hy] at hu he ⊢
    linear_combination he - (y+s^3*d)*hu + s*d*hv
  have hh : 3*b^2 ≤ D := by rw [← hu]; nlinarith
  have hl := Nat.mul_le_mul_right y hh
  have hp : 0 < s*d^3 := by positivity
  have : 3*y < b := by
    exact Nat.lt_of_mul_lt_mul_left (show b^2*(3*y) < b^2*b by linarith only [hl,h,hp])
  omega

theorem main : H1 → H2 → OMA.R_oeis_a210484_R1_H2_R2.H1 := by
  intro divide exclude a b c d D s p hb hba ab hd _ cd _ hs hu hv hn pr hp pd ps _ hgap _ heq
  obtain ⟨x,ha⟩ := Nat.exists_eq_add_of_le (hgap.le.trans hba)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hgap.le
  rw [add_comm] at ha hy
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
    (show s ≤ s^9 from Nat.le_self_pow (by decide : 9 ≠ 0) s)
  let z := a+b+s^3*d
  have hp : x*y*z = k*d^3 := by
    have h := translate hv hu ha hy
    change x*y*z + _ + _ = _ at h
    rw [heq,hk] at h
    linarith only [h]
  have hc : (x+s^3*d).Coprime (y+s^3*d) := by rwa [← ha,← hy]
  obtain ⟨A,B,C,u,v,w,hA,hB,hC,hk',h₁,h₂,h₃,h₄,h₅,h₆,h₇,hx',hy',hz'⟩ :=
    divide x y z d (s^3*d) k (by omega) (by omega) (by unfold z; omega) hd
      (dvd_mul_left _ _) (by unfold z; omega) hc hp
  have hm : (D*s^2).Coprime d := by
    rw [← hv,show c^2+c*d+d^2 = c^2+(c+d)*d by ring]
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr (cd.pow_left 2)
  have hxyz : A*u^3+B*v^3+3*s^3*u*v*w = C*w^3 := by
    rw [hx',hy',hz',show 3*s^3*u*v*w = 3*(s^3*d) by rw [← h₇]; ring]
    unfold z
    omega
  have hco : (u*v*w).Coprime s := by
    rw [h₇]
    exact ((Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
      (Nat.coprime_mul_iff_left.mp hm).2).symm
  have test := sieve hs (dvd_pow_self s (by decide : 3 ≠ 0)) hco hxyz
  have bound : 2*B*v^2 < s^3*u*w := by
    have le := narrow hd hs hba hv hu hy heq
    rw [← hy',← h₇] at le
    exact Nat.lt_of_mul_lt_mul_right (show 2*B*v^2*v < s^3*u*w*v by linarith only [le])
  have h7 : 7 ≤ s := by
    have h₁ : p.Coprime D := by
      rw [← hu]
      exact (OMA.R_oeis_a210484_R1_H2_R2.coprime_norm ab).of_dvd_left pd
    have h₂ := pr.dvd_of_dvd_pow (h₁.dvd_of_dvd_mul_left
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans ps))
    have h₃ : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pr
    have := pr.two_le
    have := Nat.le_of_dvd (show 0 < s by omega) h₂
    omega
  have hfinal := exclude s A B C u v w h7 hA hB hC (by omega) test h₁ h₂ h₃ h₄ h₅ h₆ bound
    (by omega) hxyz
  dsimp only at hfinal
  rw [h₇,hx',hy',← ha,← hy,hu] at hfinal
  apply hfinal ab hm hn (2*c+d)
  linarith only [hv]

/-- The plane cubics are nonsingular in characteristic zero.
After division by three the equations are the three partial
derivatives. This also rules out singular points at infinity. -/
theorem smooth {K : Type*} [Field K] [CharZero K] {s A B C : ℕ}
    (hs : 0 < s) (hp : A*B*C+s = s^9) (u v w : K)
    (hx : A*u^2+s^3*v*w = 0) (hy : B*v^2+s^3*u*w = 0)
    (hz : C*w^2 = s^3*u*v) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have ca : (A : K) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have cb : (B : K) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have cc : (C : K) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have cs : (s : K) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have ht : (A : K)*B*C+s = (s : K)^9 := by exact_mod_cast hp
  have he : ((A : K)*B*C)*(u*v*w)^2 = (s : K)^9*(u*v*w)^2 := by
    calc
      _ = (A*u^2)*(B*v^2)*(C*w^2) := by ring
      _ = _ := by rw [eq_neg_of_add_eq_zero_left hx,eq_neg_of_add_eq_zero_left hy,hz]; ring
  have hc : (s : K)*(u*v*w)^2 = 0 := by rw [← ht,add_mul] at he; exact (add_eq_left.mp he.symm)
  have hm : u*v*w = 0 := by simpa only [sq_eq_zero_iff] using (mul_eq_zero.mp hc).resolve_left cs
  rcases mul_eq_zero.mp hm with huv|h
  · have hw : w = 0 := by
      rw [mul_assoc _ u v,huv,mul_zero] at hz
      simpa only [sq_eq_zero_iff] using (mul_eq_zero.mp hz).resolve_left cc
    simp [hw,ca,cb] at hx hy
    exact ⟨hx,hy,hw⟩
  · simp [h,ca,cb] at hx hy
    exact ⟨hx,hy,h⟩

end OMA.R_oeis_a210484_R1_H2_R2_H1_R1
