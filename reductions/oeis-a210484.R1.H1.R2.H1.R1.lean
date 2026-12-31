import OMAReductions.R_oeis_a210484_R1_H1_R2
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a210484_R1_H1_R2_H1_R1

/-!
# A210484: prime power bounds and a divisor search for two square norms

We use the primitive model of @minimumnz and the ordering of
@PythonProgrammer77 (#419985). Write the norm roots r = gu and s = gv
with u,v coprime. An odd prime power in u or v has its square bounded
by four times the opposite radius. For the common part we split the
whole of g into two coprime factors m,n. Their sixth powers divide
the difference and sum of two scaled discriminants.

For fixed r,s this gives a finite divisor search before either pair
of triangle parameters is needed. A divisor of v⁸−u⁸ and a unitary
divisor of g determine a candidate T, the common area root divided by g.
The remaining question is simultaneous representability by two cubics.
-/

open OMA.R_oeis_a210484_R1_H1_R2

/-- Large odd prime powers cannot occur in the three linear factors. -/
def H1 : Prop :=
  ∀ a b r P : ℕ, 0 < b → b ≤ a → a.Coprime b → a^2+a*b+b^2 = r^2 →
    IsPrimePow P → P.Coprime 2 → P ∣ a*b*(a+b) → P^2 < 4*r

/-- The residual search. The two linear combinations of the sixth
powers must give the scaled discriminants, and T² is then fixed. -/
def H2 : Prop :=
  ∀ g u v m n X Y T : ℕ, 0 < g → 0 < u → u < v → u.Coprime v →
    g.Coprime (u*v) → (∀ p : ℕ, p.Prime → p ∣ g*u*v → p%3 = 1) →
    (∀ P : ℕ, IsPrimePow P → P ∣ u → P^2 < 4*(g*v)) →
    (∀ P : ℕ, IsPrimePow P → P ∣ v → P^2 < 4*(g*u)) →
    m*n = g → m.Coprime n → 0 < X → 0 < Y → X*Y+u^8 = v^8 →
    let I := m^6*X
    let J := n^6*Y
    I ≤ J → J < 2*g^3*v^4 → 2*u ∣ J-I → 2*v ∣ J+I →
    0 < T → g.Coprime T → 120*(u*v) ∣ T → 840 ∣ g*T →
    (J+I)^2+27*T^2 = 4*g^6*v^8 →
    let r := g*u
    let s := g*v
    ∀ b d : ℕ, 0 < b → 0 < d → b.Coprime r → d.Coprime s →
      3*b^2 ≤ r^2 → 3*d^2 ≤ s^2 → s^3*d < r^3*b →
      r^2+r*d+d^2 < s^2 → T = u*(b*(r^2-b^2)) → T ≠ v*(d*(s^2-d^2))

variable {a b c d r s u v g P T A B x y : ℕ}

lemma choose_side (hp : IsPrimePow P) (he : P ∣ x*y)
    (h : ∀ p : ℕ, p.Prime → p ∣ P → p ∣ x → ¬p ∣ y) :
    P ∣ x ∨ P ∣ y := by
  obtain ⟨p,k,pr,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hp
  by_cases hx : p ∣ x
  · have hy := h p pr (dvd_pow_self p hk.ne') hx
    exact Or.inl (((pr.coprime_iff_not_dvd.mpr hy).pow_left k).dvd_of_dvd_mul_right he)
  · exact Or.inr (((pr.coprime_iff_not_dvd.mpr hx).pow_left k).dvd_of_dvd_mul_left he)

lemma prime_side (hp : IsPrimePow P) (he : P ∣ x*y) (co : x.Coprime y) :
    P ∣ x ∨ P ∣ y := by
  apply choose_side hp he
  intro p pr _ hx
  exact pr.coprime_iff_not_dvd.mp (co.of_dvd_left hx)

lemma chord (hp : IsPrimePow P) (hc : P.Coprime 2) (hr : P.Coprime r)
    (hy : 0 < y) (pd : P ∣ y) (e : x^2+3*y^2 = 4*r^2) :
    P^2 < 4*r := by
  have hl : x < 2*r := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by nlinarith)
  have pf : (2*r-x)*(2*r+x) = 3*y^2 := by
    zify [hl.le] at e ⊢
    linarith
  have hd : P^2 ∣ (2*r-x)*(2*r+x) := by
    rw [pf]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd pd 2) _
  have pp : IsPrimePow (P^2) := by
    obtain ⟨p,k,pr,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hp
    exact (isPrimePow_nat_iff _).mpr ⟨p,k*2,pr,by positivity,pow_mul _ _ _⟩
  have choose := choose_side pp hd (by
    intro p pr hu ha hb
    have h₁ := dvd_add ha hb
    rw [show 2*r-x+(2*r+x) = 2^2*r by omega] at h₁
    exact pr.coprime_iff_not_dvd.mp
      (((hc.pow_right 2).mul_right hr).of_dvd_left (pr.dvd_of_dvd_pow hu)) h₁)
  rcases choose with h|h
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)

theorem small_power : H1 := by
  intro a b r P hb ha ab h hp hc pd
  have hr := (radii_coprime ab h).of_dvd_left pd
  have co : (a*b).Coprime (a+b) := Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_self_add_right.mpr ab,
      by rw [add_comm]; exact Nat.coprime_self_add_right.mpr ab.symm⟩
  rcases prime_side hp pd co with p|p
  · rcases prime_side hp p ab with q|q
    · exact chord (x:=2*b+a) hp hc hr (by omega) q (by linarith only [h])
    · exact chord (x:=2*a+b) hp hc hr hb q (by linarith only [h])
  · apply chord (x:=a-b) hp hc hr (by omega) p
    zify [ha] at h ⊢
    linarith only [h]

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a210484.R1.H2.R2.lean#L71-L110
-- Credit: @PythonProgrammer77
lemma disc (a b : ℕ) (ha : b ≤ a) : ∃ A : ℕ,
    4*A^2+27*(a*b*(a+b))^2 = 4*(a^2+a*b+b^2)^3 := by
  have ev : 2 ∣ (a-b)*(2*a+b)*(a+2*b) := by
    by_cases h : 2 ∣ a
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ a+2*b) _
    by_cases g : 2 ∣ b
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 2 ∣ 2*a+b) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega : 2 ∣ a-b) _) _
  obtain ⟨A,e⟩ := ev
  refine ⟨A,?_⟩
  rw [show 4*A^2=(2*A)^2 by ring,← e]
  zify [ha]
  ring
lemma common_base {p D A B F r : ℕ} (hp : p.Prime) (pd : p ∣ D)
    (co : D.Coprime F) (h : 4*A^2+27*F^2 = 4*D^3*r^8)
    (ha : A < B) (hd : p ∣ B-A) (hs : p ∣ B+A) : p = 3 := by
  have pa : p ∣ 2*A := by
    apply (Nat.dvd_add_iff_right hd).mpr
    rwa [show B-A+2*A=B+A by omega]
  have pp : p ∣ 4*A^2 := by
    rw [show 4*A^2=(2*A)^2 by ring]
    exact pa.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have d27 : p ∣ 27*F^2 := by
    apply (Nat.dvd_add_iff_right pp).mpr
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pd.trans (dvd_pow_self _ (by decide : 3 ≠ 0))) 4) _
  have nd := hp.coprime_iff_not_dvd.mp (co.of_dvd_left pd)
  have h27 := (hp.dvd_mul.mp d27).resolve_right (fun dv => nd (hp.dvd_of_dvd_pow dv))
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (hp.dvd_of_dvd_pow (show p ∣ 3^3 from h27))).resolve_left hp.ne_one

/-- Partition g without splitting the power of any single prime. -/
lemma allocate (h : g^6 ∣ x*y)
    (sep : ∀ p : ℕ, p.Prime → p ∣ g → p ∣ x → ¬p ∣ y) :
    ∃ m n : ℕ, m*n = g ∧ m.Coprime n ∧ m^6 ∣ x ∧ n^6 ∣ y := by
  obtain ⟨m,n,hm,hn,hg⟩ := Nat.dvd_mul.mp
    ((dvd_pow_self g (by decide : 6 ≠ 0)).trans h)
  have dg : m ∣ g := ⟨n,hg.symm⟩
  have eg : n ∣ g := by rw [← hg]; exact dvd_mul_left _ _
  have c : m.Coprime y := Nat.coprime_of_dvd fun p pr pd =>
    sep p pr (pd.trans dg) (pd.trans hm)
  have d : n.Coprime x := Nat.coprime_of_dvd fun p pr pd q =>
    sep p pr (pd.trans eg) q (pd.trans hn)
  exact ⟨m,n,hg,c.of_dvd_right hn,
    (c.pow_left 6).dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd dg 6).trans h),
    (d.pow_left 6).dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd eg 6).trans h)⟩

lemma scaled (ha : b ≤ a) (h : a^2+a*b+b^2 = (g*u)^2)
    (ht : T = u*(a*b*(a+b))) :
    ∃ A : ℕ, u ∣ A ∧ 4*A^2+27*T^2 = 4*g^6*u^8 := by
  obtain ⟨k,hk⟩ := disc a b ha
  refine ⟨u*k,dvd_mul_right _ _,?_⟩
  rw [h] at hk
  rw [ht]
  linear_combination u^2*hk

/-- The two discriminants are determined by a unitary divisor of g
and an ordinary divisor of v⁸−u⁸. -/
theorem common_filter (hg : 0 < g) (huv : u < v)
    (mod3 : ∀ p : ℕ, p.Prime → p ∣ g → p%3=1)
    (co : g.Coprime T) (tp : 0 < T) (du : u ∣ A) (dv : v ∣ B)
    (ha : 4*A^2+27*T^2 = 4*g^6*u^8) (hb : 4*B^2+27*T^2 = 4*g^6*v^8) :
    ∃ m n X Y : ℕ, m*n = g ∧ m.Coprime n ∧ 0 < X ∧ 0 < Y ∧ X*Y+u^8 = v^8 ∧
      m^6*X ≤ n^6*Y ∧ n^6*Y < 2*g^3*v^4 ∧
      2*u ∣ n^6*Y-m^6*X ∧ 2*v ∣ n^6*Y+m^6*X ∧
      (n^6*Y+m^6*X)^2+27*T^2 = 4*g^6*v^8 := by
  have hl := Nat.pow_lt_pow_left huv (by decide : 8 ≠ 0)
  have ht : A < B := by
    have hh := Nat.mul_lt_mul_of_pos_left hl (show 0 < 4*g^6 by positivity)
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have he : (B-A)*(B+A) = g^6*(v^8-u^8) := by
    zify [ht.le,hl.le] at ha hb ⊢
    linarith only [ha,hb]
  have sep (p : ℕ) (pr : p.Prime) (pd : p ∣ g) (px : p ∣ B-A) (py : p ∣ B+A) : False := by
    have h₁ : 4*A^2+27*T^2 = 4*(g^2)^3*u^8 := by rw [ha]; ring
    have pp := common_base pr (pd.trans (dvd_pow_self g (by decide : 2 ≠ 0)))
      (co.pow_left 2) h₁ ht px py
    have := mod3 p pr pd
    omega
  obtain ⟨m,n,h₁,h₂,⟨X,hX⟩,⟨Y,hY⟩⟩ := allocate
    (show g^6 ∣ (B-A)*(B+A) from ⟨_,he⟩) sep
  have xp : 0 < X := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hX; omega)
  have yp : 0 < Y := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hY; omega)
  have prod : X*Y = v^8-u^8 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g^6 by positivity)
    calc
      g^6*(X*Y) = m^6*X*(n^6*Y) := by rw [← h₁]; ring
      _ = _ := by rw [← hX,← hY,he]
  have hB : B < g^3*v^4 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    linarith only [hb,show 0 < T^2 by positivity]
  refine ⟨m,n,X,Y,h₁,h₂,xp,yp,by omega,by omega,by linarith,?_,?_,?_⟩
  · rw [show n^6*Y-m^6*X = 2*A by omega]
    exact Nat.mul_dvd_mul_left _ du
  · rw [show n^6*Y+m^6*X = 2*B by omega]
    exact Nat.mul_dvd_mul_left _ dv
  · rw [show n^6*Y+m^6*X = 2*B by omega]
    linarith only [hb]

/-- In particular a common prime power P satisfies gP⁶ < 2s⁴,
hence P⁷ < 2s⁴. This applies even for composite g. -/
theorem common_power {m n X Y : ℕ} (hg : 0 < g) (hm : m*n = g)
    (hc : m.Coprime n) (hx : 0 < X) (hy : 0 < Y)
    (h : m^6*X ≤ n^6*Y) (h' : n^6*Y < 2*g^3*v^4)
    (hp : IsPrimePow P) (pd : P ∣ g) :
    g*P^6 < 2*(g*v)^4 ∧ P^7 < 2*(g*v)^4 := by
  have hl : P^6 ≤ n^6*Y := by
    rcases prime_side hp (hm.symm ▸ pd) hc with e|e
    · have mp : 0 < m := Nat.pos_of_dvd_of_pos ⟨n,hm.symm⟩ hg
      exact (Nat.pow_le_pow_left (Nat.le_of_dvd mp e) 6).trans
        ((Nat.le_mul_of_pos_right _ hx).trans h)
    · have np : 0 < n := Nat.pos_of_dvd_of_pos (hm ▸ dvd_mul_left n m) hg
      exact (Nat.pow_le_pow_left (Nat.le_of_dvd np e) 6).trans (Nat.le_mul_of_pos_right _ hy)
  have hh : g*P^6 < 2*(g*v)^4 := by
    linarith only [Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hl h') hg]
  refine ⟨hh,lt_of_le_of_lt ?_ hh⟩
  rw [show P^7=P*P^6 by ring]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hg pd)

lemma cubic (he : a^2+a*b+b^2 = r^2) : a*b*(a+b) = b*(r^2-b^2) := by
  rw [← he,Nat.add_sub_cancel]
  ring

/-- Small-modulus restrictions on the square root of the area.
Primitivity is not needed for these. -/
lemma small_moduli (e : a^2+a*b+b^2 = r^2) :
    120 ∣ a*b*(a+b) ∧ 840 ∣ r*(a*b*(a+b)) := by
  have h (m : ℕ) (hm : 0 < m) (j : ℕ)
      (test : ∀ x y z : Fin m, (x.val^2+x.val*y.val+y.val^2)%m = z.val^2%m →
        m ∣ z.val^j*(x.val*y.val*(x.val+y.val))) :
      m ∣ r^j*(a*b*(a+b)) := by
    have ha := Nat.mod_modEq a m
    have hb := Nat.mod_modEq b m
    have hr := Nat.mod_modEq r m
    have hn := ((ha.pow 2).add (ha.mul hb)).add (hb.pow 2)
    rw [e] at hn
    have hx := test ⟨a%m,Nat.mod_lt _ hm⟩ ⟨b%m,Nat.mod_lt _ hm⟩ ⟨r%m,Nat.mod_lt _ hm⟩
      (hn.trans (hr.pow 2).symm)
    exact Nat.modEq_zero_iff_dvd.mp (((hr.pow j).mul ((ha.mul hb).mul (ha.add hb))).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hx))
  have h₃ : 3 ∣ a*b*(a+b) := by
    have hz : ∀ x y z : Fin 9, (x.val^2+x.val*y.val+y.val^2)%9 = z.val^2%9 →
        3 ∣ x.val ∨ 3 ∣ y.val ∨ 3 ∣ x.val+y.val := by decide
    have ha := Nat.mod_modEq a 9
    have hb := Nat.mod_modEq b 9
    have hn := ((ha.pow 2).add (ha.mul hb)).add (hb.pow 2)
    rw [e] at hn
    have ht : 3 ∣ a%9 ∨ 3 ∣ b%9 ∨ 3 ∣ a%9+b%9 :=
      hz ⟨a%9,by omega⟩ ⟨b%9,by omega⟩ ⟨r%9,by omega⟩
        (hn.trans ((Nat.mod_modEq r 9).pow 2).symm)
    rw [Nat.prime_three.dvd_mul,Nat.prime_three.dvd_mul]
    omega
  have h₅ := h 5 (by decide) 0 (by decide)
  have h₇ := h 7 (by decide) 1 (by decide)
  have h₈ := h 8 (by decide) 0 (by decide)
  simp only [pow_zero,one_mul,pow_one] at h₅ h₇ h₈
  have hf : 120 ∣ a*b*(a+b) := by omega
  exact ⟨hf,(show Nat.Coprime 120 7 by decide).mul_dvd_of_dvd_of_dvd
    (dvd_mul_of_dvd_right hf _) h₇⟩

lemma scaled_multiple {F G : ℕ} (co : u.Coprime v) (hu : T = u*F) (hv : T = v*G)
    (hf : 120 ∣ F) (hg : 120 ∣ G) : 120*(u*v) ∣ T := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  have e : u*m = v*n := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 120)
    rw [mul_left_comm 120 u,mul_left_comm 120 v,← hm,← hn,← hu,← hv]
  have vd : v ∣ m := co.symm.dvd_of_dvd_mul_left (by rw [e]; exact dvd_mul_right _ _)
  rw [hu,hm,mul_left_comm u]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ vd)

theorem main : H1 → H2 → OMA.R_oeis_a210484_R1_H1_R2.H1 := by
  intro small exclude a b c d r s _ _ hb ha ab hd hc cd hrs h₁ h₂ _ _ _ _ _ _ _ hgap _ hrc eq
  have rp : 0 < r := by nlinarith only [hb,ha,h₁]
  obtain ⟨u,v,uv,hr,hs⟩ := Nat.exists_coprime r s
  let g := r.gcd s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s rp
  rw [mul_comm] at hr hs
  change r = g*u at hr
  change s = g*v at hs
  have up : 0 < u := Nat.pos_of_dvd_of_pos ⟨g,hr.trans (mul_comm _ _)⟩ rp
  have huv : u < v := Nat.lt_of_mul_lt_mul_left (show g*u < g*v by omega)
  let F := a*b*(a+b)
  let G := c*d*(c+d)
  let T := u*F
  have he : u*F = v*G := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc g u,← mul_assoc g v,← hr,← hs]
    exact (mul_comm _ _).trans (eq.trans (mul_comm _ _))
  have tp : 0 < T := by
    unfold T F
    have : 0 < a := by omega
    positivity
  have df : v ∣ F := uv.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_right _ _)
  have dg : u ∣ G := uv.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_right _ _)
  have cf : F.Coprime r := radii_coprime ab h₁
  have cg : G.Coprime s := radii_coprime cd h₂
  have gf : g.Coprime F := (cf.of_dvd_right ⟨u,hr⟩).symm
  have gg : g.Coprime G := (cg.of_dvd_right ⟨v,hs⟩).symm
  have gu := gg.of_dvd_right dg
  have gv := gf.of_dvd_right df
  have co : g.Coprime T := gu.mul_right gf
  have mods (p : ℕ) (pr : p.Prime) (pd : p ∣ g*u*v) : p%3 = 1 := by
    rcases pr.dvd_mul.mp pd with h|h
    · exact norm_prime ab pr (by rw [h₁,hr]; exact pow_dvd_pow_of_dvd h _)
    · exact norm_prime cd pr (by rw [h₂,hs]
                                 exact pow_dvd_pow_of_dvd (h.trans (dvd_mul_left _ _)) _)
  have odd {P : ℕ} (pd : P ∣ g*u*v) : P.Coprime 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have := mods 2 Nat.prime_two (h.trans pd)
    omega
  have left (P : ℕ) (hp : IsPrimePow P) (pd : P ∣ u) : P^2 < 4*(g*v) := by
    rw [← hs]
    exact small c d s P hd hc cd h₂ hp
      (odd (pd.trans ((dvd_mul_left u g).trans (dvd_mul_right _ _)))) (pd.trans dg)
  have right (P : ℕ) (hp : IsPrimePow P) (pd : P ∣ v) : P^2 < 4*(g*u) := by
    rw [← hr]
    exact small a b r P hb ha ab h₁ hp (odd (pd.trans (dvd_mul_left _ _))) (pd.trans df)
  obtain ⟨A,du,da⟩ := scaled ha (h₁.trans (congrArg (·^2) hr)) (show T = u*F from rfl)
  obtain ⟨B,dv,db⟩ := scaled hc (h₂.trans (congrArg (·^2) hs)) (show T = v*G from he)
  obtain ⟨m,n,X,Y,mn,cm,hx,hy,prod,hij,hj,dl,dr,ds⟩ :=
    common_filter hg huv (fun p pr h => mods p pr
      (h.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))) co tp du dv da db
  obtain ⟨fa,ta⟩ := small_moduli h₁
  have ft : 840 ∣ g*T := by
    unfold T F
    rw [← mul_assoc,← hr]
    exact ta
  have mult := scaled_multiple uv (show T = u*F from rfl) he fa (small_moduli h₂).1
  have ht := exclude g u v m n X Y T hg up huv uv (gu.mul_right gv) mods left right
    mn cm hx hy prod hij hj dl dr tp co mult ft ds
  dsimp only at ht
  rw [← hr,← hs] at ht
  have br := cf.of_dvd_left (show b ∣ F from dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have dd := cg.of_dvd_left (show d ∣ G from dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  apply ht b d hb hd br dd (by nlinarith only [h₁,ha,hb]) (by nlinarith only [h₂,hc,hd]) hgap
    (by nlinarith only [h₂,hrc,hd]) (by rw [← cubic h₁])
  rw [← cubic h₂]
  exact he

/-- Conversely, an integer root in the ordered range recovers the two
primitive parameters once the discriminant is a square. -/
theorem recover (br : b.Coprime r) (h : 3*b^2 ≤ r^2)
    (hp : 0 < u) (hc : T = u*(b*(r^2-b^2))) {W : ℕ}
    (hs : W^2+27*T^2 = 4*u^2*r^6) :
    ∃ a : ℕ, b ≤ a ∧ a.Coprime b ∧ a^2+a*b+b^2 = r^2 ∧
      T = u*(a*b*(a+b)) := by
  have root : ∃ z : ℕ, z^2+3*b^2 = 4*r^2 := by
    rcases h.eq_or_lt with e|e
    · exact ⟨3*b,by linarith only [e]⟩
    let k := u*(r^2-3*b^2)
    have kp : 0 < k := Nat.mul_pos hp (Nat.sub_pos_of_lt e)
    have eq : W^2 = k^2*(4*r^2-3*b^2) := by
      have h₁ : b^2 ≤ r^2 := by omega
      have h₂ : 3*b^2 ≤ 4*r^2 := by omega
      rw [hc] at hs
      unfold k
      zify [h,h₁,h₂] at hs ⊢
      linarith only [hs]
    have hd : k ∣ W := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_,eq⟩
    obtain ⟨z,hz⟩ := hd
    rw [hz,mul_pow] at eq
    have hz' := Nat.eq_of_mul_eq_mul_left (show 0 < k^2 by positivity) eq
    exact ⟨z,by omega⟩
  obtain ⟨z,hz⟩ := root
  have hn : 3*b ≤ z := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (show (3*b)^2 ≤ z^2 by linarith only [h,hz])
  have par : b%2 = z%2 := by
    have f (i : ℕ) : i^2%4=i%2 := by
      obtain ⟨w,rfl|rfl⟩ : ∃ w : ℕ, i=2*w ∨ i=2*w+1 := ⟨i/2,by omega⟩
      · rw [show (2*w)^2 = 4*(w*w) by ring]; omega
      · rw [show (2*w+1)^2 = 4*(w*w+w)+1 by ring]; omega
    have := f b
    have := f z
    omega
  let a := (z-b)/2
  have ea : z = 2*a+b := by unfold a; omega
  have hu : a^2+a*b+b^2 = r^2 := by rw [ea] at hz; linarith only [hz]
  have co : (a^2).Coprime b := by
    apply (Nat.coprime_add_mul_right_left (a^2) b (a+b)).mp
    rw [show a^2+(a+b)*b = r^2 by linarith only [hu]]
    exact br.symm.pow_left 2
  exact ⟨a,by omega,(Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp co,hu,
    by rw [cubic hu]; exact hc⟩

/-- Each residual solution lifts to equal area roots. The other
square discriminant follows from the product of the two divisors. -/
theorem lift_pair {m n X Y : ℕ} (hu : 0 < u) (huv : u < v)
    (hm : m*n = g) (hxy : X*Y+u^8 = v^8)
    (hij : m^6*X ≤ n^6*Y)
    (ht : (n^6*Y+m^6*X)^2+27*T^2 = 4*g^6*v^8)
    (br : b.Coprime (g*u)) (ds : d.Coprime (g*v))
    (lb : 3*b^2 ≤ (g*u)^2) (ld : 3*d^2 ≤ (g*v)^2)
    (far : (g*u)^2+(g*u)*d+d^2 < (g*v)^2)
    (eb : T = u*(b*((g*u)^2-b^2))) (ed : T = v*(d*((g*v)^2-d^2))) :
    ∃ a c : ℕ, b ≤ a ∧ d ≤ c ∧ a.Coprime b ∧ c.Coprime d ∧
      a^2+a*b+b^2 = (g*u)^2 ∧ c^2+c*d+d^2 = (g*v)^2 ∧ g*u < c ∧
      a*b*(a+b)*(g*u) = c*d*(c+d)*(g*v) := by
  have eq : (m^6*X)*(n^6*Y)+g^6*u^8 = g^6*v^8 := by
    rw [← hxy,← hm]
    ring
  have hb' : (n^6*Y-m^6*X)^2+27*T^2 = 4*u^2*(g*u)^6 := by
    zify [hij] at eq ht ⊢
    linarith only [eq,ht]
  have hd' : (n^6*Y+m^6*X)^2+27*T^2 = 4*v^2*(g*v)^6 := by
    rw [ht]
    ring
  obtain ⟨a,ha,ab,h₁,ta⟩ := recover br lb hu eb hb'
  obtain ⟨c,hc,cd,h₂,tc⟩ := recover ds ld (hu.trans huv) ed hd'
  refine ⟨a,c,ha,hc,ab,cd,h₁,h₂,?_,?_⟩
  · by_contra! he
    linarith only [h₂,far,Nat.pow_le_pow_left he 2,Nat.mul_le_mul_right d he]
  · linarith only [congrArg (fun z => g*z) ta,congrArg (fun z => g*z) tc]

end OMA.R_oeis_a210484_R1_H1_R2_H1_R1
