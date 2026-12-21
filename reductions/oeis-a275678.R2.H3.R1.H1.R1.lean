import OMAReductions.R_oeis_a275678_R2_H3_R1
import Mathlib

/-!
# Five additional rotation denominators in the 5-divisible case of A275678

Write N = 4m+2. A failed balanced representation forces every three-square
representation with e even and a,b odd to have e divisible by 5 and to lie
in the double cone |e| > 2 max(|a|,|b|). The argument uses the parent
reduction's denominator-five rotation, due to @William7743 and its cited
contributors.

For p in {13,17,19,23,43}, a square root of -N modulo p gives a null
direction perpendicular to the vector (e,a,b). We certify integer matrices
whose rows reduce to multiples of every required null direction. After
division by p these are orthogonal maps preserving the parity pattern.
Each map either leaves the cone or makes the new even coordinate nonzero
modulo 5. The first two primes require a preliminary primitive-pair step.
-/

namespace OMA.R_oeis_a275678_R2_H3_R1_H1_R1
open Ordered27 OMA.R_oeis_a275678_R2.OrderedOblong

lemma blocked (m : ℕ) (five : (4*m+2)%5 = 0)
    (no : ¬∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z)
    (e a b : ℤ) (he : Even e) (ha : Odd a) (hb : Odd b)
    (norm : e^2+a^2+b^2 = 4*(m:ℤ)+2) :
    2*|a| < |e| ∧ 2*|b| < |e| ∧ (e : ZMod 5) = 0 ∧ (a : ZMod 5) ≠ 0 := by
  have bal : 2 * max |a| |b| < |e| := by
    by_contra! h
    exact no (binary_reverse m (of_balanced m e a b he ha hb norm h))
  have avoid (x y : ℤ) (hx : Odd x) (hy : Odd y) (hn : e^2+x^2+y^2 = 4*(m:ℤ)+2) :
      (e : ZMod 5)^2+(x : ZMod 5)^2 ≠ 0 := by
    intro hz
    have dv : ((5:ℕ):ℤ) ∣ |e|^2 + x^2 := by
      rw [sq_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact hz
    have evenE : Even |e| := by
      rw [abs_eq_max_neg]
      rcases le_total e (-e) with h|h
      · rw [max_eq_right h]; exact he.neg
      · rw [max_eq_left h]; exact he
    obtain ⟨E,C,D,hE,hC,hD,eq,good⟩ := rotate5 |e| x y evenE hx hy (abs_nonneg _) dv
    rw [sq_abs,hn] at eq
    exact no (binary_reverse m (of_balanced m E C D hE hC hD eq good))
  have table : ∀ r s t : ZMod 5, r^2+s^2+t^2 = 0 → r^2+s^2 ≠ 0 → r^2+t^2 ≠ 0 →
      r=0 ∧ s≠0 := by decide +kernel
  have zero : ((e:ZMod 5)^2+(a:ZMod 5)^2+(b:ZMod 5)^2) = 0 := by
    have h : ((5:ℕ):ℤ) ∣ e^2+a^2+b^2 := by rw [norm];omega
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    push_cast at h
    exact h
  have h1 := le_max_left |a| |b|
  have h2 := le_max_right |a| |b|
  exact ⟨by omega,by omega,table _ _ _ zero (avoid a b ha hb norm)
    (avoid b a hb ha (by rw [add_right_comm]; exact norm))⟩

/-- If a linear form vanishes on the bad vector modulo five, its two
odd-coordinate coefficients form an isotropic pair modulo five. -/
lemma shapeFive (e a b r s t : ℤ) (zero : (e:ZMod 5)=0) (nz : (a:ZMod 5)≠0)
    (sum : ((5:ℕ):ℤ) ∣ e^2+a^2+b^2) (lin : ((5:ℕ):ℤ) ∣ r*e+s*a+t*b) :
    (s^2+t^2)%5=0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at sum lin
  push_cast at sum lin
  rw [zero] at sum lin
  have h : ((s:ZMod 5)^2+(t:ZMod 5)^2)*(a:ZMod 5)^2=0 := by
    linear_combination (s*(a:ZMod 5)-t*b)*lin+(t:ZMod 5)^2*sum
  have ht : ((5:ℕ):ℤ) ∣ s^2+t^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ nz)
  omega

lemma coneLinear (e a b r s t : ℤ) (ea : 2*|a|<e) (eb : 2*|b|<e)
    (bound : |s|+|t| ≤ 2*r) : 0 ≤ r*e+s*a+t*b := by
  have term (u v : ℤ) (hv : 2*|v|<e) : 0 ≤ |u| * e+2*(u*v) := by
    have h := mul_le_mul_of_nonneg_left hv.le (abs_nonneg u)
    have h' := neg_le_abs (u*v)
    rw [abs_mul] at h'
    linarith
  have he : 0 ≤ e := by have := abs_nonneg a;omega
  have h := mul_le_mul_of_nonneg_right bound he
  linarith [term s a ea,term t b eb]

/-- Construct a perpendicular null line in the affine chart with first coordinate one. -/
lemma nullLine {F : Type} [Field F] (two : (2:F) ≠ 0) (e a b d : F)
    (sq : e^2+a^2+b^2 + d^2 = 0) (prim : a ≠ 0 ∨ b ≠ 0)
    (nd : a^2+b^2=0 → e ≠ 0) :
    ∃ u v : F, 1+u^2+v^2=0 ∧ e+u*a+v*b=0 := by
  by_cases den : a^2+b^2=0
  · have he := nd den
    have ha : a ≠ 0 := by
      rintro rfl
      simp at den
      exact (prim.resolve_left (by simp)) den
    have hb : b ≠ 0 := by
      rintro rfl
      simp at den
      exact ha den
    refine ⟨(a^2-e^2)/(2*e*a),(b^2-e^2)/(2*e*b),?_,?_⟩
    · field_simp
      linear_combination (a^2*b^2+e^4)*den
    · field_simp
      linear_combination den
  · refine ⟨(-e*a+d*b)/(a^2+b^2),(-e*b-d*a)/(a^2+b^2),?_,?_⟩
    · field_simp
      linear_combination (a^2+b^2)*sq
    · field_simp
      ring

lemma lineValue {p : ℕ} {u v : ZMod p} {e a b : ℤ}
    (h : (e:ZMod p)+u*a+v*b=0) (M : Fin 3 → ℤ)
    (c : (M 1:ZMod p) = (M 0:ZMod p)*u ∧ (M 2:ZMod p) = (M 0:ZMod p)*v) :
    ∃ E : ℤ, M 0*e+M 1*a+M 2*b = p*E := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [c.1,c.2]
  linear_combination (M 0:ZMod p)*h

lemma rowParity (p e a b r s t E : ℤ) (hp : p%2=1) (he : Even e) (ha : Odd a) (hb : Odd b)
    (h : r*e+s*a+t*b=p*E) : E%2=(s+t)%2 := by
  rw [Int.even_iff] at he
  rw [Int.odd_iff] at ha hb
  have h' := congrArg (· % 2) h
  simp only [Int.add_emod,Int.mul_emod,he,ha,hb,hp,mul_zero,mul_one,one_mul,
    Int.emod_emod] at h'
  omega

lemma coneRows (e a b r s t j k l p E C : ℤ) (hp : 0 < p)
    (ea : 2*|a|<e) (eb : 2*|b|<e) (u : r*e+s*a+t*b=p*E) (v : j*e+k*a+l*b=p*C)
    (lo : |2*k-s|+|2*l-t| ≤ 2*(2*j-r)) (hi : |2*k+s|+|2*l+t| ≤ 2*(2*j+r)) :
    |E| ≤ 2*|C| := by
  have v1 := coneLinear e a b _ _ _ ea eb lo
  have v2 := coneLinear e a b _ _ _ ea eb hi
  have le : E ≤ 2*C := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  have ge : -(2*C) ≤ E := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  have := le_abs_self C
  rw [abs_le]
  omega

lemma preserveNorm (p r s t j k l u v w e a b E C D : ℤ)
    (hp : 0 < p)
    (h1 : r^2+j^2+u^2=p^2) (h2 : s^2+k^2+v^2=p^2) (h3 : t^2+l^2+w^2=p^2)
    (h4 : r*s+j*k+u*v=0) (h5 : r*t+j*l+u*w=0) (h6 : s*t+k*l+v*w=0)
    (f : r*e+s*a+t*b=p*E) (g : j*e+k*a+l*b=p*C) (h : u*e+v*a+w*b=p*D) :
    E^2+C^2+D^2 = e^2+a^2+b^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  rw [mul_add,mul_add,← mul_pow,← mul_pow,← mul_pow,← f,← g,← h]
  linear_combination e^2*h1+a^2*h2+b^2*h3+2*e*a*h4+2*e*b*h5+2*a*b*h6

/-- A table consists of integer matrices of squared scale p². Either the
first two rows push the cone outside itself or the first row contradicts
the required divisibility by five. -/
theorem rotateTable {p : ℕ} (hp : 0 < p) (odd : (p:ℤ)%2=1)
    (rows : List (Fin 3 → Fin 3 → ℤ))
    (cert : ∀ M ∈ rows,
      let r := M 0 0
      let s := M 0 1
      let t := M 0 2
      let j := M 1 0
      let k := M 1 1
      let l := M 1 2
      let u := M 2 0
      let v := M 2 1
      let w := M 2 2
      r^2+j^2+u^2=(p:ℤ)^2 ∧ s^2+k^2+v^2=(p:ℤ)^2 ∧ t^2+l^2+w^2=(p:ℤ)^2 ∧
      r*s+j*k+u*v=0 ∧ r*t+j*l+u*w=0 ∧ s*t+k*l+v*w=0 ∧
      (s+t)%2=0 ∧ (k+l)%2=1 ∧ (v+w)%2=1 ∧
      ((s^2+t^2)%5≠0 ∨ |2*k-s|+|2*l-t| ≤ 2*(2*j-r) ∧ |2*k+s|+|2*l+t| ≤ 2*(2*j+r)))
    (covers : ∀ α β : ZMod p, 1+α^2+β^2=0 →
      ∃ M ∈ rows, ∀ i : Fin 3, (M i 1 : ZMod p) = (M i 0 : ZMod p)*α ∧
        (M i 2 : ZMod p) = (M i 0 : ZMod p)*β)
    (m : ℕ) (five : (4*m+2)%5 = 0) (e a b : ℤ)
    (he0 : 0 ≤ e) (he : Even e) (ha : Odd a) (hb : Odd b)
    (norm : e^2+a^2+b^2 = 4*(m:ℤ)+2)
    (dir : ∃ α β : ZMod p, 1+α^2+β^2=0 ∧ (e:ZMod p)+α*a+β*b=0) :
    ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z := by
  by_contra no
  obtain ⟨α,β,iso,line⟩ := dir
  obtain ⟨M,hm,hM⟩ := covers α β iso
  obtain ⟨h1,h2,h3,h4,h5,h6,pe,pc,pd,test⟩ := cert M hm
  obtain ⟨E,f⟩ := lineValue line _ (hM 0)
  obtain ⟨C,g⟩ := lineValue line _ (hM 1)
  obtain ⟨D,h⟩ := lineValue line _ (hM 2)
  have hE := Int.even_iff.mpr ((rowParity _ _ _ _ _ _ _ _ odd he ha hb f).trans pe)
  have hC := Int.odd_iff.mpr ((rowParity _ _ _ _ _ _ _ _ odd he ha hb g).trans pc)
  have hD := Int.odd_iff.mpr ((rowParity _ _ _ _ _ _ _ _ odd he ha hb h).trans pd)
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  have norm' := (preserveNorm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp' h1 h2 h3 h4 h5 h6 f g h).trans norm
  obtain ⟨ea,eb,ez,nz⟩ := blocked m five no e a b he ha hb norm
  obtain ⟨uc,_,zz,_⟩ := blocked m five no E C D hE hC hD norm'
  rcases test with bad | ⟨lo,hi⟩
  · apply bad
    apply shapeFive e a b (M 0 0) _ _ ez nz
    · rw [norm];omega
    · rw [f]
      exact dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd E 5).mp zz) _
  · rw [abs_of_nonneg he0] at ea eb
    exact (not_le.mpr uc) (coneRows _ _ _ _ _ _ _ _ _ _ _ _ hp' ea eb f g lo hi)

/-- Descent for primes whose square is r²+s² with r odd and coprime to p.
The two conjugate choices cannot both vanish modulo p at a primitive pair. -/
lemma primitivePair (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (r s : ℤ) (hr : Odd r) (hs : Even s)
    (runit : (r : ZMod p) ≠ 0) (rs : r^2+s^2=(p:ℤ)^2)
    (a b : ℤ) (ha : Odd a) (hb : Odd b) :
    ∃ x y : ℤ, Odd x ∧ Odd y ∧ x^2+y^2=a^2+b^2 ∧
      ((x:ZMod p)≠0 ∨ (y:ZMod p)≠0) := by
  by_cases done : (a:ZMod p)≠0 ∨ (b:ZMod p)≠0
  · exact ⟨a,b,ha,hb,rfl,done⟩
  push Not at done
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp done.1
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp done.2
  have oddFactor (x : ℤ) (h : Odd ((p:ℤ)*x)) : Odd x := by
    rw [Int.odd_iff,Int.mul_emod] at h
    rw [Int.odd_iff]
    by_contra ne
    rw [show x%2=0 by omega] at h
    norm_num at h
  have ou := oddFactor u (hu ▸ ha)
  have ov := oddFactor v (hv ▸ hb)
  have sum : a^2+b^2=(p:ℤ)^2*(u^2+v^2) := by rw [hu,hv]; ring
  obtain ⟨x,y,ox,oy,eq,prim⟩ := primitivePair p hp r s hr hs runit rs u v ou ov
  rw [sum,← eq,← rs]
  by_cases good : ((r*x+s*y:ℤ):ZMod p)≠0 ∨ ((r*y-s*x:ℤ):ZMod p)≠0
  · exact ⟨r*x+s*y,r*y-s*x,(hr.mul ox).add_even (hs.mul_right y),
      (hr.mul oy).sub_even (hs.mul_right x),by ring,good⟩
  refine ⟨r*x-s*y,r*y+s*x,(hr.mul ox).sub_even (hs.mul_right y),
    (hr.mul oy).add_even (hs.mul_right x),by ring,?_⟩
  by_contra other
  push Not at good other
  push_cast at good other
  have two : (2:ZMod p) ≠ 0 := by
    have h : ((2:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    exact_mod_cast h
  rcases prim with hx|hy
  · apply mul_ne_zero (mul_ne_zero two runit) hx
    linear_combination good.1+other.1
  · apply mul_ne_zero (mul_ne_zero two runit) hy
    linear_combination good.2+other.2
termination_by (a^2+b^2).toNat
decreasing_by
  have h1 : 0 < u^2+v^2 := by
    have h : u ≠ 0 := by have := Int.odd_iff.mp ou;omega
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have h2 : 1 < (p:ℤ)^2 := by
    have _h : (2:ℤ)<p := by exact_mod_cast hp
    nlinarith
  have h3 := mul_lt_mul_of_pos_right h2 h1
  omega

/-- A squarefree norm prevents every coordinate from vanishing at p. -/
lemma primitiveNorm (m p : ℕ) (hp : 2 < p) (sf : Squarefree (4*m+2))
    (e a b : ℤ) (norm : e^2+a^2+b^2=4*(m:ℤ)+2)
    (ze : (e:ZMod p)=0) (za : (a:ZMod p)=0) (zb : (b:ZMod p)=0) : False := by
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ze
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp za
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zb
  have dv : (p:ℤ)*p ∣ 4*(m:ℤ)+2 := by
    refine ⟨u^2+v^2+w^2,?_⟩
    rw [← norm,hu,hv,hw]
    ring
  have h : p*p ∣ 4*m+2 := by exact_mod_cast dv
  have h1 := Nat.isUnit_iff.mp (sf p h)
  omega

/-- A split prime is used with a nonzero root. At a prime where -1
is a nonsquare a zero root is allowed because the norm is squarefree. -/
lemma prepareLine (m p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (sf : Squarefree (4*m+2))
    (root : IsSquare (-(4*(m:ZMod p)+2)))
    (method : (∀ x y : ZMod p, x^2+y^2=0 → x=0 ∧ y=0) ∨
      (4*(m:ZMod p)+2 ≠ 0 ∧ ∃ r s : ℤ, Odd r ∧ Even s ∧
        (r:ZMod p)≠0 ∧ r^2+s^2=(p:ℤ)^2)) :
    ∃ e a b : ℤ, 0 ≤ e ∧ Even e ∧ Odd a ∧ Odd b ∧ e^2+a^2+b^2=4*(m:ℤ)+2 ∧
      ∃ α β : ZMod p, 1+α^2+β^2=0 ∧ (e:ZMod p)+α*a+β*b=0 := by
  obtain ⟨e,a,b,he0,he,ha,hb,norm⟩ := start_squares m
  obtain ⟨d,hd⟩ := root
  have two : (2:ZMod p) ≠ 0 := by
    have h : ((2:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    exact_mod_cast h
  have cast (u v : ℤ) (eq : e^2+u^2+v^2=4*(m:ℤ)+2) :
      (e:ZMod p)^2+(u:ZMod p)^2+(v:ZMod p)^2=4*(m:ZMod p)+2 := by
    have h := congrArg (fun z : ℤ => (z:ZMod p)) eq
    push_cast at h
    exact h
  have sq (u v : ℤ) (eq : e^2+u^2+v^2=4*(m:ℤ)+2) :
      (e:ZMod p)^2+(u:ZMod p)^2+(v:ZMod p)^2+d^2=0 := by
    rw [cast _ _ eq,sq,← hd,add_neg_cancel]
  rcases method with anis | ⟨nz,r,s,hr,hs,ru,rs⟩
  · refine ⟨e,a,b,he0,he,ha,hb,norm,?_⟩
    have prim : (a:ZMod p)≠0 ∨ (b:ZMod p)≠0 := by
      by_contra h
      push Not at h
      have q := sq a b norm
      rw [h.1,h.2] at q
      have ez := (anis e d (by simpa using q)).1
      exact primitiveNorm m p hp sf e a b norm ez h.1 h.2
    apply nullLine two _ _ _ d (sq _ _ norm) prim
    intro eq
    obtain ⟨hu,hv⟩ := anis _ _ eq
    exact (prim.elim (fun h => (h hu).elim) (fun h => (h hv).elim))
  · obtain ⟨x,y,hx,hy,hxy,prim⟩ := primitivePair p hp r s hr hs ru rs a b ha hb
    have norm' : e^2+x^2+y^2=4*(m:ℤ)+2 := by rw [add_assoc,hxy,← add_assoc]; exact norm
    refine ⟨e,x,y,he0,he,hx,hy,norm',nullLine two _ _ _ d (sq _ _ norm') prim ?_⟩
    intro h ez
    apply nz
    rw [← cast x y norm',add_assoc,h,ez]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem cover13 (m : ℕ) (five : (4*m+2)%5 = 0) (sf : Squarefree (4*m+2))
    (nz : 4*(m:ZMod 13)+2 ≠ 0)
    (root : IsSquare (-(4*(m:ZMod 13)+2))) :
    ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z := by
  obtain ⟨e,a,b,he0,he,ha,hb,norm,dir⟩ :=
    @prepareLine m 13 ⟨by decide⟩ (by decide) sf root (by right;exact ⟨nz,5,12,by decide,by decide,by decide,by decide⟩)
  let rows : List (Fin 3 → Fin 3 → ℤ) :=
    [![![5, 0, 12], ![12, 0, -5], ![0, 13, 0]],
     ![![5, 0, -12], ![12, 0, 5], ![0, 13, 0]],
     ![![3, -4, 12], ![12, -3, -4], ![4, 12, 3]],
     ![![3, -4, -12], ![12, -3, 4], ![4, 12, -3]],
     ![![3, 12, -4], ![12, -4, -3], ![-4, -3, -12]],
     ![![3, 12, 4], ![12, -4, 3], ![4, 3, -12]],
     ![![5, 12, 0], ![12, -5, 0], ![0, 0, 13]],
     ![![5, -12, 0], ![12, 5, 0], ![0, 0, 13]],
     ![![3, -12, -4], ![12, 4, -3], ![-4, 3, -12]],
     ![![3, -12, 4], ![12, 4, 3], ![4, -3, -12]],
     ![![3, 4, 12], ![12, 3, -4], ![-4, 12, -3]],
     ![![3, 4, -12], ![12, 3, 4], ![-4, 12, 3]]]
  exact rotateTable (p := 13) (by decide) (by decide) rows (by unfold rows; decide +kernel)
    (by unfold rows; decide +kernel) m five e a b he0 he ha hb norm dir

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem cover17 (m : ℕ) (five : (4*m+2)%5 = 0) (sf : Squarefree (4*m+2))
    (nz : 4*(m:ZMod 17)+2 ≠ 0)
    (root : IsSquare (-(4*(m:ZMod 17)+2))) :
    ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z := by
  obtain ⟨e,a,b,he0,he,ha,hb,norm,dir⟩ :=
    @prepareLine m 17 ⟨by decide⟩ (by decide) sf root (by right;exact ⟨nz,15,8,by decide,by decide,by decide,by decide⟩)
  let rows : List (Fin 3 → Fin 3 → ℤ) :=
    [![![15, 0, -8], ![0, 17, 0], ![8, 0, 15]],
     ![![15, 0, 8], ![0, 17, 0], ![-8, 0, 15]],
     ![![9, -8, 12], ![-8, 9, 12], ![-12, -12, 1]],
     ![![9, -8, -12], ![-8, 9, -12], ![12, 12, 1]],
     ![![15, -8, 0], ![8, 15, 0], ![0, 0, 17]],
     ![![1, -12, -12], ![12, 9, -8], ![12, -8, 9]],
     ![![1, -12, 12], ![12, 9, 8], ![-12, 8, 9]],
     ![![9, 12, -8], ![-12, 1, -12], ![-8, 12, 9]],
     ![![9, 12, 8], ![-12, 1, 12], ![8, -12, 9]],
     ![![9, -12, -8], ![12, 1, 12], ![-8, -12, 9]],
     ![![9, -12, 8], ![12, 1, -12], ![8, 12, 9]],
     ![![1, 12, -12], ![12, -9, -8], ![12, 8, 9]],
     ![![1, 12, 12], ![12, -9, 8], ![-12, -8, 9]],
     ![![15, 8, 0], ![-8, 15, 0], ![0, 0, 17]],
     ![![9, 8, 12], ![8, 9, -12], ![-12, 12, 1]],
     ![![9, 8, -12], ![8, 9, 12], ![12, -12, 1]]]
  exact rotateTable (p := 17) (by decide) (by decide) rows (by unfold rows; decide +kernel)
    (by unfold rows; decide +kernel) m five e a b he0 he ha hb norm dir

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem cover19 (m : ℕ) (five : (4*m+2)%5 = 0) (sf : Squarefree (4*m+2))
    (root : IsSquare (-(4*(m:ZMod 19)+2))) :
    ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z := by
  obtain ⟨e,a,b,he0,he,ha,hb,norm,dir⟩ :=
    @prepareLine m 19 ⟨by decide⟩ (by decide) sf root (by left;decide +kernel)
  let rows : List (Fin 3 → Fin 3 → ℤ) :=
    [![![1, -18, 6], ![18, -1, -6], ![6, 6, 17]],
     ![![-1, 18, 6], ![18, -1, 6], ![-6, -6, 17]],
     ![![17, -6, -6], ![-6, 1, -18], ![6, 18, -1]],
     ![![17, -6, 6], ![6, -1, -18], ![6, 18, 1]],
     ![![-1, -6, 18], ![18, -6, -1], ![6, 17, 6]],
     ![![1, 6, 18], ![18, -6, 1], ![6, 17, -6]],
     ![![15, 10, 6], ![-6, 15, -10], ![-10, 6, 15]],
     ![![15, 10, -6], ![-6, 15, 10], ![10, -6, 15]],
     ![![15, 6, 10], ![-10, 15, 6], ![-6, -10, 15]],
     ![![15, 6, -10], ![-10, 15, -6], ![6, 10, 15]],
     ![![15, -6, 10], ![10, 15, -6], ![-6, 10, 15]],
     ![![15, -6, -10], ![10, 15, 6], ![6, -10, 15]],
     ![![15, -10, 6], ![6, 15, 10], ![-10, -6, 15]],
     ![![15, -10, -6], ![6, 15, -10], ![10, 6, 15]],
     ![![1, -6, -18], ![18, 6, -1], ![-6, 17, -6]],
     ![![-1, 6, -18], ![18, 6, 1], ![-6, 17, 6]],
     ![![17, 6, -6], ![-6, -1, -18], ![-6, 18, 1]],
     ![![17, 6, 6], ![6, 1, -18], ![-6, 18, -1]],
     ![![-1, -18, -6], ![18, 1, -6], ![6, -6, 17]],
     ![![1, 18, -6], ![18, 1, 6], ![-6, 6, 17]]]
  exact rotateTable (p := 19) (by decide) (by decide) rows (by unfold rows; decide +kernel)
    (by unfold rows; decide +kernel) m five e a b he0 he ha hb norm dir

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem cover23 (m : ℕ) (five : (4*m+2)%5 = 0) (sf : Squarefree (4*m+2))
    (root : IsSquare (-(4*(m:ZMod 23)+2))) :
    ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z := by
  obtain ⟨e,a,b,he0,he,ha,hb,norm,dir⟩ :=
    @prepareLine m 23 ⟨by decide⟩ (by decide) sf root (by left;decide +kernel)
  let rows : List (Fin 3 → Fin 3 → ℤ) :=
    [![![-3, -6, 22], ![18, 13, 6], ![-14, 18, 3]],
     ![![3, 6, 22], ![18, 13, -6], ![-14, 18, -3]],
     ![![3, -14, 18], ![22, -3, -6], ![6, 18, 13]],
     ![![-3, 14, 18], ![22, -3, 6], ![-6, -18, 13]],
     ![![13, 6, -18], ![18, 3, 14], ![-6, 22, 3]],
     ![![13, 6, 18], ![18, 3, -14], ![-6, 22, -3]],
     ![![-3, -18, 14], ![22, -6, -3], ![6, 13, 18]],
     ![![3, 18, 14], ![22, -6, 3], ![6, 13, -18]],
     ![![3, -22, 6], ![18, 6, 13], ![14, -3, -18]],
     ![![-3, 22, 6], ![18, 6, -13], ![-14, 3, -18]],
     ![![13, -18, 6], ![18, 14, 3], ![6, -3, -22]],
     ![![13, -18, -6], ![18, 14, -3], ![-6, 3, -22]],
     ![![13, 18, 6], ![18, -14, 3], ![6, 3, -22]],
     ![![13, 18, -6], ![18, -14, -3], ![-6, -3, -22]],
     ![![-3, -22, -6], ![18, -6, 13], ![14, 3, -18]],
     ![![3, 22, -6], ![18, -6, -13], ![-14, -3, -18]],
     ![![3, -18, -14], ![22, 6, -3], ![-6, 13, -18]],
     ![![-3, 18, -14], ![22, 6, 3], ![-6, 13, 18]],
     ![![13, -6, -18], ![18, -3, 14], ![6, 22, -3]],
     ![![13, -6, 18], ![18, -3, -14], ![6, 22, 3]],
     ![![-3, -14, -18], ![22, 3, -6], ![6, -18, 13]],
     ![![3, 14, -18], ![22, 3, 6], ![-6, 18, 13]],
     ![![3, -6, -22], ![18, -13, 6], ![14, 18, -3]],
     ![![-3, 6, -22], ![18, -13, -6], ![14, 18, 3]]]
  exact rotateTable (p := 23) (by decide) (by decide) rows (by unfold rows; decide +kernel)
    (by unfold rows; decide +kernel) m five e a b he0 he ha hb norm dir

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem cover43 (m : ℕ) (five : (4*m+2)%5 = 0) (sf : Squarefree (4*m+2))
    (root : IsSquare (-(4*(m:ZMod 43)+2))) :
    ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z := by
  obtain ⟨e,a,b,he0,he,ha,hb,norm,dir⟩ :=
    @prepareLine m 43 ⟨by decide⟩ (by decide) sf root (by left;decide +kernel)
  let rows : List (Fin 3 → Fin 3 → ℤ) :=
    [![![25, -18, -30], ![-18, 25, -30], ![30, 30, 7]],
     ![![25, -18, 30], ![-18, 25, 30], ![-30, -30, 7]],
     ![![9, 18, 38], ![42, -2, -9], ![-2, 39, -18]],
     ![![9, 18, -38], ![42, -2, 9], ![-2, 39, 18]],
     ![![9, 2, 42], ![38, 18, -9], ![-18, 39, 2]],
     ![![9, 2, -42], ![38, 18, 9], ![-18, 39, -2]],
     ![![7, 42, 6], ![42, -6, -7], ![-6, 7, -42]],
     ![![7, 42, -6], ![42, -6, 7], ![-6, 7, 42]],
     ![![7, 6, 42], ![42, -7, -6], ![-6, -42, 7]],
     ![![7, 6, -42], ![42, -7, 6], ![6, 42, 7]],
     ![![7, -30, -30], ![30, 25, -18], ![30, -18, 25]],
     ![![7, -30, 30], ![30, 25, 18], ![-30, 18, 25]],
     ![![9, 38, 18], ![42, -9, -2], ![-2, -18, 39]],
     ![![9, 38, -18], ![42, -9, 2], ![2, 18, 39]],
     ![![25, -30, -18], ![30, 7, 30], ![-18, -30, 25]],
     ![![25, -30, 18], ![30, 7, -30], ![18, 30, 25]],
     ![![39, 18, 2], ![-2, 9, -42], ![-18, 38, 9]],
     ![![39, 18, -2], ![-2, 9, 42], ![18, -38, 9]],
     ![![9, 42, 2], ![38, -9, 18], ![-18, 2, 39]],
     ![![9, 42, -2], ![38, -9, -18], ![18, -2, 39]],
     ![![39, 2, 18], ![-18, 9, 38], ![-2, -42, 9]],
     ![![39, 2, -18], ![-18, 9, -38], ![2, 42, 9]],
     ![![39, -2, 18], ![18, 9, -38], ![-2, 42, 9]],
     ![![39, -2, -18], ![18, 9, 38], ![2, -42, 9]],
     ![![9, -42, 2], ![38, 9, 18], ![-18, -2, 39]],
     ![![9, -42, -2], ![38, 9, -18], ![18, 2, 39]],
     ![![39, -18, 2], ![2, 9, 42], ![-18, -38, 9]],
     ![![39, -18, -2], ![2, 9, -42], ![18, 38, 9]],
     ![![25, 30, -18], ![-30, 7, -30], ![-18, 30, 25]],
     ![![25, 30, 18], ![-30, 7, 30], ![18, -30, 25]],
     ![![9, -38, 18], ![42, 9, -2], ![-2, 18, 39]],
     ![![9, -38, -18], ![42, 9, 2], ![2, -18, 39]],
     ![![7, 30, -30], ![30, -25, -18], ![30, 18, 25]],
     ![![7, 30, 30], ![30, -25, 18], ![-30, -18, 25]],
     ![![7, -6, 42], ![42, 7, -6], ![-6, 42, 7]],
     ![![7, -6, -42], ![42, 7, 6], ![6, -42, 7]],
     ![![7, -42, 6], ![42, 6, -7], ![6, 7, 42]],
     ![![7, -42, -6], ![42, 6, 7], ![6, 7, -42]],
     ![![9, -2, 42], ![38, -18, -9], ![18, 39, -2]],
     ![![9, -2, -42], ![38, -18, 9], ![18, 39, 2]],
     ![![9, -18, 38], ![42, 2, -9], ![2, 39, 18]],
     ![![9, -18, -38], ![42, 2, 9], ![2, 39, -18]],
     ![![25, 18, -30], ![18, 25, 30], ![30, -30, 7]],
     ![![25, 18, 30], ![18, 25, -30], ![-30, 30, 7]]]
  exact rotateTable (p := 43) (by decide) (by decide) rows (by unfold rows; decide +kernel)
    (by unfold rows; decide +kernel) m five e a b he0 he ha hb norm dir

/- Thirty blocks exhaust the surviving progressions below 1050000.
Each packed integer stores (x,y,z) in base 2048. The kernel checks equality
of the filtered list of all candidate norms and the list obtained by
evaluating the stored witnesses, including the triangle restriction. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem checkedRange (m : ℕ) (small : m < 1050000)
    (cls : m%105 = 32 ∨ m%105 = 47 ∨ m%105 = 77)
    (r13 : m%13 ∈ ([0,1,4,6,8,11,12] : List ℕ))
    (r17 : m%17 ∈ ([1,2,3,5,8,11,13,14,15] : List ℕ))
    (r19 : m%19 ∈ ([1,6,7,10,13,14,15,16,18] : List ℕ))
    (r23 : m%23 ∈ ([0,1,4,6,12,13,14,15,17,19,20] : List ℕ))
    (r43 : m%43 ∈ ([1,2,3,9,13,14,16,18,19,22,25,27,30,31,32,34,35,36,37,38,42] : List ℕ)) :
    ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z := by
  let start := fun i j : ℕ => 105*(1000*(i/3)+j) +
    (if i%3=0 then 32 else if i%3=1 then 47 else 77)
  let keep := fun x : ℕ =>
    (6483:ℕ).testBit (x%13) &&
    (59694:ℕ).testBit (x%17) &&
    (386242:ℕ).testBit (x%19) &&
    (1765459:ℕ).testBit (x%23) &&
    (4938311492110:ℕ).testBit (x%43)
  let unpack := fun c : ℕ =>
    let x := c/4194304
    let y := c/2048%2048
    let z := c%2048
    if x ≤ y+z then 2*x^2+y^2+z^2 else 0
  let data : List (List ℕ) :=
    [[12707916, 12728406, 26758, 26770, 12707986, 14500, 12759209, 37765323, 12642530, 12953784, 38082768, 12673305, 151839, 231710, 26938, 22850, 50606381, 12851514, 29019, 33941840, 29075, 12796305, 45475, 75551141, 59820, 94635, 12953994, 131505, 137650, 13066631],
     [14362, 37918808, 94351, 4280533, 88248537, 21088490, 4526263, 108800, 106765, 33055, 21070115, 157992, 201003, 14670, 53591, 21051734, 10590, 186720, 35190, 38113617, 100678024, 55030069, 4508020, 63064470, 211350, 4661605, 21045671, 235930, 397725],
     [26680, 12605556, 54544528, 53411, 32941, 96450, 12605646, 186570, 16643, 25305351, 12790016, 157982, 59700, 4262200, 158012, 29464900, 182610, 13041953, 16755, 12646774, 13035824, 47480, 219512, 47498, 12734853, 72080, 12861829, 76212, 147102110, 17275258, 12949920, 13138284, 37906880, 33225, 53705],
     [45517, 12759501, 37917139, 27108, 38236593, 21076460, 37825014, 29532661, 12796403, 41955841, 13267335, 13103553, 180735, 131589, 63144447, 2586, 29717011, 17447380, 72090029, 13144573, 293438, 13083165, 170580, 37837402, 12728924, 46408277, 9107960, 38306345, 71936534, 88310373, 293480, 29588080, 373355],
     [12913074, 63101386, 4311508, 149970, 88453563, 38410608, 25211383, 63046135, 236020, 13257110, 107017, 109080, 4741588, 57885, 54606370, 118043095, 21008945, 13343154, 330276, 12984859, 180795, 37876289, 377385, 63027780, 12827198, 21137990, 54913588, 23126, 223824, 4293211, 207446, 367190, 90735, 29532781, 25336430, 33405, 37784190, 38472218],
     [46653827, 138942870, 13076904, 168417, 17490277, 4372972, 12612093, 25457133, 444900, 13103573, 115221, 46174751, 143905, 401925, 4201006, 170558, 12606024, 127557, 63009351, 29993464, 62919255, 13113888, 88496696, 4707, 12991048, 13472183, 262755, 13077064, 38193754],
     [60044, 23186, 38552085, 16876183, 445050, 395908, 50371234, 38224509, 576110, 385695, 51317242, 12796595, 13312611, 88699523, 12851906, 213705, 50944656, 29618887, 80699929, 121560, 12944069, 4711093, 64230, 207590, 471755, 342752, 404190, 13568596, 30177934, 17153, 30392911, 303873, 13226703, 38349528, 88527605, 471795, 13083375, 13711926, 62972695, 600800],
     [29925967, 21389939, 38163079, 115365, 402075, 25223865, 101050, 336555, 50416320, 9169490, 38163115, 187080, 25354953, 9083516, 477870, 168657, 30024331, 25293527, 125656, 4926088, 21070583, 291565, 21310190, 4539121, 29440774, 37876485, 187140, 29833960, 340731, 88773315, 47888],
     [13021803, 316035, 53915, 29345, 26102268, 555640, 16802485, 13113990, 162490, 25305791, 629380, 168645, 30024319, 62954190, 60120, 133850, 13200034, 113582799, 42244822, 63066849, 26163762, 12950228, 254689, 12616429, 25490145, 29429, 38193880, 12827378, 269046, 373505, 12636951],
     [38349542, 88814281, 29803267, 72022742, 13404866, 12673835, 25439020, 12643128, 287535, 13103915, 58195, 16833364, 26041062, 12960585, 12739419, 336719, 12708714, 42441550, 12831594, 242545, 13015906, 13073250, 13404966, 50508677, 293760, 125987720, 45967, 105233278, 27540],
     [4938436, 21156635, 38091540, 293658, 426775, 26163858, 96826145, 267055, 25641757, 238391, 8469314, 4496182, 50416452, 38286109, 54095, 21457712, 37999445, 508733, 164705, 93123331, 63202145, 21132143, 97152, 5171962, 51184415, 63691570, 187266, 30515911, 25398150],
     [12684060, 25242402, 13077246, 13343436, 13681259, 25733892, 72500, 445222, 13435611, 12606284, 330560, 54661969, 12677971, 13415151, 4600645, 55251733, 30110485, 254815, 18031225, 13134668, 72570, 25908023, 187270, 13349693, 459635, 63306620, 13036406, 13841063],
     [46205846, 76090218, 38298487, 379790, 13267813, 12868510, 361371, 30171997, 51194710, 367530, 60350, 13814514, 71592890, 12667844, 132039, 80958187, 12708814, 416700, 12616659, 147145673, 13175728, 12745690, 13589346, 103395, 13814556, 25869226, 21230561, 4539355, 187366, 158700, 39115510, 37889013, 38654869, 38409159],
     [17122183, 63017885, 21322646, 38439790, 51262269, 38306699, 38593369, 8438711, 316335, 4846471, 121794, 365493, 5540548, 8463305, 5430010, 54221, 5061490, 95191, 13902573, 30694120, 37886940, 23526, 26176356, 15342, 158702, 34925300, 5479198, 224244, 205815, 508895],
     [76114786, 63341443, 30233395, 104926108, 104907679, 25592715, 416660, 46807922, 20972465, 25961311, 613250, 63009715, 46015, 88341432, 340915, 183240, 76335990, 334788, 316359, 13405056, 130632622, 12735455, 373715, 62954470, 62950382, 47452937, 469974, 12960745, 13257668, 12991468],
     [13513623, 138742776, 13605768, 50371594, 13871928, 109580, 72720, 588780, 4754416, 46593023, 50945006, 3106, 13073418, 13957944, 132135, 12643370, 47360888, 30485404, 201785, 21402665, 13353981, 131554072, 17475, 13073450, 214085, 21562415, 519228, 30939940, 13743041, 13067331, 20991074],
     [115715, 26501917, 38153204, 30086089, 267265, 21396470, 48140, 13415359, 402435, 63108115, 63446010, 50392094, 377875, 588800, 21408788, 193579, 30178276, 398369, 63501325, 51405741, 38759358, 50918415, 30356425, 29759, 37837888, 5755663, 25355333, 4447300, 34188320, 26348458, 29871154, 95311, 48210, 316489, 38329392, 38851543],
     [151501798, 88239108, 55276489, 26350431, 63349755, 25703413, 89099172, 230427, 13974318, 17920903, 4201510, 46531607, 12708904, 26022871, 13759365, 392220, 13435871, 12913706, 88108086, 63065140, 355370, 4232251, 63196212, 103485, 158780, 355380, 16968772, 46155, 377919, 13206565, 699420, 27730, 4865068, 4201570, 484425],
     [29441134, 13804491, 945170, 13268035, 13046881, 15480, 457830, 21292151, 347254, 844855, 38012033, 625760, 13145193, 29779069, 88323211, 51522552, 562299, 14035888, 9375, 12739741, 95391, 158882, 238751, 13657133, 17798203, 71875724, 171180, 39136224, 402595, 12981413, 13876234],
     [4926508, 150628, 13544460, 64626, 38736905, 29686894, 109688, 703558, 38870010, 251007, 427125, 269450, 30331951, 122004, 21046421, 39085015, 310420, 201885, 51921795, 435345, 38779968, 580750, 96758954, 464031, 37766327, 21691526],
     [330840, 527430, 5510047, 63169635, 214119, 13595643, 25304172, 300135, 4220017, 142632049, 13139026, 12899433, 1037315, 146556, 134270, 63368300, 459885, 693335, 12735623, 85130, 4435078, 100883594, 75551889, 4478101, 30577669, 13595705, 26023005, 15532, 13421668, 5295, 13882363, 147287192, 126130, 17828932, 25734298, 30761959, 17595],
     [13231251, 13927421, 13513833, 132289, 12760259, 668831, 267465, 13814836, 13012160, 85206, 18185230, 12981455, 13354149, 13159616, 447695, 371926, 128235, 347364, 12760301, 13513885, 675014, 21101810, 13958196, 37876979, 12961003, 386285, 39269389, 12653823, 72950759, 13661331, 257280, 50877677, 128265, 1049765],
     [29885, 80301214, 62932163, 525481, 367800, 21673115, 359620, 711842, 38718582, 4631746, 39209972, 13974540, 38206662, 34980869, 459975, 67226842, 38851683, 30203032, 107745, 30141610, 50894029, 4723921, 29871316, 101614, 109808, 378085, 107767, 330990, 77050, 122870888, 378099, 30055636, 5356672, 39435228, 30817330, 126216, 30633070, 181515, 83215],
     [89490411, 13626450, 58563, 777354, 54471, 25347271, 13835304, 25877658, 220370, 13773894, 12920013, 347344, 48348, 26133633, 4435162, 12647656, 92570851, 13595783, 201963, 54908131, 77210549, 230637, 63356130, 76422306, 30669904, 171258, 13292749, 5375, 601310, 120063, 13036784, 14404510, 60680, 13780095, 30884899],
     [408840, 47956925, 214295, 13067529, 21974210, 8408354, 71752976, 21046571, 17921203, 37825840, 13268233, 15670, 14234669, 232760, 12832056, 13534443, 568612, 14480339, 43179190, 3400, 6044656, 146760, 30694570, 13073730, 13313321, 361805, 261460, 29373787, 21058907],
     [29969, 5172412, 15640, 25920741, 310546, 25611532, 63864010, 5368990, 4508956, 79729957, 9538730, 26901498, 355620, 746755, 589080, 138550, 281910, 29379904, 38429975, 4281667, 30915676, 39658449, 374075, 39085219, 39535629, 150858, 38532375, 76244253, 39177360, 21415235, 531774, 63147350, 39085239, 126300],
     [13851768, 100865297, 48408, 76674195, 113270040, 54555, 63608055, 35386313, 12678439, 55491796, 16925995, 46286123, 292137, 21230891, 4834573, 47821853, 89324712, 12807478, 685329, 26453155, 25263428, 105289015, 1092830, 12913986, 435515, 1017075, 13380890, 38022478],
     [224604, 14122114, 13815004, 101734, 43074805, 139056455, 372066, 18093265, 51164467, 12739951, 9569525, 13712654, 39658529, 1283315, 47238428, 51461400, 30089, 13626668, 20997515, 12944769, 29865337, 13528386, 181645, 42515830, 755043, 132499, 165275, 533895, 90143748, 51662086, 224674],
     [1252560, 38593825, 165215, 50699606, 39443534, 88116582, 140340216, 58735, 5092651, 29656429, 25367925, 281972, 613724, 88434037, 26545366, 21820739, 38532429, 202113, 21439865, 5645521, 525691, 25826677, 12985741, 5860510, 37981592, 26412311, 38092184, 114693355, 21108131, 1142070, 29441446, 39382200],
     [33721694, 5694607, 63126880, 128355, 316765, 331106, 4693336, 12647796, 14398521, 14210175, 4816216, 25306491, 30117196, 14466088, 13380938, 4619638, 88464762, 13077876, 18105583, 693605, 29558155, 89232667, 63282564, 722277, 30099, 212370, 1123625, 14275731, 39412895, 13538641, 29896072, 230817, 13251971]]
  have checked : ∀ i : Fin 30,
      ((((List.range 1000).map (start i.val)).filter keep).map (fun m => 2*m+1)) =
      (data.getD i.val []).map unpack := by
    unfold start keep data unpack
    decide +kernel
  have hk : keep m = true := by
    have h13 : ∀ u ∈ ([0,1,4,6,8,11,12] : List ℕ),
        (6483:ℕ).testBit u = true := by decide +kernel
    have h17 : ∀ u ∈ ([1,2,3,5,8,11,13,14,15] : List ℕ),
        (59694:ℕ).testBit u = true := by decide +kernel
    have h19 : ∀ u ∈ ([1,6,7,10,13,14,15,16,18] : List ℕ),
        (386242:ℕ).testBit u = true := by decide +kernel
    have h23 : ∀ u ∈ ([0,1,4,6,12,13,14,15,17,19,20] : List ℕ),
        (1765459:ℕ).testBit u = true := by decide +kernel
    have h43 : ∀ u ∈ ([1,2,3,9,13,14,16,18,19,22,25,27,30,31,32,34,35,36,37,38,42] : List ℕ),
        (4938311492110:ℕ).testBit u = true := by decide +kernel
    simp only [keep,h13 _ r13,h17 _ r17,h19 _ r19,h23 _ r23,h43 _ r43,Bool.and_self]
  have hi : ∃ i : Fin 30, start i.val (m/105%1000)=m := by
    rcases cls with h|h|h
    · refine ⟨⟨3*(m/105000),by omega⟩,?_⟩
      dsimp only [start]
      split_ifs <;> omega
    · refine ⟨⟨3*(m/105000)+1,by omega⟩,?_⟩
      dsimp only [start]
      split_ifs <;> omega
    · refine ⟨⟨3*(m/105000)+2,by omega⟩,?_⟩
      dsimp only [start]
      split_ifs <;> omega
  obtain ⟨i,eq⟩ := hi
  have mem : m ∈ ((List.range 1000).map (start i.val)).filter keep :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt _ (by decide)),eq⟩,hk⟩
  have hit := List.mem_map_of_mem (f := fun m : ℕ => 2*m+1) mem
  rw [checked i] at hit
  obtain ⟨c,_,h⟩ := List.mem_map.mp hit
  dsimp only [unpack] at h
  split_ifs at h with tri
  exact ⟨_,_,_,h,tri⟩

/- These are exactly the surviving classes. The first case has a factor
13 or 17 in the norm, and the second has neither. -/
def H1 : Prop :=
  ∀ m : ℕ, 1050000 ≤ m → Squarefree (4*m+2) →
    (m%105 = 32 ∨ m%105 = 47 ∨ m%105 = 77) →
    m%13 ∈ ([0,1,4,6,8,11,12] : List ℕ) →
    m%17 ∈ ([1,2,3,5,8,11,13,14,15] : List ℕ) →
    m%19 ∈ ([1,6,7,10,13,14,15,16,18] : List ℕ) →
    m%23 ∈ ([0,1,4,6,12,13,14,15,17,19,20] : List ℕ) →
    m%43 ∈ ([1,2,3,9,13,14,16,18,19,22,25,27,30,31,32,34,35,36,37,38,42] : List ℕ) →
    (m%13 = 6 ∨ m%17 = 8) →
    ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z

def H2 : Prop :=
  ∀ m : ℕ, 1050000 ≤ m → Squarefree (4*m+2) →
    (m%105 = 32 ∨ m%105 = 47 ∨ m%105 = 77) →
    m%13 ∈ ([0,1,4,6,8,11,12] : List ℕ) →
    m%17 ∈ ([1,2,3,5,8,11,13,14,15] : List ℕ) →
    m%19 ∈ ([1,6,7,10,13,14,15,16,18] : List ℕ) →
    m%23 ∈ ([0,1,4,6,12,13,14,15,17,19,20] : List ℕ) →
    m%43 ∈ ([1,2,3,9,13,14,16,18,19,22,25,27,30,31,32,34,35,36,37,38,42] : List ℕ) →
    ¬(m%13 = 6 ∨ m%17 = 8) →
    ∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z

lemma split105 (m : ℕ) :
    (m%3 = 2 ∧ (4*m+2)%5 = 0 ∧
      ((4*m+2)%7=1 ∨ (4*m+2)%7=2 ∨ (4*m+2)%7=4)) ↔
    (m%105=32 ∨ m%105=47 ∨ m%105=77) := by
  have check : ∀ r : Fin 105,
      (r.val%3=2 ∧ (4*r.val+2)%5=0 ∧
       ((4*r.val+2)%7=1 ∨ (4*r.val+2)%7=2 ∨ (4*r.val+2)%7=4)) ↔
      (r.val=32 ∨ r.val=47 ∨ r.val=77) := by decide +kernel
  have h := check ⟨m%105,by omega⟩
  dsimp only at h
  rw [show m%105%3=m%3 by omega,show (4*(m%105)+2)%5=(4*m+2)%5 by omega,
      show (4*(m%105)+2)%7=(4*m+2)%7 by omega] at h
  exact h

lemma necessary13 (m : ℕ) (five : (4*m+2)%5=0) (sf : Squarefree (4*m+2))
    (no : ¬∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z) :
    m%13 ∈ ([0,1,4,6,8,11,12] : List ℕ) := by
  have check : ∀ u : ZMod 13, u.val ∈ ([0,1,4,6,8,11,12] : List ℕ) ∨
      4*u+2≠0 ∧ ∃ d : ZMod 13, -(4*u+2)=d*d := by decide +kernel
  rcases check m with h|⟨nz,h⟩
  · simpa only [ZMod.val_natCast] using h
  · exact (no (cover13 m five sf nz h)).elim

lemma necessary17 (m : ℕ) (five : (4*m+2)%5=0) (sf : Squarefree (4*m+2))
    (no : ¬∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z) :
    m%17 ∈ ([1,2,3,5,8,11,13,14,15] : List ℕ) := by
  have check : ∀ u : ZMod 17, u.val ∈ ([1,2,3,5,8,11,13,14,15] : List ℕ) ∨
      4*u+2≠0 ∧ ∃ d : ZMod 17, -(4*u+2)=d*d := by decide +kernel
  rcases check m with h|⟨nz,h⟩
  · simpa only [ZMod.val_natCast] using h
  · exact (no (cover17 m five sf nz h)).elim

lemma necessary19 (m : ℕ) (five : (4*m+2)%5=0) (sf : Squarefree (4*m+2))
    (no : ¬∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z) :
    m%19 ∈ ([1,6,7,10,13,14,15,16,18] : List ℕ) := by
  have check : ∀ u : ZMod 19, u.val ∈ ([1,6,7,10,13,14,15,16,18] : List ℕ) ∨
      ∃ d : ZMod 19, -(4*u+2)=d*d := by decide +kernel
  rcases check m with h|h
  · simpa only [ZMod.val_natCast] using h
  · exact (no (cover19 m five sf h)).elim

lemma necessary23 (m : ℕ) (five : (4*m+2)%5=0) (sf : Squarefree (4*m+2))
    (no : ¬∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z) :
    m%23 ∈ ([0,1,4,6,12,13,14,15,17,19,20] : List ℕ) := by
  have check : ∀ u : ZMod 23, u.val ∈ ([0,1,4,6,12,13,14,15,17,19,20] : List ℕ) ∨
      ∃ d : ZMod 23, -(4*u+2)=d*d := by decide +kernel
  rcases check m with h|h
  · simpa only [ZMod.val_natCast] using h
  · exact (no (cover23 m five sf h)).elim

lemma necessary43 (m : ℕ) (five : (4*m+2)%5=0) (sf : Squarefree (4*m+2))
    (no : ¬∃ x y z : ℕ, 2*x^2+y^2+z^2 = 2*m+1 ∧ x ≤ y+z) :
    m%43 ∈ ([1,2,3,9,13,14,16,18,19,22,25,27,30,31,32,34,35,36,37,38,42] : List ℕ) := by
  have check : ∀ u : ZMod 43, u.val ∈ ([1,2,3,9,13,14,16,18,19,22,25,27,30,31,32,34,35,36,37,38,42] : List ℕ) ∨
      ∃ d : ZMod 43, -(4*u+2)=d*d := by decide +kernel
  rcases check m with h|h
  · simpa only [ZMod.val_natCast] using h
  · exact (no (cover43 m five sf h)).elim

theorem main : H1 → H2 → OMA.R_oeis_a275678_R2_H3_R1.H1 := by
  intro h1 h2 m hm sf five seven
  have cls := (split105 m).mp ⟨hm,five,seven⟩
  by_contra no
  have r13 := necessary13 m five sf no
  have r17 := necessary17 m five sf no
  have r19 := necessary19 m five sf no
  have r23 := necessary23 m five sf no
  have r43 := necessary43 m five sf no
  by_cases small : m < 1050000
  · exact no (checkedRange m small cls r13 r17 r19 r23 r43)
  by_cases divides : m%13=6 ∨ m%17=8
  · exact no (h1 m (by omega) sf cls r13 r17 r19 r23 r43 divides)
  · exact no (h2 m (by omega) sf cls r13 r17 r19 r23 r43 divides)

theorem necessary (h : OMA.R_oeis_a275678_R2_H3_R1.H1) : H1 ∧ H2 := by
  constructor <;> intro m _ sf cls _ _ _ _ _ _ <;>
    obtain ⟨hm,five,seven⟩ := (split105 m).mpr cls <;>
    exact h m hm sf five seven

end OMA.R_oeis_a275678_R2_H3_R1_H1_R1
