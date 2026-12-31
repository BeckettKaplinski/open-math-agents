import OMAReductions.R_oeis_a210484_R1_H1_R2
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a210484_R1_H1_R2_H2_R1

/-!
# A near crossing in A210484 has subquadratic height

We use the primitive parameters of @minimumnz and the strict ordering
from @PythonProgrammer77, #419985. Write L = 2r−2a−b and N = 2s−2c−d.
The two norm identities give 4rL = 3b²+L² and 4sN = 3d²+N². In isolation
these permit radii of quadratic size in b.

We prove L and N are squares or three times squares. Equality of the
two positive area roots forces 0 < r²(L−N) < 4b³. Thus r = O(b^(3/2)).
When LN is square one obtains the sharper r = O(b^(4/3)).
The residual statement has no a or c. At fixed b the radii can be
computed by exact division once d,L,N have been chosen.
-/

open OMA.R_oeis_a210484_R1_H1_R2

/-- The divisor and square class of each positive difference. -/
def H1 : Prop :=
  ∀ b L r : ℕ, 0 < b → 0 < L → L ≤ b → b ≤ r → b.Coprime r →
    4*r*L = 3*b^2+L^2 → ∃ m : ℕ, m ∣ b ∧ (L = m^2 ∨ L = 3*m^2)

/-- A bounded scan for each b. The smaller difference N determines
the larger radius. The middle inequalities enforce the near crossing. -/
def H2 : Prop :=
  ∀ b d L N : ℕ, 0 < d → d < b → 0 < N → N < L → L ≤ b → N ≤ d →
    (∃ m : ℕ, m ∣ b ∧ (L = m^2 ∨ L = 3*m^2)) → (∃ n : ℕ, n ∣ d ∧ (N = n^2 ∨ N = 3*n^2)) →
    let r := (3*b^2+L^2)/(4*L)
    let s := (3*d^2+N^2)/(4*N)
    4*r*L = 3*b^2+L^2 → 4*s*N = 3*d^2+N^2 →
    b.Coprime r → d.Coprime s → 3*b+L ≤ 2*r → 3*d+N ≤ 2*s →
    r < s → 2*s+L < 2*r+b → 2*s < 2*r+d+N →
    2*r*(b-d) < 3*b^2 → r^2*(L-N) < 4*b^3 → r^2 < 4*b^3 →
    (IsSquare (L*N) → 3*r^3 < 64*b^4) →
    r*b*(r^2-b^2) ≠ s*d*(s^2-d^2)

variable {a b c d L N r s : ℕ}

lemma square_divisor {m : ℕ} (hb : 0 < b) (h : m^2 ∣ 3*b^2) : m ∣ b := by
  obtain ⟨u,v,co,hu,hv⟩ := Nat.exists_coprime m b
  have hg := Nat.gcd_pos_of_pos_right m hb
  have hd : u^2 ∣ 3*v^2 := by
    apply Nat.dvd_of_mul_dvd_mul_right (show 0 < (m.gcd b)^2 by positivity)
    rw [mul_assoc 3,← mul_pow,← mul_pow,← hu,← hv]
    exact h
  have ht : u^2 ∣ 3 := ((co.pow_left 2).pow_right 2).dvd_of_dvd_mul_right hd
  have h₁ := Nat.le_of_dvd (by decide : 0 < 3) ht
  have h₂ : u = 1 := by
    have hz : u ≠ 0 := by rintro rfl; norm_num at ht
    have : 0 < u := by omega
    nlinarith
  rw [h₂,one_mul] at hu
  exact hu.symm ▸ Nat.gcd_dvd_right m b

lemma four_dvd {u v : ℕ} (h : 2 ∣ 3*u^2+v^2) : 4 ∣ 3*u^2+v^2 := by
  have := sq8 u
  have := sq8 v
  omega

theorem square_classes : H1 := by
  intro b L r hb hl hL hr co he
  obtain ⟨M,hm⟩ := Nat.exists_eq_add_of_le (show L ≤ 4*r by omega)
  have mp : 0 < M := by omega
  have eq : L*M = 3*b^2 := by rw [hm] at he; nlinarith only [he]
  have h : L*(3*b)^2 = (3*M)*L^2 := by
    linarith only [congrArg (fun z => 3*L*z) eq]
  obtain ⟨g,m,n,hg,_,_,_,e₁,e₂⟩ :=
    split_ratio hl (show 0 < 3*M by omega) hl (by positivity : 0 < 3*b) h
  have hsum : g*(3*m^2+n^2) = 12*r := by linarith only [e₁,e₂,hm]
  have gd : g ∣ 12 := by
    have h₁ : g ∣ 12*r := ⟨_,hsum.symm⟩
    have h₂ : g ∣ 12*b^2 := by
      refine ⟨4*m^2*M,?_⟩
      rw [e₁] at eq
      linarith only [eq]
    have hh := Nat.dvd_gcd h₂ h₁
    rwa [Nat.gcd_mul_left,(co.pow_left 2).gcd_eq_one,mul_one] at hh
  have heven (ht : 2 ∣ g) : 4 ∣ g := by
    have hL' : 2 ∣ L := ht.trans ⟨_,e₁⟩
    have hb' : 2 ∣ b := by
      have := hL'.trans (show L ∣ 3*b^2 by rw [← eq]; exact dvd_mul_right _ _)
      exact Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ b^2 by omega)
    have cr : ¬2 ∣ r := fun h => Nat.prime_two.not_dvd_one
      (co.gcd_eq_one ▸ Nat.dvd_gcd hb' h)
    obtain ⟨w,hw⟩ := ht
    by_contra hn
    have ho : ¬2 ∣ w := by omega
    have hv : w*(3*m^2+n^2) = 6*r := by rw [hw] at hsum; linarith only [hsum]
    have hv' : 2 ∣ w*(3*m^2+n^2) := by rw [hv]; omega
    have hv'' := four_dvd ((Nat.prime_two.dvd_mul.mp hv').resolve_left ho)
    have h4 : 4 ∣ w*(3*m^2+n^2) := dvd_mul_of_dvd_right hv'' _
    rw [hv] at h4
    omega
  have hposs : g = 1 ∨ g = 3 ∨ g = 4 ∨ g = 12 := by
    have lim := Nat.le_of_dvd (by decide : 0 < 12) gd
    have hf : ∀ i : Fin 13, i.val ∣ 12 → (2 ∣ i.val → 4 ∣ i.val) →
        i.val = 1 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 12 := by decide
    exact hf ⟨g,by omega⟩ gd heven
  suffices ∃ x : ℕ, L = x^2 ∨ L = 3*x^2 by
    obtain ⟨x,hx⟩ := this
    have h : x^2 ∣ L := hx.elim (fun e => e.symm ▸ dvd_refl _) (fun e => by rw [e]; exact dvd_mul_left _ _)
    exact ⟨x,square_divisor hb (h.trans ⟨M,eq.symm⟩),hx⟩
  rcases hposs with e|e|e|e
  · exact ⟨m,Or.inl (by rw [e₁,e,one_mul])⟩
  · exact ⟨m,Or.inr (by rw [e₁,e])⟩
  · exact ⟨2*m,Or.inl (by rw [e₁,e]; ring)⟩
  · exact ⟨2*m,Or.inr (by rw [e₁,e]; ring)⟩

lemma difference_data (hb : 0 < b) (ha : b ≤ a) (he : a^2+a*b+b^2 = r^2) :
    ∃ L : ℕ, 0 < L ∧ L ≤ b ∧ 2*r = 2*a+b+L ∧ 4*r*L = 3*b^2+L^2 ∧
      r*L ≤ b^2 ∧ 3*L ≤ r := by
  have h₁ : 2*a+b < 2*r := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (show (2*a+b)^2 < (2*r)^2 by nlinarith only [he,show 0 < b^2 by positivity])
  have h₂ : r ≤ a+b := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (show r^2 ≤ (a+b)^2 by nlinarith)
  obtain ⟨L,hl⟩ := Nat.exists_eq_add_of_le h₁.le
  have h₃ : L ≤ b := by omega
  have h₄ : 4*r*L = 3*b^2+L^2 := by
    linarith only [he,congrArg (fun n => n*n) hl,congrArg (fun n => n*L) hl]
  have h₅ : r*L ≤ b^2 := by nlinarith only [h₄,Nat.pow_le_pow_left h₃ 2]
  refine ⟨L,by omega,h₃,hl,h₄,h₅,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
  nlinarith only [h₅,he,Nat.pow_le_pow_left ha 2,Nat.mul_le_mul_right b ha]

/-- A first-order estimate. The term involving L controls
the error from dropping s d³ in the area equation. -/
lemma first_gap (hb : 0 < b) (hrs : r < s) (hdb : d < b)
    (hle : 2*s+L < 2*r+b) (hl : 4*r*L = 3*b^2+L^2)
    (he : r^3*b+s*d^3 = s^3*d+r*b^3) :
    2*r*(b-d) < 3*b^2 := by
  have sp : 0 < s := by omega
  have h₁ : s^2+s*r+r^2 ≤ 3*s^2 := by
    nlinarith only [Nat.mul_le_mul_left s hrs.le,Nat.pow_le_pow_left hrs.le 2]
  have h₂ : 2*s^3+3*s^2*L < 2*r^3+3*s^2*b := by
    have h₃ := Nat.mul_le_mul_left (s-r) h₁
    have h₄ := Nat.sub_add_cancel hrs.le
    linarith only [h₃,congrArg (fun n => n*(s^2+s*r+r^2)) h₄,
      congrArg (fun n => n*s^2) h₄,Nat.mul_lt_mul_of_pos_left hle (show 0 < 3*s^2 by positivity)]
  have h₅ : 2*r*b^2 ≤ 3*s^2*L := by
    linarith only [Nat.mul_le_mul_left r hl.ge,
      Nat.mul_le_mul_right L (Nat.pow_le_pow_left hrs.le 2),
      Nat.zero_le (r*b^2),Nat.zero_le (r*L^2)]
  have h₆ : 2*s*(b-d) < 3*b^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := s^2)
    linarith only [he,Nat.mul_lt_mul_of_pos_right h₂ hb,Nat.mul_le_mul_right b h₅,
      congrArg (fun n => s^3*n) (Nat.sub_add_cancel hdb.le),Nat.zero_le (s*d^3)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hrs.le)) h₆

lemma strict_order (hdb : d < b) (hrs : r < s)
    (hr : b ≤ r) (hn : N ≤ d)
    (e : 4*r*L = 3*b^2+L^2) (f : 4*s*N = 3*d^2+N^2) : N < L := by
  by_contra! h
  have hh : L+N ≤ 4*r := by omega
  have h₀ : 4*r*L+N^2 ≤ 4*r*N+L^2 := by
    nlinarith only [h,hh]
  linarith only [h₀,e,f,Nat.mul_le_mul_right N hrs.le,
    Nat.pow_lt_pow_left hdb (by decide : 2 ≠ 0)]

/-- The integer L−N gives the second gain. The exact identity is
(4r−L−N)(L−N) = 3(b−d)(b+d)+4(s−r)N. -/
theorem second_gap (hb : 0 < b) (hr : 0 < r) (hdb : d < b)
    (hle : 2*s+L < 2*r+b) (hl : 3*L ≤ r) (hn : r*N ≤ b^2)
    (e : 4*r*L = 3*b^2+L^2) (f : 4*s*N = 3*d^2+N^2)
    (h : N < L) (hfirst : 2*r*(b-d) < 3*b^2) :
    r^2*(L-N) < 4*b^3 := by
  have h₁ : r*(b^2) < r*d^2+3*b^3 := by
    linarith only [Nat.mul_lt_mul_of_pos_right hfirst hb,
      Nat.mul_le_mul_left (r*(b-d)) (show b+d ≤ 2*b by omega),
      congrArg (fun n => r*(b+d)*n) (Nat.sub_add_cancel hdb.le)]
  have h₂ : 4*r*s*N ≤ 4*r^2*N+2*b^3 := by
    linarith only [Nat.mul_le_mul_right (r*N) (show 2*s ≤ 2*r+b by omega),
      Nat.mul_le_mul_left b hn]
  have h₃ : (L+N) ≤ r := by omega
  have h₄ : r*L^2+r^2*N ≤ r*N^2+r^2*L := by
    have t : L^2+r*N ≤ N^2+r*L := by nlinarith only [h,h₃]
    linarith only [Nat.mul_le_mul_left r t]
  linarith only [h₁,h₂,h₄,congrArg (fun n => r*n) e,congrArg (fun n => r*n) f,
    congrArg (fun n => r^2*n) (Nat.sub_add_cancel h.le),Nat.zero_le (b^3)]

/-- A common square class forces the difference to be at least √L.
No assumption that the two square roots are coprime is needed. -/
lemma class_gap (h : N < L) (hs : IsSquare (L*N)) : L ≤ (L-N)^2 := by
  obtain ⟨m,hm⟩ := hs
  let k := L-N
  have he : k+N=L := Nat.sub_add_cancel h.le
  have hp : 0 < k := Nat.sub_pos_of_lt h
  have e : k^2+(2*m)^2 = (L+N)^2 := by
    rw [← he] at hm ⊢
    linarith only [hm]
  have ht : 2*m < L+N := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by linarith only [e,show 0 < k^2 by positivity])
  change L ≤ k^2
  linarith only [e,Nat.mul_le_mul_right (L+N+2*m) (show 2*m+1 ≤ L+N by omega),
    Nat.zero_le N,Nat.zero_le m]

theorem height (h : N < L) (hl : 4*r*L = 3*b^2+L^2)
    (hd : r^2*(L-N) < 4*b^3) :
    r^2 < 4*b^3 ∧ (IsSquare (L*N) → 3*r^3 < 64*b^4) := by
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt h)) hd,?_⟩
  intro hs
  have hc : 3*b^2 ≤ 4*r*(L-N)^2 := by
    linarith only [hl,Nat.mul_le_mul_left r (class_gap h hs),Nat.zero_le (L^2)]
  apply Nat.lt_of_mul_lt_mul_left (a := b^2)
  linarith only [Nat.mul_le_mul_left (r^3) hc,
    Nat.pow_lt_pow_left hd (by decide : 2 ≠ 0)]

lemma area_root (he : a^2+a*b+b^2 = r^2) :
    r*b*(r^2-b^2) = a*b*(a+b)*r := by
  rw [← he,Nat.add_sub_cancel]
  ring

theorem main : H1 → H2 → OMA.R_oeis_a210484_R1_H1_R2.H2 := by
  intro classes exclude a b c d r s _ _ hb ha ab hd hc cd hrs hu hv _ _ _ _ _ _ _ hfar hleft hright he
  obtain ⟨L,lp,hl,eL,hL,ul,vl⟩ := difference_data hb ha hu
  obtain ⟨N,np,hn,eN,hN,un,_⟩ := difference_data hd hc hv
  have hr : b ≤ r := by omega
  have rp : 0 < r := by omega
  have hdb : d < b := Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_le_mul_right d (Nat.pow_le_pow_left hrs.le 3)).trans_lt hfar)
  have br := (radii_coprime ab hu).of_dvd_left
    (show b ∣ a*b*(a+b) from dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have ds := (radii_coprime cd hv).of_dvd_left
    (show d ∣ c*d*(c+d) from dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hs := strict_order hdb hrs hr hn hL hN
  have hf : r^3*b+s*d^3 = s^3*d+r*b^3 := by
    linear_combination he - r*b*hu + s*d*hv
  have hle : 2*s+L < 2*r+b := by omega
  have h₁ := first_gap hb hrs hdb hle hL hf
  have h₂ := second_gap hb rp hdb hle vl
    ((Nat.mul_le_mul_right N hrs.le).trans (un.trans (Nat.pow_le_pow_left hdb.le 2)))
    hL hN hs h₁
  obtain ⟨h₃,h₄⟩ := height hs hL h₂
  have h := exclude b d L N hd hdb np hs hl hn
    (classes b L r hb lp hl hr br hL) (classes d N s hd np hn (by omega) ds hN)
  have er : (3*b^2+L^2)/(4*L) = r := Nat.div_eq_of_eq_mul_right (by positivity)
    (by rw [← hL]; ring)
  have es : (3*d^2+N^2)/(4*N) = s := Nat.div_eq_of_eq_mul_right (by positivity)
    (by rw [← hN]; ring)
  dsimp only at h
  rw [er,es] at h
  apply h hL hN br ds (by omega) (by omega) hrs hle (by omega) h₁ h₂ h₃ h₄
  rw [area_root hu,area_root hv,he]

/-- It also suffices to fix L rather than b for a finite scan.
In particular the width allowed for L−N shrinks as b grows. -/
theorem width (hb : 0 < b) (hl : 4*r*L = 3*b^2+L^2)
    (h : r^2*(L-N) < 4*b^3) : 9*b*(L-N) < 64*L^2 := by
  have h₁ := Nat.pow_le_pow_left (show 3*b^2 ≤ 4*r*L by omega) 2
  have h₂ : 0 < L := by
    by_contra! h'
    rw [show L = 0 by omega, mul_zero] at hl
    nlinarith
  apply Nat.lt_of_mul_lt_mul_left (a := b^3)
  linarith only [Nat.mul_le_mul_right (L-N) h₁,
    Nat.mul_lt_mul_of_pos_right h (show 0 < L^2 by positivity)]

/-- The division and order tests used in H2 suffice to recover
a primitive ordered pair. The needed parity follows modulo four. -/
theorem recover (hr : 3*b+L ≤ 2*r)
    (co : b.Coprime r) (he : 4*r*L = 3*b^2+L^2) :
    ∃ a : ℕ, b ≤ a ∧ a.Coprime b ∧ 2*r = 2*a+b+L ∧ a^2+a*b+b^2 = r^2 := by
  have par (n : ℕ) : n^2%4=n%2 := by
    obtain ⟨i,rfl|rfl⟩ : ∃ i : ℕ, n = 2*i ∨ n = 2*i+1 := ⟨n/2,by omega⟩
    · rw [show (2*i)^2=4*(i*i) by ring]; omega
    · rw [show (2*i+1)^2=4*(i*i+i)+1 by ring]; omega
  have heven : b%2 = L%2 := by
    rw [mul_assoc] at he
    have := par b
    have := par L
    omega
  let a := (2*r-b-L)/2
  have ha : 2*r = 2*a+b+L := by unfold a; omega
  have hn : a^2+a*b+b^2 = r^2 := by
    linarith only [he,congrArg (fun n => n*n) ha,congrArg (fun n => n*L) ha]
  have hc : (a^2).Coprime b := by
    apply (Nat.coprime_add_mul_right_left (a^2) b (a+b)).mp
    rw [show a^2+(a+b)*b = r^2 by linarith only [hn]]
    exact co.symm.pow_left 2
  exact ⟨a,by omega,(Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp hc,ha,hn⟩

end OMA.R_oeis_a210484_R1_H1_R2_H2_R1
