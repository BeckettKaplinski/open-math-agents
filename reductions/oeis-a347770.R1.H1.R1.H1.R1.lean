import OMAReductions.R_oeis_a347770_R1_H1_R1

-- Reduction oeis-a347770.R1.H1.R1.H1.R1 of step oeis-a347770.R1.H1.R1.H1
-- Credit: @para1lel
-- Source: https://oeis.org/A347770, parent reduction by @tylerdegroff.
-- The Jacobi argument for a primitive norm is shared with my reduction
-- of the coprime sibling, https://github.com/lefttosolve2/open-math-agents/pull/332075.
-- Compare the coprime shape in P. Hagis, Jr., Math. Comp. 24 (1970),
-- Lower Bounds for Relatively Prime Amicable Numbers of Opposite Parity, Prop. 2.

/-!
Write the pair as x² and 2^a r² with r odd. Set D = 2^(a+1)-1,
R = σ(r²), so that DR = x² + 2^a r². The useful norm identity is
  D (2R - r²) = r² + 2x².
For both parities of a, remove G = gcd(r,x) from the norm and extract
two gcds from D. This gives D = z² u v with u dividing the primitive
norm and v dividing both G and 2R-r². Thus v divides R as well.
For a ≥ 2 the residue of D forces v to be 5 or 7 modulo 8.
When a = 1 the full gcd G divides R. Neither square can be a prime power.
Only the odd root r and, in H2, the binary exponent remain to be tested.
-/

namespace OMA.R_oeis_a347770_R1_H1_R1_H1_R1

def H1 : Prop := ∀ r : ℕ, Odd r →
    let R := ArithmeticFunction.sigma 1 (r^2)
    let X := 3*R-2*r^2
    R%8 = 1 → IsSquare X → ¬IsPrimePow X → ¬IsPrimePow (r^2) →
    (∃ v : ℕ, 1 < v ∧ v ∣ r ∧ v ∣ R ∧ v^2 ∣ X) →
    ArithmeticFunction.sigma 1 X ≠ 3*R

def H2 : Prop := ∀ a r : ℕ, 2 ≤ a → Odd r →
    let R := ArithmeticFunction.sigma 1 (r^2)
    let D := 2^(a+1)-1
    let X := D*R-2^a*r^2
    R%8 = (if a=2 then 3 else 7) → IsSquare X → ¬IsPrimePow X → ¬IsPrimePow (r^2) →
    (∃ v : ℕ, v ∣ D ∧ v ∣ r ∧ v ∣ R ∧ v^2 ∣ X ∧ (v%8 = 5 ∨ v%8 = 7)) →
    ArithmeticFunction.sigma 1 X ≠ D*R

open ArithmeticFunction Finset

section

/-- Every odd divisor of a primitive value x²+2y² lies in the two allowed
residue classes. The Jacobi symbol works directly for composite d. -/
private lemma normClass {x y d : ℕ} (hc : (x^2).Coprime (2*y^2))
    (hd : d ∣ x^2+2*y^2) (ho : Odd d) : d%8 = 1 ∨ d%8 = 3 := by
  have hx : x ∣ x^2 := dvd_pow_self x (by decide : (2:ℕ) ≠ 0)
  have hy : y ∣ 2*y^2 := dvd_mul_of_dvd_right (dvd_pow_self y (by decide : (2:ℕ) ≠ 0)) _
  have cx : x.Coprime d := (Nat.coprime_self_add_right.mpr hc).of_dvd hx hd
  have cy : y.Coprime d := (Nat.coprime_add_self_right.mpr hc.symm).of_dvd hy hd
  have hm : (-2:ℤ)*(y:ℤ)^2 ≡ (x:ℤ)^2 [ZMOD (d:ℤ)] := by
    rw [Int.modEq_iff_dvd, show (x:ℤ)^2 - (-2)*(y:ℤ)^2 = (x:ℤ)^2 + 2*(y:ℤ)^2 by ring]
    exact_mod_cast hd
  have hj := jacobiSym.mod_left' hm
  rw [jacobiSym.mul_left,
    jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact cy),
    jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact cx),
    mul_one, jacobiSym.at_neg_two ho, ZMod.χ₈'_nat_eq_if_mod_eight] at hj
  split_ifs at hj <;> omega

/-- Extract the part of D shared with both G and C.
Cancel first gcd(D,G), then the gcd of that factor with the remaining
part of D. The residual u must divide the primitive norm W. -/
private lemma cut {D C G W : ℕ} (hD : 0 < D) (h : D*C = G^2*W) :
    ∃ z u v : ℕ, D = z^2*u*v ∧ u ∣ W ∧ v ∣ G ∧ v ∣ C := by
  let f := D.gcd G
  have hf : 0 < f := Nat.gcd_pos_of_pos_left G hD
  obtain ⟨A,B,hAB,hA,hB⟩ := Nat.exists_coprime D G
  change D = A*f at hA
  change G = B*f at hB
  have he : A*C = f*(B^2*W) := by
    apply Nat.mul_left_cancel hf
    calc
      f*(A*C) = D*C := by rw [hA]; ring
      _ = G^2*W := h
      _ = _ := by rw [hB]; ring
  let z := A.gcd f
  have hz : 0 < z := Nat.gcd_pos_of_pos_right A hf
  obtain ⟨u,v,huv,hu,hv⟩ := Nat.exists_coprime A f
  change A = u*z at hu
  change f = v*z at hv
  have he' : u*C = v*(B^2*W) := by
    apply Nat.mul_left_cancel hz
    calc
      z*(u*C) = A*C := by rw [hu]; ring
      _ = f*(B^2*W) := he
      _ = _ := by rw [hv]; ring
  have hub : u.Coprime B := hAB.of_dvd_left ⟨z, hu⟩
  refine ⟨z,u,v, ?_, ?_, ?_, ?_⟩
  · rw [hA, hu, hv]; ring
  · exact (hub.pow_right 2).dvd_of_dvd_mul_left
      (huv.dvd_of_dvd_mul_left ⟨C, he'.symm⟩)
  · exact dvd_trans (show v ∣ f from ⟨z, hv⟩) (Nat.gcd_dvd_right D G)
  · exact huv.symm.dvd_of_dvd_mul_left ⟨B^2*W, he'⟩

private lemma badResidue {D u v z : ℕ} (hd : D%8 = 7) (he : D = z^2*u*v)
    (hu : u%8 = 1 ∨ u%8 = 3) : v%8 = 5 ∨ v%8 = 7 := by
  have ht := congrArg (fun t => t % 8) he
  change D % 8 = z^2*u*v % 8 at ht
  rw [hd, Nat.mul_mod, Nat.mul_mod (z^2), Nat.pow_mod] at ht
  have hz := Nat.mod_lt z (by decide : 0 < 8)
  rcases hu with ha | ha <;> rw [ha] at ht <;>
    interval_cases z%8 <;> norm_num at ht <;> omega

/-- Every 2-adic exponent larger than one forces a divisor of D, x, r,
and R that is 5 or 7 modulo 8. -/
private lemma shared {D x r R C : ℕ} (hr : Odd r) (hd : D%8 = 7)
    (hC : C + r^2 = 2*R) (h : D*C = r^2 + 2*x^2) :
    ∃ v : ℕ, v ∣ D ∧ v ∣ x ∧ v ∣ r ∧ v ∣ R ∧ (v%8 = 5 ∨ v%8 = 7) := by
  let G := r.gcd x
  obtain ⟨a,b,hab,ha,hb⟩ := Nat.exists_coprime r x
  change r = a*G at ha
  change x = b*G at hb
  have hao : Odd a := Odd.of_dvd_nat hr ⟨G, ha⟩
  have hp : (a^2).Coprime (2*b^2) :=
    (Nat.coprime_two_right.mpr hao.pow).mul_right (hab.pow _ _)
  have he : D*C = G^2*(a^2 + 2*b^2) := by rw [h, ha, hb]; ring
  obtain ⟨z,u,v,hz,hu,hv,hvc⟩ := cut (by omega) he
  have hu' := normClass hp hu (Odd.of_dvd_nat
    (hao.pow.add_even (even_two.mul_right _)) hu)
  have hvr := hv.trans (Nat.gcd_dvd_left r x)
  have hvo := Odd.of_dvd_nat hr hvr
  have hR : v ∣ R := by
    apply (Nat.coprime_two_right.mpr hvo).dvd_of_dvd_mul_left
    rw [← hC]
    exact dvd_add hvc (hvr.trans (dvd_pow_self r (by decide : (2:ℕ) ≠ 0)))
  exact ⟨v, by rw [hz]; exact dvd_mul_left _ _, hv.trans (Nat.gcd_dvd_right r x),
    hvr, hR, badResidue hd hz hu'⟩

private lemma oddCase {x r R : ℕ} (hr : Odd r) (hx : Odd (x^2))
    (hn : ¬(x^2).Coprime (2*r^2)) (hs : 3*R = x^2 + 2*r^2) :
    ∃ v : ℕ, 1 < v ∧ v ∣ x ∧ v ∣ r ∧ v ∣ R := by
  let v := r.gcd x
  have hv : 0 < v := Nat.gcd_pos_of_pos_left x hr.pos
  have hv1 : v ≠ 1 := by
    intro h1
    have hc : r.Coprime x := h1
    exact hn ((Nat.coprime_two_right.mpr hx).mul_right (hc.symm.pow _ _))
  have hvx : v ∣ x := Nat.gcd_dvd_right r x
  have hvr : v ∣ r := Nat.gcd_dvd_left r x
  have ht : v^2 ∣ 3*R := by
    rw [hs]
    exact dvd_add (pow_dvd_pow_of_dvd hvx 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hvr 2) 2)
  refine ⟨v, by omega, hvx, hvr, ?_⟩
  by_cases h3 : 3 ∣ v
  · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
    rw [sq] at ht
    exact dvd_trans (Nat.mul_dvd_mul h3 (dvd_refl v)) ht
  · have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    exact hc.dvd_of_dvd_mul_left ((dvd_pow_self v (by decide : (2:ℕ) ≠ 0)).trans ht)

private lemma notPrimePower {v n : ℕ} (hv : 1 < v)
    (hn : v ∣ n) (hs : v ∣ sigma 1 n) : ¬ IsPrimePow n := by
  intro hpp
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff n).mp hpp
  have hcop : p.Coprime (sigma 1 (p^k)) := by
    apply hp.coprime_iff_not_dvd.mpr
    rw [sigma_one_apply_prime_pow hp, sum_range_succ']
    have hd : p ∣ ∑ i ∈ range k, p^(i+1) :=
      dvd_sum fun _ _ => dvd_pow_self _ (Nat.succ_ne_zero _)
    rw [Nat.dvd_add_right hd, pow_zero]
    exact hp.not_dvd_one
  have := ((hcop.pow_left k).of_dvd_left hn).eq_one_of_dvd hs
  omega

private lemma sigmaTwo {a r : ℕ} (hr : Odd r) :
    sigma 1 (2^a*r^2) = (2^(a+1)-1)*sigma 1 (r^2) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hr.coprime_two_left.pow a 2),
      sigma_one_apply_prime_pow Nat.prime_two]
  have ht : (∑ i ∈ range (a+1), (2:ℕ)^i) + 1 = 2^(a+1) := by
    simpa using geom_sum_mul_add (1 : ℕ) (a+1)
  rw [← ht, Nat.add_sub_cancel]

private lemma squareMod {x : ℕ} (hx : Odd x) : x^2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have ho := Nat.odd_iff.mp hx
  have ht : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
  rcases ht with h | h | h | h <;> rw [h]

private lemma residues {a r x D R : ℕ} (hx : Odd x) (hr : Odd r)
    (hD : D+1 = 2*2^a) (h : D*R = x^2 + 2^a*r^2) :
    (a=1 → R%8 = 1) ∧ (2 ≤ a → D%8 = 7 ∧ R%8 = if a=2 then 3 else 7) := by
  have hs := congrArg (fun t => t % 8) h
  change D*R%8 = (x^2 + 2^a*r^2)%8 at hs
  rw [Nat.mul_mod D R, Nat.add_mod, squareMod hx, Nat.mul_mod (2^a), squareMod hr] at hs
  constructor
  · intro ha
    subst a
    rw [show D = 3 by omega] at hs
    norm_num at hs
    omega
  · intro ha
    have hd : 8 ∣ 2*2^a :=
      (show 8 ∣ 2*2^2 by decide).trans (Nat.mul_dvd_mul (dvd_refl 2) (pow_dvd_pow 2 ha))
    have h7 : D%8 = 7 := by omega
    refine ⟨h7, ?_⟩
    rw [h7] at hs
    split
    · subst a
      norm_num at hs
      omega
    · have he : 8 ∣ 2^a := pow_dvd_pow 2 (by omega : 3 ≤ a)
      rw [Nat.mod_eq_zero_of_dvd he] at hs
      norm_num at hs
      omega

private lemma normIdentity {x r a D R : ℕ} (hD : D+1 = 2*2^a)
    (hR : r^2 ≤ R) (he : D*R = x^2 + 2^a*r^2) :
    D*(2*R-r^2) = r^2 + 2*x^2 := by
  have hC : 2*R-r^2+r^2 = 2*R := Nat.sub_add_cancel (by omega)
  have h1 := congrArg (fun n => D*n) hC
  have h2 := congrArg (fun n => n*r^2) hD
  linarith only [h1,h2,he]

private lemma finishPair (h1 : H1) (h2 : H2) {x a r : ℕ} (hx : Odd (x^2))
    (ha : 0 < a) (hr : Odd r) (hn : ¬(x^2).Coprime (2^a*r^2))
    (hm : sigma 1 (x^2) = x^2 + 2^a*r^2)
    (he : sigma 1 (2^a*r^2) = x^2 + 2^a*r^2) : False := by
  rw [sigmaTwo hr] at he
  let D := 2^(a+1)-1
  let R := sigma 1 (r^2)
  change D*R = x^2 + 2^a*r^2 at he
  have hD : D+1 = 2*2^a := Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 2)) |>.trans
    (pow_succ' 2 a)
  have hR : r^2 ≤ R := by
    rw [show R = sigma 1 (r^2) from rfl, sigma_one_apply,
      Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hs := residues (Odd.of_dvd_nat hx (dvd_pow_self x (by decide : (2:ℕ) ≠ 0))) hr hD he
  have hM : sigma 1 (x^2) = D*R := hm.trans he.symm
  have hX : D*R-2^a*r^2 = x^2 := by omega
  have np (v : ℕ) (hv : 1 < v) (hvx : v ∣ x) (hvr : v ∣ r) (hvs : v ∣ R) :
      ¬IsPrimePow (x^2) ∧ ¬IsPrimePow (r^2) := by
    have hvm : v ∣ sigma 1 (x^2) := by rw [hM]; exact dvd_mul_of_dvd_right hvs D
    exact ⟨notPrimePower hv (hvx.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))) hvm,
      notPrimePower hv (hvr.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))) hvs⟩
  rcases (show a = 1 ∨ 2 ≤ a by omega) with h | h
  · subst a
    obtain ⟨v,hv,hvx,hvr,hvs⟩ := oddCase (R:=R) hr hx hn he
    obtain ⟨npx,npr⟩ := np v hv hvx hvr hvs
    have ht := h1 r hr
    dsimp only at ht
    change 3*sigma 1 (r^2)-2*r^2 = x^2 at hX
    rw [hX] at ht
    exact ht (hs.1 rfl) ⟨x, sq _⟩ npx npr
      ⟨v,hv,hvr,hvs,pow_dvd_pow_of_dvd hvx 2⟩ hM
  · obtain ⟨h7,hres⟩ := hs.2 h
    have hnrm := normIdentity hD hR he
    obtain ⟨v,hvd,hvx,hvr,hvs,hmod⟩ := shared hr h7
      (Nat.sub_add_cancel (by omega : r^2 ≤ 2*R)) hnrm
    obtain ⟨npx,npr⟩ := np v (by omega) hvx hvr hvs
    have ht := h2 a r h hr
    dsimp only at ht
    unfold D R at hX
    rw [hX] at ht
    exact ht hres ⟨x, sq _⟩ npx npr
      ⟨v,hvd,hvr,hvs,pow_dvd_pow_of_dvd hvx 2,hmod⟩ hM

private lemma evenShape {n : ℕ} (hn : n ≠ 0) (he : Even n)
    (hf : IsSquare n ∨ ∃ q : ℕ, n = 2*q^2) :
    ∃ a r : ℕ, 0 < a ∧ Odd r ∧ n = 2^a*r^2 := by
  obtain ⟨b,y,hy⟩ : ∃ b y : ℕ, n = 2^b*y^2 := by
    rcases hf with ⟨z,hz⟩ | ⟨z,hz⟩
    · exact ⟨0,z,by rw [hz, pow_zero, one_mul, sq]⟩
    · exact ⟨1,z,by rw [pow_one, hz]⟩
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; contradiction
  obtain ⟨t,r,hr,ht⟩ := Nat.exists_eq_two_pow_mul_odd hy0
  have h : n = 2^(b+t*2)*r^2 := by
    rw [hy, ht, mul_pow, pow_add, pow_mul, mul_assoc]
  refine ⟨b+t*2,r,?_,hr,h⟩
  by_contra! hz
  rw [h, show b+t*2 = 0 by omega, pow_zero, one_mul] at he
  exact Nat.not_even_iff_odd.mpr hr.pow he

end

open OMA.S_oeis_a347770

theorem main : H1 → H2 → OMA.R_oeis_a347770_R1_H1_R1.H1 := by
  intro h1 h2 m hm hsq hn hf hcycle
  have he := OMA.R_oeis_a347770_R1.s_even_of_odd_sq hm hsq
  have hn0 : s m ≠ 0 := by
    intro h
    rw [h, show s 0 = 0 by simp [s]] at hcycle
    exact hm.pos.ne' hcycle.symm
  obtain ⟨a,r,ha,hr,heq⟩ := evenShape hn0 he hf
  obtain ⟨x,hx⟩ := hsq
  rw [← sq] at hx
  subst m
  rw [heq] at hn
  have hs (k : ℕ) : sigma 1 k = s k + k := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, s]
  exact finishPair h1 h2 hm ha hr hn (by rw [hs, heq, add_comm])
    (by rw [← heq, hs, hcycle])

end OMA.R_oeis_a347770_R1_H1_R1_H1_R1
