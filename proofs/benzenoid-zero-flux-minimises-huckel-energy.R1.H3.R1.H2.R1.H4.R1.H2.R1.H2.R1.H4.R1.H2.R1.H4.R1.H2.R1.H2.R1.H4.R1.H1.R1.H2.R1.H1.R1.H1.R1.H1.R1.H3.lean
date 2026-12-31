import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Exact normalized original ten-vertex slack inequality from its generic two-diagonal cofactor identity and independent eight-vertex physical minor phase budget. Credit: @nlhoahiep (problem), merged reduction authors, @damred; prior credited @yhay81 and @SirMacke analytic/topological helpers preserved. Private exact kernel receipt graph; this prospective standalone must pass official current-main scope separately. -/

section
/-! Split the first normalized slack inequality into an exact two-row diagonal cofactor identity and its eight-vertex minor sign. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
namespace Astra2.OriginalStraightSector15CofactorFacts
open Matrix MvPolynomial
open scoped Matrix BigOperators

def H1 : Prop :=
  ∀ (v:Fin 17→ℝ)(φ:Fin 6→ℝ),
  let w (i:Fin 17):ℝ := if i=16 then 0 else v i
  let P (θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ):=(let I:=C Complex.I;let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e j (s:ℤ):=C (Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
  let p := (P 0).det-(P φ).det
  let Q (θ:Fin 6→ℝ) := (P θ).submatrix ![0,1,2,3,5,7,8,9] ![0,1,2,3,5,7,8,9]
  let q := (Q 0).det-(Q φ).det
  let k (e:Fin 17→₀ ℕ)(i:Fin 17):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=12∨i=13 then min (e 12) (e 13) else 0
  let F (p:MvPolynomial (Fin 17) ℂ) (w:Fin 17→ℝ):ℝ:=∑ e∈p.support,(p.coeff e).re*((∏ i,w i^(e i-k e i))*(w 15+(w 3)^2)^(min (e 1) (e 2))*(w 16+(w 14)^2)^(min (e 12) (e 13)))
  F p w-F p (fun i=>if i=15∨i=16 then 0 else v i)=F q w*(w 0)^4*w 15

def H2 : Prop :=
  ∀ (v:Fin 17 → ℝ) (φ:Fin 6 → ℝ),(∀ i,0≤ v i) → (∀ i,i≠0 → v i≤1) → (v 3≤1/2) → (v 14≤1/2) → ((v 3)^2≤ v 1) → ((v 3)^2≤ v 2) → ((v 7)^2≤ v 5) → ((v 7)^2≤ v 6) → ((v 10)^2≤ v 8) → ((v 10)^2≤ v 9) → ((v 14)^2≤ v 12) → ((v 14)^2≤ v 13) →
  let w (i:Fin 17):ℝ := if i=16 then 0 else v i
  let P (θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ):=(let I:=C Complex.I;let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e j (s:ℤ):=C (Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
  let Q (θ:Fin 6→ℝ) := (P θ).submatrix ![0,1,2,3,5,7,8,9] ![0,1,2,3,5,7,8,9]
  let q := (Q 0).det-(Q φ).det
  let k (e:Fin 17→₀ ℕ)(i:Fin 17):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=12∨i=13 then min (e 12) (e 13) else 0
  let F (p:MvPolynomial (Fin 17) ℂ) (w:Fin 17→ℝ):ℝ:=∑ e∈p.support,(p.coeff e).re*((∏ i,w i^(e i-k e i))*(w 15+(w 3)^2)^(min (e 1) (e 2))*(w 16+(w 14)^2)^(min (e 12) (e 13)))
  0≤ F q w*(w 0)^4*w 15

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 v φ hn hu ha hb hc hd he hf hg hh hi hj
  have A := h1 v φ
  have B := h2 v φ hn hu ha hb hc hd he hf hg hh hi hj
  dsimp only at A B
  rw [← A] at B
  exact sub_nonneg.mp B
end Astra2.OriginalStraightSector15CofactorFacts
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
def take (e:Fin 17→₀ ℕ)(i:Fin 17):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=12∨i=13 then min (e 12) (e 13) else 0
noncomputable def normWeight (v:Fin 17→ℝ)(e:Fin 17→₀ ℕ):ℝ:=((∏ i,v i^(e i-take e i))*(v 15+(v 3)^2)^(min (e 1) (e 2))*(v 16+(v 14)^2)^(min (e 12) (e 13)))
lemma take_le (e : Fin 17→₀ ℕ)(i:Fin 17):take e i≤e i := by
  fin_cases i <;> simp [take,min_le_left,min_le_right]
lemma normWeight_eq (v:Fin 17→ℝ)(e:Fin 17→₀ ℕ)
    (h0:v 1*v 2=v 15+(v 3)^2) (h1:v 12*v 13=v 16+(v 14)^2) : (∏ i,v i^(e i))=normWeight v e := by
  have P : (∏ i,v i^(e i))=(∏ i,v i^(e i-take e i))*(∏ i,v i^(take e i)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [←pow_add,Nat.sub_add_cancel (take_le e i)]
  have Q : (∏ i,v i^(take e i))=(v 1*v 2)^(min (e 1) (e 2))*(v 12*v 13)^(min (e 12) (e 13)) := by
    simp [Fin.prod_univ_succ,take,mul_pow,mul_assoc]
  rw [P,Q,h0,h1,normWeight]
  ring
theorem normalized_eval_eq (p:MvPolynomial (Fin 17) ℂ)(v:Fin 17→ℝ)
    (h0:v 1*v 2=v 15+(v 3)^2) (h1:v 12*v 13=v 16+(v 14)^2) :
    (MvPolynomial.eval (fun i=>(v i:ℂ)) p).re=∑ e∈p.support,(p.coeff e).re*normWeight v e := by
  classical
  rw [MvPolynomial.eval_eq',Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e he
  have H : (∏ i,(v i:ℂ)^e i)=((∏ i,v i^e i:ℝ):ℂ) := by
    push_cast
    rfl
  rw [H,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [normWeight_eq v e h0 h1]
end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open scoped BigOperators
lemma prod_single_power (v:Fin 17→ℝ) (j:Fin 17) :
    (∏ i, v i^(Finsupp.single j (1:ℕ) i))=v j := by
  rw [←Finsupp.prod_fintype (Finsupp.single j (1:ℕ)) (fun i n=>v i^n) (fun _=>pow_zero _)]
  simp

lemma take_add_free (e:Fin 17→₀ ℕ) (j i:Fin 17)
    (h1:j≠1) (h2:j≠2) (h5:j≠12) (h6:j≠13) :
    take (e+Finsupp.single j 1) i=take e i := by
  simp [take,Finsupp.add_apply,Finsupp.single_apply,h1,h2,h5,h6,
    Ne.symm h1,Ne.symm h2,Ne.symm h5,Ne.symm h6]

theorem normWeight_mul_free (v:Fin 17→ℝ) (e:Fin 17→₀ ℕ) (j:Fin 17)
    (h1:j≠1) (h2:j≠2) (h5:j≠12) (h6:j≠13) :
    normWeight v (e+Finsupp.single j 1)=normWeight v e*v j := by
  let f : Fin 17→₀ℕ := e+Finsupp.single j 1
  have A (i:Fin 17) : f i-take f i=
      e i-take e i+Finsupp.single j 1 i := by
    dsimp only [f]
    rw [Finsupp.add_apply,take_add_free e j i h1 h2 h5 h6]
    have h := take_le e i
    omega
  have P : (∏ i,v i^(f i-take f i))=
      (∏ i,v i^(e i-take e i))*v j := by
    simp_rw [A,pow_add]
    rw [Finset.prod_mul_distrib,prod_single_power]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  simp only [f,Finsupp.add_apply,Finsupp.single_apply,h1,h2,h5,h6,
    Ne.symm h1,Ne.symm h2,Ne.symm h5,Ne.symm h6,if_false,add_zero]
  ring

/-- Adding the actual pair of physical PSD variables multiplies the normalized
weight by its substituted polynomial, with no PSD equality assumption. -/
theorem normWeight_mul_pair_1_2 (v:Fin 17→ℝ) (e:Fin 17→₀ ℕ) :
    normWeight v (e+Finsupp.single 1 1+Finsupp.single 2 1)=
      normWeight v e*(v 15+(v 3)^2) := by
  let f := e+Finsupp.single 1 (1:ℕ)+Finsupp.single 2 (1:ℕ)
  have A (i:Fin 17) : f i-take f i=e i-take e i := by
    fin_cases i <;> simp [f,take,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  have P : (∏ i,v i^(f i-take f i))=∏ i,v i^(e i-take e i) := by
    simp_rw [A]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  have M : min (f 1) (f 2)=min (e 1) (e 2)+1 := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  rw [M,pow_succ]
  have M5 : min (f 12) (f 13)=min (e 12) (e 13) := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply]
  rw [M5]
  ring

/-- Adding the actual pair of physical PSD variables multiplies the normalized
weight by its substituted polynomial, with no PSD equality assumption. -/
theorem normWeight_mul_pair_12_13 (v:Fin 17→ℝ) (e:Fin 17→₀ ℕ) :
    normWeight v (e+Finsupp.single 12 1+Finsupp.single 13 1)=
      normWeight v e*(v 16+(v 14)^2) := by
  let f := e+Finsupp.single 12 (1:ℕ)+Finsupp.single 13 (1:ℕ)
  have A (i:Fin 17) : f i-take f i=e i-take e i := by
    fin_cases i <;> simp [f,take,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  have P : (∏ i,v i^(f i-take f i))=∏ i,v i^(e i-take e i) := by
    simp_rw [A]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  have M : min (f 12) (f 13)=min (e 12) (e 13)+1 := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  rw [M,pow_succ]
  have M1 : min (f 1) (f 2)=min (e 1) (e 2) := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply]
  rw [M1]
  ring

end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
noncomputable def normLinear (v:Fin 17→ℝ) : MvPolynomial (Fin 17) ℝ →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (normWeight v)).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

lemma normLinear_apply (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ) :
    normLinear v P=∑ e∈P.support,P.coeff e*normWeight v e := by
  change Finsupp.linearCombination ℝ (normWeight v) (AddMonoidAlgebra.coeff P)=_
  rw [Finsupp.linearCombination_apply]
  rfl
lemma normLinear_monomial (v:Fin 17→ℝ) (e:Fin 17→₀ℕ) (c:ℝ) :
    normLinear v (monomial e c)=c*normWeight v e := by
  change Finsupp.linearCombination ℝ (normWeight v) (Finsupp.single e c)=_
  rw [Finsupp.linearCombination_single]
  rfl

lemma normLinear_mul_monomial (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ)
    (e:Fin 17→₀ℕ) (c a:ℝ) (h:∀ k,normWeight v (k+e)=normWeight v k*a) :
    normLinear v (P*monomial e c)=normLinear v P*c*a := by
  conv_lhs=>rw [P.as_sum]
  simp only [Finset.sum_mul,map_sum,monomial_mul,normLinear_monomial]
  rw [normLinear_apply,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [h]
  ring

theorem normLinear_mul_free (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ) (j:Fin 17)
    (h1:j≠1) (h2:j≠2) (h5:j≠12) (h6:j≠13) :
    normLinear v (P*X j)=normLinear v P*v j := by
  unfold X
  have E := normLinear_mul_monomial v P (Finsupp.single j 1) 1 (v j)
    (fun k=>normWeight_mul_free v k j h1 h2 h5 h6)
  simpa only [mul_one] using E

lemma normLinear_mul_pair_1_2 (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ):
    normLinear v (P*X 1*X 2)=normLinear v P*(v 15+(v 3)^2) := by
  rw [mul_assoc]
  unfold X
  rw [monomial_mul,mul_one]
  have E := normLinear_mul_monomial v P (Finsupp.single 1 1+Finsupp.single 2 1) 1 (v 15+(v 3)^2)
    (fun k=>by simpa only [add_assoc] using normWeight_mul_pair_1_2 v k)
  simpa only [mul_one] using E

lemma normLinear_mul_pair_12_13 (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ):
    normLinear v (P*X 12*X 13)=normLinear v P*(v 16+(v 14)^2) := by
  rw [mul_assoc]
  unfold X
  rw [monomial_mul,mul_one]
  have E := normLinear_mul_monomial v P (Finsupp.single 12 1+Finsupp.single 13 1) 1 (v 16+(v 14)^2)
    (fun k=>by simpa only [add_assoc] using normWeight_mul_pair_12_13 v k)
  simpa only [mul_one] using E

/-- Original two-sector substitution, preserving the normalized linear
functional despite not preserving ordinary evaluation on arbitrary magnitudes. -/
noncomputable def psdSub (i:Fin 17):MvPolynomial (Fin 17) ℝ :=
  if i=15 then X 1*X 2-X 3^2 else if i=16 then X 12*X 13-X 14^2 else X i
noncomputable def psdSpecialize : MvPolynomial (Fin 17) ℝ →+* MvPolynomial (Fin 17) ℝ :=
  MvPolynomial.eval₂Hom C psdSub

lemma normLinear_mul_sub (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ) (i:Fin 17) :
    normLinear v (P*psdSub i)=normLinear v (P*X i) := by
  by_cases h15:i=15
  · subst i
    unfold psdSub
    rw [if_pos rfl,mul_sub,map_sub,pow_two,←mul_assoc,←mul_assoc]
    rw [normLinear_mul_pair_1_2,
      normLinear_mul_free v (P*X 3) 3 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 3 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 15 (by decide) (by decide) (by decide) (by decide)]
    ring
  by_cases h16:i=16
  · subst i
    unfold psdSub
    rw [if_neg h15,if_pos rfl,mul_sub,map_sub,pow_two,←mul_assoc,←mul_assoc]
    rw [normLinear_mul_pair_12_13,
      normLinear_mul_free v (P*X 14) 14 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 14 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 16 (by decide) (by decide) (by decide) (by decide)]
    ring
  simp [psdSub,h15,h16]

lemma normLinear_pow_sub (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ) (i:Fin 17) (n:ℕ) :
    normLinear v (P*(psdSub i)^n)=normLinear v (P*(X i)^n) := by
  induction n generalizing P with
  | zero=>simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    calc
      _=normLinear v ((P*psdSub i)*(psdSub i)^n) := by congr 1;ac_rfl
      _=normLinear v ((P*psdSub i)*(X i)^n) := ih _
      _=normLinear v ((P*(X i)^n)*psdSub i) := by congr 1;ac_rfl
      _=normLinear v ((P*(X i)^n)*X i) := normLinear_mul_sub v _ i
      _=_ := by rw [mul_assoc]

lemma normLinear_prod_sub (v:Fin 17→ℝ) (S:Finset (Fin 17)) (e:Fin 17→ℕ)
    (P:MvPolynomial (Fin 17) ℝ) :
    normLinear v (P*∏ i∈S,(psdSub i)^e i)=normLinear v (P*∏ i∈S,(X i)^e i) := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty=>simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    calc
      _=normLinear v ((P*(psdSub i)^e i)*∏ j∈S,(psdSub j)^e j) := by congr 1;ac_rfl
      _=normLinear v ((P*(psdSub i)^e i)*∏ j∈S,(X j)^e j) := ih _
      _=normLinear v ((P*∏ j∈S,(X j)^e j)*(psdSub i)^e i) := by congr 1;ac_rfl
      _=normLinear v ((P*∏ j∈S,(X j)^e j)*(X i)^e i) := normLinear_pow_sub v _ i (e i)
      _=_ := by congr 1;ac_rfl

theorem normLinear_psdSpecialize (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ) :
    normLinear v (psdSpecialize P)=normLinear v P := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  change normLinear v (MvPolynomial.eval₂ C psdSub (monomial e (P.coeff e)))=_
  rw [MvPolynomial.eval₂_monomial,monomial_eq]
  rw [Finsupp.prod_fintype e (fun i n=>(psdSub i)^n) (fun _=>pow_zero _),
      Finsupp.prod_fintype e (fun i n=>(X i: MvPolynomial (Fin 17) ℝ)^n) (fun _=>pow_zero _)]
  exact normLinear_prod_sub v Finset.univ e (C (P.coeff e))
end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1
open Matrix
open scoped Matrix ComplexOrder BigOperators
noncomputable def oldMatrix (v:Fin 17→ℝ)(θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) ℂ:=
  let P (l:List (Fin 17)):= l.foldr (fun i r => v i*r) 1;let A (θ:Fin 6 → ℝ) (l:List (Fin 6 × ℤ)):= l.foldr (fun (i,j) r => (j:ℝ)*θ i+r) 0;let E (u:ℝ):ℂ:= Complex.exp ((u:ℂ)*Complex.I); ( let I:= Complex.I;let F (c:ℂ) (l:List (Fin 17)) (k:List (Fin 6×ℤ)):= c*(P l:ℂ)*E (A θ k);let u:= F 1 [] [];let x:= I*(F 1 [0] []);let d i:= F 1 [0,0,i] [];let p i j s:= F 1 [0,0,i] [(j,s)];let n i j s:= F (-1) [0,0,i] [(j,s)];!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
noncomputable def compactMatrix (v:Fin 17→ℝ)(θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) ℂ:=
  (let I:=Complex.I;let u:ℂ:=1;let x:=I*(v 0:ℂ);let d i:ℂ:=(v 0:ℂ)^2*v i;let e j (s:ℤ):=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
end Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1
end

section
namespace Astra2.BenzenoidScalarCertificate
open scoped BigOperators

/-- Monomials represented by genuine finite exponent vectors, avoiding
the repeated long factor lists of earlier finite four-core certificates. -/
noncomputable def expMono {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ) : ℝ :=
  ∏ i, v i^(k i)

def expSingle {n : ℕ} (i : Fin n) (d : ℕ) : Fin n→ℕ := fun j=>if j=i then d else 0

lemma expMono_nonneg {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ)
    (h : ∀ i,0≤v i) : 0≤expMono v k :=
  Finset.prod_nonneg (fun i _=>pow_nonneg (h i) _)

lemma expMono_add {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ) :
    expMono v (fun i=>k i+l i)=expMono v k*expMono v l := by
  simp [expMono,pow_add,Finset.prod_mul_distrib]

lemma expMono_single {n : ℕ} (v : Fin n→ℝ) (i : Fin n) (d : ℕ) :
    expMono v (expSingle i d)=v i^d := by
  classical
  unfold expMono expSingle
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji; simp [hji]
  · simp

/-- Replace only the excess donor power at a diagonal by twice its
power at the phase modulus, using the true local m²≤a inequality. -/
def expLowerStep {n : ℕ} (k l : Fin n→ℕ) (a m : Fin n) : Fin n→ℕ :=
  let d := l a-k a
  fun i=>l i-expSingle a d i+expSingle m (2*d) i

lemma expLowerStep_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ) (a m : Fin n)
    (hn : ∀ i,0≤v i) (h : (v m)^2≤v a) :
    expMono v (expLowerStep k l a m)≤expMono v l := by
  let d := l a-k a
  let base : Fin n→ℕ := fun i=>l i-expSingle a d i
  have he : l=(fun i=>base i+expSingle a d i) := by
    funext i
    by_cases hi : i=a
    · subst i
      simp [base,expSingle,d]
    · simp [base,expSingle,hi]
  change expMono v (fun i=>base i+expSingle m (2*d) i)≤_
  calc
    _ = expMono v base*(v m)^(2*d) := by rw [expMono_add,expMono_single]
    _ = expMono v base*((v m)^2)^d := by rw [pow_mul]
    _ ≤ expMono v base*(v a)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h _) (expMono_nonneg v _ hn)
    _ = expMono v l := by rw [he,expMono_add,expMono_single]

def expLowerAll {n : ℕ} (k : Fin n→ℕ) : List (Fin n×Fin n)→(Fin n→ℕ)→Fin n→ℕ
  | [],l=>l
  | p::ps,l=>expLowerAll k ps (expLowerStep k l p.1 p.2)

lemma expLowerAll_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ)
    (R : List (Fin n×Fin n)) (hn : ∀ i,0≤v i)
    (h : ∀ p∈R,(v p.2)^2≤v p.1) :
    expMono v (expLowerAll k R l)≤expMono v l := by
  induction R generalizing l with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact (ih (expLowerStep k l p.1 p.2) (fun q hq=>h q (List.mem_cons_of_mem _ hq))).trans
      (expLowerStep_bound v k l p.1 p.2 hn (h p (by simp)))

/-- Universal exact normalized exponent-ratio certificate. The finite
arithmetic checks are dominance of transformed donor exponents and the
rational product of the unused unit/half factors. No division by a
possibly zero physical variable occurs. -/
theorem expRatio_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ)
    (R : List (Fin n×Fin n)) (cap : Fin n→ℚ)
    (hn : ∀ i,0≤v i) (hR : ∀ p∈R,(v p.2)^2≤v p.1)
    (hdom : ∀ i,expLowerAll k R l i≤k i)
    (hcap : ∀ i,k i-expLowerAll k R l i≠0→v i≤(cap i:ℝ)) :
    expMono v k≤((∏ i,cap i^(k i-expLowerAll k R l i):ℚ):ℝ)*expMono v l := by
  let m := expLowerAll k R l
  let extra : Fin n→ℕ := fun i=>k i-m i
  have hm : expMono v m≤expMono v l := expLowerAll_bound v k l R hn hR
  have he : k=(fun i=>m i+extra i) := by
    funext i
    change k i=m i+(k i-m i)
    exact (Nat.add_sub_of_le (hdom i)).symm
  have hx : expMono v extra≤((∏ i,cap i^(extra i):ℚ):ℝ) := by
    unfold expMono
    push_cast
    apply Finset.prod_le_prod
    · intro i hi; exact pow_nonneg (hn i) _
    · intro i hi
      by_cases h0 : extra i=0
      · simp [h0]
      · exact pow_le_pow_left₀ (hn i) (hcap i h0) _
  change expMono v k≤((∏ i,cap i^(extra i):ℚ):ℝ)*expMono v l
  calc
    _ = expMono v m*expMono v extra := by rw [he,expMono_add]
    _ ≤ expMono v m*((∏ i,cap i^(extra i):ℚ):ℝ) :=
      mul_le_mul_of_nonneg_left hx (expMono_nonneg v m hn)
    _ ≤ expMono v l*((∏ i,cap i^(extra i):ℚ):ℝ) :=
      mul_le_mul_of_nonneg_right hm ((expMono_nonneg v extra hn).trans hx)
    _ = _ := mul_comm _ _

end Astra2.BenzenoidScalarCertificate
end

section
/-! Sparse determinant engine adapted to five phase coordinates from @yhay81,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

abbrev Exp5 := ℤ × ℤ × ℤ × ℤ × ℤ
abbrev LPoly := List (ℤ × Exp5)
abbrev UPoly := List (ℕ × LPoly)

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp5)
  deriving DecidableEq

def dotVec (v : Exp5) (φ : Fin 5 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2.1 : ℝ) * φ 3 + (v.2.2.2.2 : ℝ) * φ 4

def addVec (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

def negVec (a : Exp5) : Exp5 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2)

def ltVec (a b : Exp5) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 != b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1
  else a.2.2.2.2 < b.2.2.2.2

def insertLP (c : ℤ) (v : Exp5) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

def addLP (p q : LPoly) : LPoly :=
  p.foldl (fun acc x => insertLP x.1 x.2 acc) q

def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

def addUP (p q : UPoly) : UPoly :=
  p.foldl (fun acc x => insertUP x.1 x.2 acc) q

def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

noncomputable def evalLP (φ : Fin 5 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

noncomputable def evalUP (φ : Fin 5 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

noncomputable def evalEntryOff (φ : Fin 5 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

noncomputable def evalEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma dotVec_add (a b : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

lemma dotVec_neg (a : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

lemma dotVec_zero (φ : Fin 5 → ℝ) : dotVec (0, 0, 0, 0, 0) φ = 0 := by
  simp [dotVec]

lemma evalLP_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

lemma evalLP_addLP (φ : Fin 5 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q := by
  unfold addLP
  induction p generalizing q with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalLP_insertLP, evalLP]
    ring

lemma evalUP_insertUP (φ : Fin 5 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

lemma evalUP_addUP (φ : Fin 5 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q := by
  unfold addUP
  induction p generalizing q with
  | nil => simp [evalUP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalUP_insertUP, evalUP]
    ring

lemma evalLP_neg (φ : Fin 5 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

lemma evalUP_negUP (φ : Fin 5 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

lemma evalLP_shiftScale (φ : Fin 5 → ℝ) (sc : ℤ) (e : Exp5) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

lemma evalUP_shiftScaleUP (φ : Fin 5 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0, 0, 0, 0, 0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

lemma evalUP_mulEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0, 0, 0, 0, 0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows

lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 5 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

noncomputable def evalLPR (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

noncomputable def evalUPR (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

lemma evalLP_re (φ : Fin 5 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma evalUP_re (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

lemma evalUPR_le_of_rows (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)


end Astra2.BenzenoidFive
end

section
namespace Astra2.BenzenoidFive

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]



def zeroVec : Exp5 := (0,0,0,0,0)

noncomputable def gap (φ : Fin 5 → ℝ) (v : Exp5) : ℝ :=
  1 - Real.cos (dotVec v φ)

lemma gap_nonneg (φ : Fin 5 → ℝ) (v : Exp5) : 0 ≤ gap φ v :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma gap_zero (φ : Fin 5 → ℝ) : gap φ zeroVec = 0 := by
  simp [gap,zeroVec,dotVec_zero]

lemma gap_neg (φ : Fin 5 → ℝ) (v : Exp5) : gap φ (negVec v) = gap φ v := by
  simp [gap,dotVec_neg,Real.cos_neg]

lemma gap_add (φ : Fin 5 → ℝ) (a b : Exp5) :
    gap φ (addVec a b) ≤ 2*gap φ a + 2*gap φ b := by
  simpa [gap,dotVec_add] using one_sub_cos_add_le_narrow (dotVec a φ) (dotVec b φ)

noncomputable def evalGap (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c,v)::tl => (c:ℝ)*gap φ v + evalGap φ tl

lemma evalGap_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalGap φ (insertLP c v p) = (c:ℝ)*gap φ v + evalGap φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c=0
    · simp [hc,evalGap]
    · simp [hc,evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c',v'⟩
    unfold insertLP
    by_cases hv : v=v'
    · subst hv
      by_cases hs : c+c'=0
      · simp [hs,evalGap]
        have H : (c:ℝ)+(c':ℝ)=0 := by exact_mod_cast hs
        linear_combination -H * gap φ v
      · simp [hs,evalGap];push_cast;ring
    · by_cases hlt : ltVec v v'=true
      · by_cases hc : c=0
        · simp [hv,hlt,hc,evalGap]
        · simp [hv,hlt,hc,evalGap]
      · simp [hv,hlt,evalGap,ih];ring

def gapCanon (v : Exp5) : Exp5 :=
  if ltVec v zeroVec then negVec v else v

lemma gapCanon_eq (φ : Fin 5 → ℝ) (v : Exp5) :
    gap φ (gapCanon v)=gap φ v := by
  unfold gapCanon
  split_ifs
  · exact gap_neg _ _
  · rfl

def normGapLP : LPoly → LPoly
  | [] => []
  | (c,v)::tl =>
    if v=zeroVec then normGapLP tl else insertLP c (gapCanon v) (normGapLP tl)

lemma evalGap_norm (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ (normGapLP p)=evalGap φ p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    by_cases hv : v=zeroVec
    · simp [normGapLP,hv,evalGap,gap_zero,ih]
    · simp [normGapLP,hv,evalGap_insertLP,gapCanon_eq,evalGap,ih]

lemma evalGap_eq (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ p=evalLPR (fun _ => 0) p-evalLPR φ p := by
  induction p with
  | nil => simp [evalGap,evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp [evalGap,evalLPR,gap,dotVec,ih]
    ring

abbrev CompList := List (ℕ × Exp5 × Exp5)
abbrev Residual := List (ℕ × Exp5)
abbrev CertRow := CompList × Residual

def compLP : CompList → Residual → LPoly
  | [], R => R.map fun (c,v) => ((c:ℤ),v)
  | (c,a,b)::cs, R =>
    (2*(c:ℤ),a)::(2*(c:ℤ),b)::(-(c:ℤ),addVec a b)::compLP cs R

lemma evalGap_residual (φ : Fin 5 → ℝ) (R : Residual) :
    0 ≤ evalGap φ (R.map fun (c,v) => ((c:ℤ),v)) := by
  induction R with
  | nil => simp [evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp only [List.map_cons,evalGap,Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _ _)) ih

lemma compLP_nonneg (φ : Fin 5 → ℝ) (C : CompList) (R : Residual) :
    0 ≤ evalGap φ (compLP C R) := by
  induction C with
  | nil => exact evalGap_residual φ R
  | cons hd tl ih =>
    rcases hd with ⟨c,a,b⟩
    simp only [compLP,evalGap,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast]
    have H := mul_le_mul_of_nonneg_left (gap_add φ a b) (Nat.cast_nonneg c : (0:ℝ)≤c)
    nlinarith [ih]

lemma evalLPR_le_cert (φ : Fin 5 → ℝ) (p : LPoly) (C : CertRow)
    (h : normGapLP p=normGapLP (compLP C.1 C.2)) :
    evalLPR φ p ≤ evalLPR (fun _=>0) p := by
  have H := congrArg (evalGap φ) h
  rw [evalGap_norm,evalGap_norm] at H
  have G := compLP_nonneg φ C.1 C.2
  rw [← H,evalGap_eq] at G
  linarith

def normUP (p : UPoly) : List LPoly := p.map fun r => normGapLP r.2

def normCert (C : List CertRow) : List LPoly :=
  C.map fun r => normGapLP (compLP r.1 r.2)

lemma evalUPR_le_cert (φ : Fin 5 → ℝ) (p : UPoly) (C : List CertRow) (x : ℝ) (hx : 0≤x)
    (h : normUP p=normCert C) :
    evalUPR φ p x ≤ evalUPR (fun _=>0) p x := by
  induction p generalizing C with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    cases C with
    | nil => simp [normUP,normCert] at h
    | cons cd ct =>
      have H : normGapLP hd.2::normUP tl = normGapLP (compLP cd.1 cd.2)::normCert ct := h
      obtain ⟨hp, ht⟩ := List.cons.inj H
      simp only [evalUPR]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalLPR_le_cert φ hd.2 cd hp) (pow_nonneg hx _))
        (ih ct ht)

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable def phaseEntry (φ : Fin 5 → ℝ) (v : Exp5) : ℂ :=
  Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma phaseEntry_mul_star (φ : Fin 5 → ℝ) (v w : Exp5) :
    phaseEntry φ v * star (phaseEntry φ w) = phaseEntry φ (addVec v (negVec w)) := by
  simp only [phaseEntry,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp [dotVec_add,dotVec_neg]
  ring

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

noncomputable def codedB {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => if adj i j=true then phaseEntry φ (vec i j) else 0

lemma BBH_sum {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k =
      ∑ j ∈ common adj i k, phaseEntry φ (addVec (vec i j) (negVec (vec k j))) := by
  classical
  rw [Matrix.mul_apply,common,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [codedB,Matrix.conjTranspose_apply]
  by_cases hi : adj i j=true <;> by_cases hk : adj k j=true <;> simp [hi,hk]
  exact phaseEntry_mul_star φ (vec i j) (vec k j)

lemma BBH_eq {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (M : Fin m → Fin m → Entry)
    (hd : ∀ i, M i i=Entry.diag ((common adj i i).card : ℤ))
    (hoff : ∀ i k, i≠k →
      (common adj i k=∅ ∧ M i k=Entry.zero) ∨
      ∃ j : Fin n, common adj i k={j} ∧ M i k=Entry.off (addVec (vec i j) (negVec (vec k j))))
    (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k = evalEntryOff φ (M i k) := by
  rw [BBH_sum]
  by_cases h : i=k
  · subst k
    rw [hd]
    simp only [evalEntryOff]
    have E (j : Fin n) : phaseEntry φ (addVec (vec i j) (negVec (vec i j)))=1 := by
      simp only [phaseEntry,dotVec_add,dotVec_neg,add_neg_cancel,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    simp only [E,Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · rcases hoff i k h with ⟨he,hM⟩|⟨j,hj,hM⟩
    · simp [he,hM,evalEntryOff]
    · simp [hj,hM,evalEntryOff,phaseEntry]

end Astra2.BenzenoidFive
end

section
namespace Astra2.BenzenoidOneInterior

open Astra2.BenzenoidFive

noncomputable def rgap (φ : ℝ) : ℝ := 1 - Real.cos φ

lemma rgap_nonneg (φ : ℝ) : 0 ≤ rgap φ := by
  exact sub_nonneg.mpr (Real.cos_le_one _)

lemma rgap_add (a b : ℝ) : rgap (a + b) ≤ 2 * rgap a + 2 * rgap b := by
  simpa [rgap] using one_sub_cos_add_le_narrow a b

noncomputable def coreDet
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) : ℝ :=
  d₁ * d₂ * d₃ -
    d₃ * (x^2 + b₁^2 - 2*x*b₁*Real.cos φ₁) -
    d₁ * (x^2 + b₂^2 - 2*x*b₂*Real.cos φ₂) -
    d₂ * (x^2 + b₃^2 - 2*x*b₃*Real.cos φ₃) +
  2 * (x^3 - x^2 * (b₁*Real.cos φ₁ + b₂*Real.cos φ₂ + b₃*Real.cos φ₃) +
    x * (b₁*b₂*Real.cos (φ₁+φ₂) + b₂*b₃*Real.cos (φ₂+φ₃) +
         b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)))

/-- Actual expanded three-sector determinant difference, with quantitative
    strict residuals of the inner one-vertex compensation. -/
lemma core_align_quantitative
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
      x*b₃*(d₂-x)*rgap φ₃) ≤
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 -
      coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  have hB : 0 ≤ b₁*b₂*b₃ := by positivity
  have h1 : 0 ≤ x*b₁*(d₃-x) - 2*b₁*b₂*b₃ - x*b₁ := by
    calc
      0 ≤ x*(d₃-x)*b₁ - (x+2*b₂*b₃)*b₁ :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcomp hb₁)
      _ = _ := by ring
  have h23 : 0 ≤ x*b₂*b₃ - 2*b₁*b₂*b₃ := by
    calc
      0 ≤ x*(b₂*b₃) - (2*b₁)*(b₂*b₃) :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hhalf (mul_nonneg hb₂ hb₃))
      _ = _ := by ring
  have ha := mul_nonneg h1 (rgap_nonneg φ₁)
  have hc := mul_nonneg h23 (rgap_nonneg (φ₂+φ₃))
  have hd := mul_nonneg (mul_nonneg (mul_nonneg hx hb₁) hb₂) (rgap_nonneg (φ₁+φ₂))
  have he := mul_nonneg (mul_nonneg (mul_nonneg hx hb₃) hb₁) (rgap_nonneg (φ₃+φ₁))
  have hf := mul_nonneg hB (sub_nonneg.mpr (rgap_add φ₁ (φ₂+φ₃)))
  let R := (x*b₁*(d₃-x)-2*b₁*b₂*b₃-x*b₁)*rgap φ₁ +
      (x*b₂*b₃-2*b₁*b₂*b₃)*rgap (φ₂+φ₃) +
      (x*b₁*b₂)*rgap (φ₁+φ₂) + (x*b₃*b₁)*rgap (φ₃+φ₁) +
      (b₁*b₂*b₃)*(2*rgap φ₁+2*rgap (φ₂+φ₃)-rgap (φ₁+(φ₂+φ₃)))
  have hR : 0 ≤ R := add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hc) hd) he) hf
  calc
    _ ≤ 2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
        x*b₃*(d₂-x)*rgap φ₃) + 2*R :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hR)
    _ = _ := by
      unfold R coreDet rgap
      simp only [add_zero, Real.cos_zero]
      ring

/-- Actual real three-terminal Schur determinant after effective alignment. -/
lemma core_glue_det
    (x da db dc p q u v b : ℝ) :
    Matrix.det (!![da+u,x-b,p; x-b,db+v,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ) =
     Matrix.det (!![da,x,p; x,db,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ)
       + (db*dc-q^2)*u + (da*dc-p^2)*v + dc*(u*v-b^2) + 2*(x*dc-p*q)*b := by
  simp [Matrix.det_fin_three]
  ring

lemma core_glue_nonnegative_coefficient
    (x dc p q : ℝ) (hx : 0 ≤ x) (hd : x ≤ dc)
    (hp : 0 ≤ p) (hpp : p ≤ x) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ x*dc-p*q := by
  have h₁ := mul_le_mul_of_nonneg_right hpp hq
  have h₂ := mul_le_mul_of_nonneg_left hqq hx
  have h₃ := mul_le_mul_of_nonneg_left hd hx
  linarith


end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidTwoAdjacent

open Astra2.BenzenoidOneInterior

lemma rgap_neg (φ : ℝ) : rgap (-φ)=rgap φ := by simp [rgap]

lemma weighted_square_le (k l A B : ℝ) (hk : 1<k) (hl : (k-1)*(l-1)=1) :
    (A+B)^2≤k*A^2+l*B^2 := by
  have hh : 0≤(k-1)*(k*A^2+l*B^2-(A+B)^2) := by
    calc
      _ = ((k-1)*A-B)^2 + ((k-1)*(l-1)-1)*B^2 := by ring
      _ ≥ 0 := by rw [hl,sub_self,zero_mul,add_zero]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))

lemma rgap_weighted_add (k l u v : ℝ) (hk : 1<k) (hl : 1<l)
    (hrel : (k-1)*(l-1)=1) :
    rgap (u+v)≤k*rgap u+l*rgap v := by
  have h (x : ℝ) : rgap x=2*Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul (x/2)
    have hs := Real.sin_sq_add_cos_sq (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    unfold rgap
    linarith
  rw [h,h,h,show (u+v)/2=u/2+v/2 by ring,Real.sin_add]
  have hw := weighted_square_le k l
      (Real.sin (u/2)*Real.cos (v/2)) (Real.cos (u/2)*Real.sin (v/2)) hk hrel
  have h₁ : (Real.sin (u/2)*Real.cos (v/2))^2≤Real.sin (u/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (v/2)) (sq_nonneg (Real.sin (u/2)))
  have h₂ : (Real.cos (u/2)*Real.sin (v/2))^2≤Real.sin (v/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (u/2)) (sq_nonneg (Real.sin (v/2)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0≤l)
  linarith

noncomputable def centerA (x : ℝ) : ℝ := x/(1+x)
noncomputable def weightK (x : ℝ) : ℝ := max 2 (1+4/(1+x))
noncomputable def weightL (x : ℝ) : ℝ := weightK x/(weightK x-1)

lemma pair_budget_corner (x a l b e : ℝ) (hx : 0<x) (ha : 0≤a) (hl : 0≤l)
    (hl2 : l≤2) (hcorner : l*a*x≤a*x+x^2/4)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2) :
    l*a*(b+e)≤a*x+b*e := by
  let G (u v : ℝ) := a*x-l*a*(u+v)+u*v
  have g00 : 0≤G 0 0 := by unfold G; simp; positivity
  have g10 : 0≤G (x/2) 0 := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g01 : 0≤G 0 (x/2) := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g11 : 0≤G (x/2) (x/2) := by unfold G; nlinarith only [hcorner]
  have hform : (x/2)^2*G b e =
      (x/2-b)*(x/2-e)*G 0 0 + b*(x/2-e)*G (x/2) 0 +
      (x/2-b)*e*G 0 (x/2) + b*e*G (x/2) (x/2) := by unfold G; ring
  have hh : 0≤(x/2)^2*G b e := by
    rw [hform]
    have h₁ := sub_nonneg.mpr hbb
    have h₂ := sub_nonneg.mpr hee
    positivity
  have hg := nonneg_of_mul_nonneg_right hh (by positivity : 0<(x/2)^2)
  unfold G at hg
  linarith

theorem weight_properties (x : ℝ) (hx : 0<x) :
    1<weightK x ∧ 1<weightL x ∧ weightL x≤2 ∧
    (weightK x-1)*(weightL x-1)=1 ∧ centerA x*weightK x≤2 ∧
    weightL x*centerA x*x≤centerA x*x+x^2/4 := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  have hden : 0<1+x := by linarith
  have hk2 : 2≤k := le_max_left _ _
  have hk : 1<k := by linarith
  have hkm : 0<k-1 := by linarith
  have hrel : (k-1)*(l-1)=1 := by
    change (k-1)*(k/(k-1)-1)=1
    field_simp [ne_of_gt hkm] <;> ring
  have hl : 1<l := by
    unfold l weightL
    exact (lt_div_iff₀ hkm).mpr (by linarith)
  have hl2 : l≤2 := by
    unfold l weightL
    exact (div_le_iff₀ hkm).mpr (by linarith)
  have ha0 : 0≤a := div_nonneg hx.le hden.le
  have ha1 : a≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hak : a*k≤2 := by
    by_cases h : 1+4/(1+x)≤2
    · have h' : k=2 := max_eq_left h
      rw [h']; linarith
    · have h' : k=1+4/(1+x) := max_eq_right (le_of_not_ge h)
      rw [h']; unfold a centerA
      -- Clear the positive denominator after combining fractions.
      field_simp [ne_of_gt hden]
      nlinarith only [sq_nonneg (x-1/2)]
  have hc : l*a*x≤a*x+x^2/4 := by
    by_cases h : 3≤x
    · have hk' : k=2 := by
        unfold k weightK
        apply max_eq_left
        have hh : 4/(1+x)≤1 := (div_le_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=2 := by unfold l weightL; rw [show weightK x=2 from hk']; norm_num
      rw [hl']
      have hax : a≤x/4 := by
        unfold a centerA
        apply (div_le_iff₀ hden).mpr
        have hp := mul_nonneg hx.le (sub_nonneg.mpr h)
        nlinarith only [hp]
      have hmul := mul_le_mul_of_nonneg_right hax hx.le
      linarith
    · have hk' : k=1+4/(1+x) := by
        unfold k weightK
        apply max_eq_right
        have hh : 1≤4/(1+x) := (le_div_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=(5+x)/4 := by
        unfold l weightL
        rw [show weightK x=1+4/(1+x) from hk']
        field_simp [ne_of_gt hden]
        ring
      rw [hl']
      unfold a centerA
      field_simp [ne_of_gt hden]
      ring_nf
      linarith
  exact ⟨hk,hl,hl2,hrel,hak,hc⟩

/-- Entire compensation budget with exactly the two negative Fourier pairs.
The balanced rerouting produces the same single-angle coefficients on both
terminal pairs, independent of how much phase difference is reallocated. -/
theorem adjacent_negative_budget (x b e f g φ ψ η ξ : ℝ)
    (hx : 0<x) (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hf : 0≤f) (hg : 0≤g) :
    centerA x*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ + 2*e*f*g*rgap ψ +
      centerA x*x*f*g*rgap (η-ξ) + b*e*f*g*rgap (φ-ψ-η+ξ) := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  let δ := η-ξ
  let ε := φ-ψ-δ
  obtain ⟨hk,hl,hl2,hrel,hak,hcorner⟩ := weight_properties x hx
  have ha : 0≤a := div_nonneg hx.le (by linarith)
  have hl0 : 0<l := by linarith
  have hcapacity := pair_budget_corner x a l b e hx ha hl0.le hl2 hcorner hb hbb he hee
  let h := max 0 (b+e-x/l)
  have hh0 : 0≤h := le_max_left _ _
  have hxl : x/2≤x/l := by
    apply (le_div_iff₀ hl0).mpr
    have hh := mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤x/2)
    linarith
  have hhb : h≤b := max_le hb (by linarith)
  have hhe : h≤e := max_le he (by linarith)
  have hδ : l*(b+e-h)≤x := by
    have hh : b+e-h≤x/l := by have := le_max_right 0 (b+e-x/l); linarith
    have h' := (le_div_iff₀ hl0).mp hh
    simpa [mul_comm] using h'
  have hε : l*a*h≤b*e := by
    by_cases hz : b+e-x/l≤0
    · have hz' : h=0 := max_eq_left hz
      rw [hz',mul_zero]; positivity
    · have hz' : h=b+e-x/l := max_eq_right (le_of_not_ge hz)
      rw [hz']
      have hh : l*a*(b+e-x/l)=l*a*(b+e)-a*x := by
        field_simp [ne_of_gt hl0]
      rw [hh]
      linarith only [hcapacity]
  have haδ : rgap (φ-η+ξ)≤k*rgap φ+l*rgap δ := by
    rw [show φ-η+ξ=φ+(-δ) by unfold δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-δ) hk hl hrel
  have heδ : rgap (ψ+η-ξ)≤k*rgap ψ+l*rgap δ := by
    rw [show ψ+η-ξ=ψ+δ by unfold δ; ring]
    exact rgap_weighted_add k l ψ δ hk hl hrel
  have haε : rgap (φ-η+ξ)≤k*rgap ψ+l*rgap ε := by
    rw [show φ-η+ξ=ψ+ε by unfold ε δ; ring]
    exact rgap_weighted_add k l ψ ε hk hl hrel
  have heε : rgap (ψ+η-ξ)≤k*rgap φ+l*rgap ε := by
    rw [show ψ+η-ξ=φ+(-ε) by unfold ε δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-ε) hk hl hrel
  have ha₁ := mul_le_mul_of_nonneg_left haδ (show 0≤b-h/2 by linarith)
  have he₁ := mul_le_mul_of_nonneg_left heδ (show 0≤e-h/2 by linarith)
  have ha₂ := mul_le_mul_of_nonneg_left haε (show 0≤h/2 by linarith)
  have he₂ := mul_le_mul_of_nonneg_left heε (show 0≤h/2 by linarith)
  have hcombined : b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ) ≤
      k*(b*rgap φ+e*rgap ψ)+l*(b+e-h)*rgap δ+l*h*rgap ε := by
    linarith only [ha₁,he₁,ha₂,he₂]
  have hh := mul_le_mul_of_nonneg_left hcombined (mul_nonneg (mul_nonneg ha hf) hg)
  have hpφ := rgap_nonneg φ
  have hpψ := rgap_nonneg ψ
  have hpδ := rgap_nonneg δ
  have hpε := rgap_nonneg ε
  have hφ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤b*f*g*rgap φ)
  have hψ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤e*f*g*rgap ψ)
  have hδ' := mul_le_mul_of_nonneg_right hδ (by positivity : 0≤a*f*g*rgap δ)
  have hε' := mul_le_mul_of_nonneg_right hε (by positivity : 0≤f*g*rgap ε)
  change a*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ+2*e*f*g*rgap ψ+a*x*f*g*rgap (η-ξ)+b*e*f*g*rgap (φ-ψ-η+ξ)
  rw [show η-ξ=δ from rfl,show φ-ψ-η+ξ=ε by unfold ε δ; ring]
  linarith only [hh,hφ,hψ,hδ',hε']


end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Weighted angular triangle bound; the exact coefficient is the sum
of positive weights divided by the particular weight. -/
lemma star_gap_two (a b u v : ℝ) (ha : 0<a) (hb : 0<b) :
    rgap (u+v)≤((a+b)/a)*rgap u+((a+b)/b)*rgap v := by
  apply rgap_weighted_add
  · exact (lt_div_iff₀ ha).mpr (by linarith)
  · exact (lt_div_iff₀ hb).mpr (by linarith)
  · field_simp [ha.ne', hb.ne'] <;> ring

/-- Genuine signed three-angle compensation uses the same weighted
Cauchy inequality, not an unweighted replacement. -/
lemma star_gap_three (a b c u v w : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    rgap (u+v+w)≤((a+b+c)/a)*rgap u+((a+b+c)/b)*rgap v+((a+b+c)/c)*rgap w := by
  have H := star_gap_two (a+b) c (u+v) w (by positivity) hc
  have G := star_gap_two a b u v ha hb
  have hp : 0≤(a+b+c)/(a+b) := by positivity
  calc
    _ ≤ _ := H
    _ ≤ ((a+b+c)/(a+b))*(((a+b)/a)*rgap u+((a+b)/b)*rgap v)+((a+b+c)/c)*rgap w :=
      add_le_add (mul_le_mul_of_nonneg_left G hp) le_rfl
    _ = _ := by
      have hab : a+b ≠ 0 := by positivity
      field_simp [ha.ne',hb.ne',hc.ne',hab] <;> ring

/-- Scale a donor with an exact real capacity and nonnegative gap. -/
lemma star_scaled_charge (n p c w z : ℝ) (hn : 0≤n) (hp : 0≤p) (hc : 0≤c)
    (hw : 0≤w) (h : n≤c*p) :
    w*n*rgap z ≤ (w*c)*p*rgap z := by
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) (rgap_nonneg z)
  simpa [mul_assoc] using g

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
open scoped BigOperators

noncomputable def expAngle {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ) : ℝ :=
  ∑ i,(q i:ℝ)*θ i

lemma expAngle_add {n : ℕ} (θ : Fin n→ℝ) (q r : Fin n→ℤ) :
    expAngle θ (fun i=>q i+r i)=expAngle θ q+expAngle θ r := by
  simp [expAngle,Int.cast_add,add_mul,Finset.sum_add_distrib]

lemma expAngle_neg {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ) :
    expAngle θ (fun i=> -q i)= -expAngle θ q := by
  simp [expAngle,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

lemma expAngle_scale_sign {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ)
    (s : ℤ) (hs : s=1 ∨ s= -1) :
    rgap (expAngle θ (fun i=>s*q i))=rgap (expAngle θ q) := by
  rcases hs with rfl|rfl
  · simp
  · simp [expAngle_neg,rgap]

theorem expAngle_gap_two {n : ℕ} (θ : Fin n→ℝ) (q p r : Fin n→ℤ)
    (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (h : ∀ i,q i=s*p i+t*r i) :
    rgap (expAngle θ q)≤2*rgap (expAngle θ p)+2*rgap (expAngle θ r) := by
  have he : q=(fun i=>s*p i+t*r i) := funext h
  rw [he,expAngle_add]
  have H := star_gap_two 1 1 (expAngle θ (fun i=>s*p i)) (expAngle θ (fun i=>t*r i)) (by norm_num) (by norm_num)
  rw [expAngle_scale_sign θ p s hs,expAngle_scale_sign θ r t ht] at H
  norm_num at H
  exact H

theorem expAngle_gap_three {n : ℕ} (θ : Fin n→ℝ) (q p r u : Fin n→ℤ)
    (s t w : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hw : w=1 ∨ w= -1)
    (h : ∀ i,q i=s*p i+t*r i+w*u i) :
    rgap (expAngle θ q)≤3*rgap (expAngle θ p)+3*rgap (expAngle θ r)+3*rgap (expAngle θ u) := by
  have he : q=(fun i=>s*p i+t*r i+w*u i) := funext h
  rw [he,expAngle_add,expAngle_add]
  have H := star_gap_three 1 1 1 (expAngle θ (fun i=>s*p i)) (expAngle θ (fun i=>t*r i)) (expAngle θ (fun i=>w*u i)) (by norm_num) (by norm_num) (by norm_num)
  rw [expAngle_scale_sign θ p s hs,expAngle_scale_sign θ r t ht,expAngle_scale_sign θ u w hw] at H
  norm_num at H
  exact H

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Precisely the normalized physical scalar cone for the straight
four-center path. T is unbounded, all other diagonal/mass/gap loads
are in [0,1], distinct endpoint moduli have the half bound, and the
four actual two-port contractions lower-bound both diagonal loads. -/
structure StraightScalarData where
  v : Fin 17 → ℝ
  nonneg : ∀ i,0≤v i
  unitBound : ∀ i, i≠0 → v i≤1
  hs0 : v 3≤1/2
  hs5 : v 14≤1/2
  h0a : (v 3)^2≤v 1
  h0b : (v 3)^2≤v 2
  h2a : (v 7)^2≤v 5
  h2b : (v 7)^2≤v 6
  h3a : (v 10)^2≤v 8
  h3b : (v 10)^2≤v 9
  h5a : (v 14)^2≤v 12
  h5b : (v 14)^2≤v 13

noncomputable def straightProd (v : Fin 17 → ℝ) : List (Fin 17) → ℝ
  | [] => 1
  | i::l => v i*straightProd v l

lemma straightProd_nonneg (d : StraightScalarData) (l : List (Fin 17)) : 0≤ straightProd d.v l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def straightCap (d : StraightScalarData) (i : Fin 17) : ℝ :=
  if i=3 ∨ i=14 then 1/2 else if i=0 then d.v i else 1

lemma straightCap_bound (d : StraightScalarData) (i : Fin 17) : d.v i≤ straightCap d i := by
  by_cases h : i=3 ∨ i=14
  · rw [straightCap,if_pos h]
    rcases h with rfl|rfl
    · exact d.hs0
    · exact d.hs5
  · rw [straightCap,if_neg h]
    split
    · exact le_rfl
    · exact d.unitBound i ‹i≠0›

lemma straightCap_nonneg (d : StraightScalarData) (i : Fin 17) : 0≤ straightCap d i :=
  (d.nonneg i).trans (straightCap_bound d i)

lemma straightProd_cap (d : StraightScalarData) (l : List (Fin 17)) :
    straightProd d.v l≤ straightProd (straightCap d) l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih =>
    exact mul_le_mul (straightCap_bound d i) ih (straightProd_nonneg d l) (straightCap_nonneg d i)

lemma straightProduct_drop (d : StraightScalarData) (l q e : List (Fin 17)) (c : ℝ)
    (h : straightProd d.v l=straightProd d.v q*straightProd d.v e)
    (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((straightProd_cap d e).trans hc) (straightProd_nonneg d q)

/-- Replacing one actual diagonal with the square of its physical
cross modulus preserves a lower bound on the donor monomial. -/
lemma straightProduct_lower_replace (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : straightProd d.v l=d.v a*straightProd d.v c)
    (hk : straightProd d.v k=(d.v m)^2*straightProd d.v c) :
    straightProd d.v k≤ straightProd d.v l := by
  rw [hl,hk]
  exact mul_le_mul_of_nonneg_right h (straightProd_nonneg d c)

/-- Exact weighted AM-GM scalar capacity used by the straight-path
angular certificate; the two donors carry the same physical angle.
It permits different T degrees and the true cross-contraction factors. -/
theorem straightAMGM_capacity (n p q r w : ℝ) (hn : 0≤n) (hp : 0≤p) (hq : 0≤q)
    (hr : 0≤r) (hw : 0<w) (h : n^2≤r*p*q) :
    n≤(w/2)*p+(r/(2*w))*q := by
  let A := (w/2)*p
  let B := (r/(2*w))*q
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  have hAB : 4*A*B=r*p*q := by
    unfold A B
    field_simp [hw.ne'] <;> ring
  have hsq : n^2≤(A+B)^2 := by
    nlinarith only [h,hAB,sq_nonneg (A-B)]
  by_contra hn'
  have hlt : A+B<n := lt_of_not_ge hn'
  have hpos := mul_pos (sub_pos.mpr hlt) (show 0<n+(A+B) by linarith)
  nlinarith only [hsq,hpos]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Exact normalized variables: X,a0,b0,a1,b1,a2,b2,s0,s1,s2,m0,m1,m2,p0,p1,p2.
p_i are nonnegative PSD gaps. Algebraic relation to a_i b_i-s_i² is
not required for this angular certificate; it is used separately. -/
structure StarScalarData where
  v : Fin 16 → ℝ
  nonneg : ∀ i, 0≤v i
  hs0 : v 7 ≤ 1/2
  hs1 : v 8 ≤ 1/2
  hs2 : v 9 ≤ 1/2
  hm0 : v 10 ≤ 1
  hm1 : v 11 ≤ 1
  hm2 : v 12 ≤ 1

noncomputable def starProd (v : Fin 16 → ℝ) : List (Fin 16) → ℝ
  | [] => 1
  | i::l => v i * starProd v l

lemma starProd_nonneg (d : StarScalarData) (l : List (Fin 16)) : 0≤ starProd d.v l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def starCap (d : StarScalarData) (i : Fin 16) : ℝ :=
  if 7 ≤ i.val ∧ i.val < 10 then 1/2 else if 10 ≤ i.val ∧ i.val < 13 then 1 else d.v i

lemma starCap_bound (d : StarScalarData) (i : Fin 16) : d.v i ≤ starCap d i := by
  fin_cases i <;> norm_num [starCap]
  all_goals first | exact d.hs0 | exact d.hs1 | exact d.hs2 | exact d.hm0 | exact d.hm1 | exact d.hm2

lemma starCap_nonneg (d : StarScalarData) (i : Fin 16) : 0≤ starCap d i :=
  (d.nonneg i).trans (starCap_bound d i)

lemma starProd_cap (d : StarScalarData) (l : List (Fin 16)) :
    starProd d.v l ≤ starProd (starCap d) l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih =>
    exact mul_le_mul (starCap_bound d i) ih (starProd_nonneg d l) (starCap_nonneg d i)

noncomputable def starAngle (θ : Fin 6 → ℝ) : List (Fin 6 × ℤ) → ℝ
  | [] => 0
  | (i,j)::l => (j:ℝ)*θ i + starAngle θ l

noncomputable def starTerm (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : ℝ :=
  starProd d.v l * rgap (starAngle θ q)

lemma starTerm_nonneg (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : 0≤ starTerm d θ l q :=
  mul_nonneg (starProd_nonneg d l) (rgap_nonneg _)

lemma starProduct_drop (d : StarScalarData) (l q e : List (Fin 16)) (c : ℝ)
    (h : starProd d.v l = starProd d.v q * starProd d.v e)
    (hc : starProd (starCap d) e ≤ c) :
    starProd d.v l ≤ c*starProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((starProd_cap d e).trans hc) (starProd_nonneg d q)

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

lemma straightProd_append (v : Fin 17 → ℝ) (l r : List (Fin 17)) :
    straightProd v (l++r)=straightProd v l*straightProd v r := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => simp [straightProd,ih,mul_assoc]

lemma straightProd_perm (v : Fin 17 → ℝ) {l r : List (Fin 17)} (h : l.Perm r) :
    straightProd v l=straightProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [straightProd,ih]
  | swap i j l => simp [straightProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

lemma straightProd_lower_perms (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : l.Perm (a::c)) (hk : k.Perm (m::m::c)) :
    straightProd d.v k≤ straightProd d.v l := by
  apply straightProduct_lower_replace d l k c a m h
  · simpa [straightProd] using straightProd_perm d.v hl
  · calc
      _ = straightProd d.v (m::m::c) := straightProd_perm d.v hk
      _ = _ := by simp [straightProd] <;> ring

lemma straightProd_drop_perm (d : StraightScalarData) (l q e : List (Fin 17))
    (c : ℝ) (h : l.Perm (q++e)) (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  exact straightProduct_drop d l q e c
    ((straightProd_perm _ h).trans (straightProd_append _ _ _)) hc

lemma straightProd_pair_perm (v : Fin 17 → ℝ) (p q r : List (Fin 17))
    (h : (p++q).Perm r) :
    straightProd v p*straightProd v q=straightProd v r := by
  rw [←straightProd_append,straightProd_perm _ h]

noncomputable def straightTerm (d : StraightScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 17)) (q : List (Fin 6 × ℤ)) : ℝ :=
  straightProd d.v l*rgap (starAngle θ q)

lemma straightTerm_nonneg (d : StraightScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 17)) (q : List (Fin 6 × ℤ)) : 0≤ straightTerm d θ l q :=
  mul_nonneg (straightProd_nonneg d l) (rgap_nonneg _)

lemma straight_scaled_AMGM_charge (n p q r u w z : ℝ)
    (hn : 0≤n) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (hu : 0<u) (hw : 0≤w)
    (h : n^2≤r*p*q) :
    w*n*rgap z≤(w*(u/2))*p*rgap z+(w*(r/(2*u)))*q*rgap z := by
  calc
    _ ≤ w*((u/2)*p+(r/(2*u))*q)*rgap z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (straightAMGM_capacity n p q r u hn hp hq hr hu h) hw)
        (rgap_nonneg z)
    _ = _ := by ring
end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
open scoped BigOperators

structure ExpTerm (n m : ℕ) where
  power : Fin n→ℕ
  phase : Fin m→ℤ

noncomputable def expTermValue {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpTerm n m) : ℝ := expMono v p.power*rgap (expAngle θ p.phase)

lemma expTermValue_nonneg {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (hn : ∀ i,0≤v i) (p : ExpTerm n m) : 0≤expTermValue v θ p :=
  mul_nonneg (expMono_nonneg v _ hn) (rgap_nonneg _)

lemma expMono_double {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ) :
    expMono v (fun i=>2*k i)=(expMono v k)^2 := by
  have he : (fun i=>2*k i)=(fun i=>k i+k i) := by
    funext i; omega
  rw [he,expMono_add,pow_two]

/-- The rational limits apply to all bounded coordinates; one explicitly
unbounded coordinate (the physical imaginary spectral parameter) can
never have an unpaid residual exponent. -/
structure ExpCone (n : ℕ) where
  v : Fin n→ℝ
  lower : List (Fin n×Fin n)
  cap : Fin n→ℚ
  unbounded : Fin n
  nonnegative : ∀ i,0≤v i
  lower_valid : ∀ p∈lower,(v p.2)^2≤v p.1
  cap_valid : ∀ i,i≠unbounded→v i≤(cap i:ℝ)

def expRatioValid {n : ℕ} (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n)
    (k l : Fin n→ℕ) (r : ℚ) : Prop :=
  (∀ i,expLowerAll k R l i≤k i) ∧ k u=expLowerAll k R l u ∧
  (∏ i,c i^(k i-expLowerAll k R l i))≤r

instance {n : ℕ} (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n)
    (k l : Fin n→ℕ) (r : ℚ) : Decidable (expRatioValid R c u k l r) := by
  unfold expRatioValid
  infer_instance

lemma expRatioValid_bound {n : ℕ} (d : ExpCone n) (k l : Fin n→ℕ) (r : ℚ)
    (h : expRatioValid d.lower d.cap d.unbounded k l r) :
    expMono d.v k≤(r:ℝ)*expMono d.v l := by
  rcases h with ⟨hd,hu,hc⟩
  apply (expRatio_bound d.v k l d.lower d.cap d.nonnegative d.lower_valid hd ?_).trans
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (expMono_nonneg d.v _ d.nonnegative)
  · intro i hi
    apply d.cap_valid i
    intro he; subst i
    exact hi (by rw [hu,Nat.sub_self])

lemma expDirectPayment {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (k : Fin n→ℕ) (p : ExpTerm n m) (r w : ℚ)
    (hw : 0≤w) (h : expRatioValid d.lower d.cap d.unbounded k p.power r) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ p.phase)≤
      ((w*r:ℚ):ℝ)*expTermValue d.v θ p := by
  have H := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (expRatioValid_bound d k p.power r h) (show (0:ℝ)≤(w:ℝ) by exact_mod_cast hw))
    (rgap_nonneg (expAngle θ p.phase))
  push_cast
  unfold expTermValue
  calc
    _ ≤ _ := H
    _ = _ := by ring

lemma expAMGMPayment {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (k : Fin n→ℕ) (p q : ExpTerm n m) (r u w : ℚ)
    (hr : 0≤r) (hu : 0<u) (hw : 0≤w)
    (h : expRatioValid d.lower d.cap d.unbounded (fun i=>2*k i) (fun i=>p.power i+q.power i) r)
    (hphase : q.phase=p.phase) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ p.phase)≤
      ((w*(u/2):ℚ):ℝ)*expTermValue d.v θ p+
      ((w*(r/(2*u)):ℚ):ℝ)*expTermValue d.v θ q := by
  have H := expRatioValid_bound d (fun i=>2*k i) (fun i=>p.power i+q.power i) r h
  rw [expMono_double,expMono_add] at H
  have G := straight_scaled_AMGM_charge (expMono d.v k) (expMono d.v p.power) (expMono d.v q.power)
    (r:ℝ) (u:ℝ) (w:ℝ) (expAngle θ p.phase)
    (expMono_nonneg d.v _ d.nonnegative) (expMono_nonneg d.v _ d.nonnegative)
    (expMono_nonneg d.v _ d.nonnegative) (by exact_mod_cast hr) (by exact_mod_cast hu)
    (by exact_mod_cast hw) (by simpa [mul_assoc] using H)
  unfold expTermValue
  rw [hphase]
  push_cast
  calc
    _ ≤ _ := G
    _ = _ := by ring

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent

/-- Finite receipts name either one donor or two literal AMGM donors. -/
inductive ExpRep where
  | direct (i : ℕ) (ratio : ℚ)
  | amgm (i j : ℕ) (ratio scale : ℚ)
  deriving DecidableEq

def expRepPhase {n m : ℕ} (p : ℕ→ExpTerm n m) (r : ExpRep) : Fin m→ℤ :=
  match r with
  | .direct i _ => (p i).phase
  | .amgm i _ _ _ => (p i).phase

def expRepValid {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : Fin n→ℕ)
    (r : ExpRep) : Prop :=
  match r with
  | .direct i a => 0≤a ∧ expRatioValid R c u k (p i).power a
  | .amgm i j a b => 0≤a ∧ 0<b ∧ (∀ t,(p j).phase t=(p i).phase t) ∧
    expRatioValid R c u (fun t=>2*k t) (fun t=>(p i).power t+(p j).power t) a

instance {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : Fin n→ℕ)
    (r : ExpRep) : Decidable (expRepValid p R c u k r) := by
  cases r <;> unfold expRepValid <;> infer_instance

abbrev ExpCosts := List (ℕ×ℚ)

def expRepCosts (w : ℚ) (r : ExpRep) : ExpCosts :=
  match r with
  | .direct i a => [(i,w*a)]
  | .amgm i j a b => [(i,w*(b/2)),(j,w*(a/(2*b)))]

noncomputable def expCostsValue (v : ℕ→ℝ) (r : ExpCosts) : ℝ :=
  (r.map (fun p=>(p.2:ℝ)*v p.1)).sum

lemma expCostsValue_nil (v : ℕ→ℝ) : expCostsValue v []=0 := rfl
lemma expCostsValue_cons (v : ℕ→ℝ) (p : ℕ×ℚ) (r : ExpCosts) :
    expCostsValue v (p::r)=(p.2:ℝ)*v p.1+expCostsValue v r := rfl
lemma expCostsValue_append (v : ℕ→ℝ) (p r : ExpCosts) :
    expCostsValue v (p++r)=expCostsValue v p+expCostsValue v r := by
  simp [expCostsValue]

lemma expCostsValue_nonneg (v : ℕ→ℝ) (r : ExpCosts) (hv : ∀ i,0≤v i)
    (hr : ∀ p∈r,0≤p.2) : 0≤expCostsValue v r := by
  induction r with
  | nil => simp [expCostsValue]
  | cons p r ih =>
    rw [expCostsValue_cons]
    exact add_nonneg (mul_nonneg (by exact_mod_cast hr p (by simp)) (hv p.1))
      (ih (fun q hq=>hr q (List.mem_cons_of_mem _ hq)))

theorem expRepValid_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : Fin n→ℕ) (r : ExpRep) (w : ℚ)
    (hw : 0≤w) (h : expRepValid p d.lower d.cap d.unbounded k r) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ (expRepPhase p r))≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (expRepCosts w r) := by
  cases r with
  | direct i a =>
    rcases h with ⟨ha,h⟩
    simpa [expRepPhase,expRepCosts,expCostsValue] using expDirectPayment d θ k (p i) a w hw h
  | amgm i j a b =>
    rcases h with ⟨ha,hb,hp,h⟩
    simpa [expRepPhase,expRepCosts,expCostsValue] using
      expAMGMPayment d θ k (p i) (p j) a b w ha hb hw h (funext hp)

inductive ExpCharge where
  | two (amount : ℚ) (s t : ℤ) (p q : ExpRep)
  | three (amount : ℚ) (s t u : ℤ) (p q r : ExpRep)
  deriving DecidableEq

def expChargeAmount : ExpCharge→ℚ
  | .two a _ _ _ _=>a
  | .three a _ _ _ _ _ _=>a

def expChargeCosts : ExpCharge→ExpCosts
  | .two a _ _ p q=>expRepCosts (2*a) p++expRepCosts (2*a) q
  | .three a _ _ _ p q r=>expRepCosts (3*a) p++expRepCosts (3*a) q++expRepCosts (3*a) r

def expChargeValid {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : ExpTerm n m) :
    ExpCharge→Prop
  | .two a s t x y=>0≤a ∧ (s=1∨s= -1) ∧ (t=1∨t= -1) ∧
     (∀ i,k.phase i=s*expRepPhase p x i+t*expRepPhase p y i) ∧
     expRepValid p R c u k.power x ∧ expRepValid p R c u k.power y
  | .three a s t z x y w=>0≤a ∧ (s=1∨s= -1) ∧ (t=1∨t= -1) ∧ (z=1∨z= -1) ∧
     (∀ i,k.phase i=s*expRepPhase p x i+t*expRepPhase p y i+z*expRepPhase p w i) ∧
     expRepValid p R c u k.power x ∧ expRepValid p R c u k.power y ∧
     expRepValid p R c u k.power w

instance {n m : ℕ} (p : ℕ→ExpTerm n m) (R : List (Fin n×Fin n))
    (c : Fin n→ℚ) (u : Fin n) (k : ExpTerm n m) (a : ExpCharge) :
    Decidable (expChargeValid p R c u k a) := by
  cases a <;> unfold expChargeValid <;> infer_instance

theorem expChargeValid_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : ExpTerm n m) (a : ExpCharge)
    (h : expChargeValid p d.lower d.cap d.unbounded k a) :
    (expChargeAmount a:ℝ)*expTermValue d.v θ k≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (expChargeCosts a) := by
  cases a with
  | two a s t x y =>
    rcases h with ⟨ha,hs,ht,hphase,hx,hy⟩
    have H := expAngle_gap_two θ k.phase (expRepPhase p x) (expRepPhase p y) s t hs ht hphase
    have ha0 : (0:ℝ)≤a := by exact_mod_cast ha
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg ha0 (expMono_nonneg d.v k.power d.nonnegative))
    have Gx := expRepValid_sound d θ p k.power x (2*a) (by positivity) hx
    have Gy := expRepValid_sound d θ p k.power y (2*a) (by positivity) hy
    simp only [expChargeAmount,expChargeCosts,expCostsValue_append]
    change (a:ℝ)*(expMono d.v k.power*rgap (expAngle θ k.phase))≤_
    push_cast at Gx Gy
    nlinarith only [H',Gx,Gy]
  | three a s t z x y w =>
    rcases h with ⟨ha,hs,ht,hz,hphase,hx,hy,hw⟩
    have H := expAngle_gap_three θ k.phase (expRepPhase p x) (expRepPhase p y) (expRepPhase p w) s t z hs ht hz hphase
    have ha0 : (0:ℝ)≤a := by exact_mod_cast ha
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg ha0 (expMono_nonneg d.v k.power d.nonnegative))
    have Gx := expRepValid_sound d θ p k.power x (3*a) (by positivity) hx
    have Gy := expRepValid_sound d θ p k.power y (3*a) (by positivity) hy
    have Gw := expRepValid_sound d θ p k.power w (3*a) (by positivity) hw
    simp only [expChargeAmount,expChargeCosts,expCostsValue_append]
    change (a:ℝ)*(expMono d.v k.power*rgap (expAngle θ k.phase))≤_
    push_cast at Gx Gy Gw
    nlinarith only [H',Gx,Gy,Gw]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open Matrix MvPolynomial Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior
open scoped BigOperators
noncomputable def polyRealPart (P:MvPolynomial (Fin 17) ℂ):MvPolynomial (Fin 17) ℝ :=
  ∑ e∈P.support,monomial e (P.coeff e).re
theorem eval_polyRealPart (v:Fin 17→ℝ)(P:MvPolynomial (Fin 17) ℂ):
    MvPolynomial.eval v (polyRealPart P)=(MvPolynomial.eval (fun i=>(v i:ℂ)) P).re := by
  classical
  rw [polyRealPart,map_sum,MvPolynomial.eval_eq' (fun i=>(v i:ℂ)) P,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [eval_monomial,Finsupp.prod_fintype e (fun i n=>v i^n) (fun _=>pow_zero _)]
  have H : (∏ i,(v i:ℂ)^e i)=((∏ i,v i^e i:ℝ):ℂ) := by
    push_cast
    rfl
  rw [Complex.mul_re,H]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
lemma polyRealPart_add (P Q:MvPolynomial (Fin 17) ℂ):
    polyRealPart (P+Q)=polyRealPart P+polyRealPart Q := by
  apply MvPolynomial.funext
  intro v
  rw [map_add,eval_polyRealPart,eval_polyRealPart,eval_polyRealPart,map_add,Complex.add_re]
lemma polyRealPart_sub (P Q:MvPolynomial (Fin 17) ℂ):
    polyRealPart (P-Q)=polyRealPart P-polyRealPart Q := by
  apply MvPolynomial.funext
  intro v
  rw [map_sub,eval_polyRealPart,eval_polyRealPart,eval_polyRealPart,map_sub,Complex.sub_re]
lemma polyRealPart_mul_X (P:MvPolynomial (Fin 17) ℂ)(i:Fin 17):
    polyRealPart (P*X i)=polyRealPart P*X i := by
  apply MvPolynomial.funext
  intro v
  rw [map_mul,eval_polyRealPart,eval_polyRealPart,map_mul,MvPolynomial.eval_X,
    MvPolynomial.eval_X,Complex.mul_re]
  simp
lemma polyRealPart_mul_Xpow (P:MvPolynomial (Fin 17) ℂ)(i:Fin 17)(n:ℕ):
    polyRealPart (P*(X i)^n)=polyRealPart P*(X i)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,←mul_assoc,polyRealPart_mul_X,ih,mul_assoc,pow_succ]

noncomputable def polyMatrix (θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ):=(let I:=C Complex.I;let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e j (s:ℤ):=C (Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
noncomputable def gap (θ:Fin 6→ℝ):MvPolynomial (Fin 17) ℂ:=(polyMatrix 0).det-(polyMatrix θ).det
noncomputable def realGap (θ:Fin 6→ℝ):MvPolynomial (Fin 17) ℝ := polyRealPart (gap θ)
end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open Matrix MvPolynomial Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior
open scoped BigOperators
lemma polyMatrix_eval_row0 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    ((polyMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 0 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 0 j := by
  fin_cases j <;> simp [polyMatrix,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply]
lemma polyMatrix_eval_row1 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    ((polyMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 1 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 1 j := by
  fin_cases j <;> simp [polyMatrix,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply]
lemma polyMatrix_eval_row2 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    ((polyMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 2 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 2 j := by
  fin_cases j <;> simp [polyMatrix,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply]
end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open Matrix MvPolynomial Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior
open scoped BigOperators
lemma polyMatrix_eval_row3 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    ((polyMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 3 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 3 j := by
  fin_cases j <;> simp [polyMatrix,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply]
lemma polyMatrix_eval_row4 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    ((polyMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 4 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 4 j := by
  fin_cases j <;> simp [polyMatrix,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply]
lemma polyMatrix_eval_row5 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    ((polyMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 5 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 5 j := by
  fin_cases j <;> simp [polyMatrix,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply]
end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open Matrix MvPolynomial Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior
open scoped BigOperators
lemma polyMatrix_eval_row6 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    ((polyMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 6 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 6 j := by
  fin_cases j <;> simp [polyMatrix,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply]
lemma polyMatrix_eval_row7 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    ((polyMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 7 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 7 j := by
  fin_cases j <;> simp [polyMatrix,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply]
lemma polyMatrix_eval_row8 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    ((polyMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 8 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 8 j := by
  fin_cases j <;> simp [polyMatrix,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply]
lemma polyMatrix_eval_row9 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    ((polyMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 9 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 9 j := by
  fin_cases j <;> simp [polyMatrix,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply]
end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open Matrix MvPolynomial Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior
open scoped BigOperators
theorem polyMatrix_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    (polyMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ := by
  ext i j
  fin_cases i
  · exact polyMatrix_eval_row0 v θ j
  · exact polyMatrix_eval_row1 v θ j
  · exact polyMatrix_eval_row2 v θ j
  · exact polyMatrix_eval_row3 v θ j
  · exact polyMatrix_eval_row4 v θ j
  · exact polyMatrix_eval_row5 v θ j
  · exact polyMatrix_eval_row6 v θ j
  · exact polyMatrix_eval_row7 v θ j
  · exact polyMatrix_eval_row8 v θ j
  · exact polyMatrix_eval_row9 v θ j
lemma normLinear_realGap_sum (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    normLinear v (realGap θ)=∑ e∈(gap θ).support,((gap θ).coeff e).re*normWeight v e := by
  rw [realGap,polyRealPart,map_sum]
  simp only [normLinear_monomial]
noncomputable def powerFinsupp (t:ExpTerm 17 6):Fin 17→₀ℕ :=
  (Finsupp.equivFunOnFinite : (Fin 17→₀ℕ) ≃ (Fin 17→ℕ)).symm t.power
lemma powerFinsupp_apply (t:ExpTerm 17 6) (i:Fin 17) : powerFinsupp t i=t.power i := rfl
noncomputable def expectedTerm (θ:Fin 6→ℝ)(c:ℚ)(t:ExpTerm 17 6):MvPolynomial (Fin 17) ℝ :=
  monomial (powerFinsupp t) ((c:ℝ)*rgap (expAngle θ t.phase))
lemma expectedTerm_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(c:ℚ)(t:ExpTerm 17 6):
    MvPolynomial.eval v (expectedTerm θ c t)=(c:ℝ)*expTermValue v θ t := by
  rw [expectedTerm,eval_monomial,Finsupp.prod_fintype (powerFinsupp t) (fun i n=>v i^n) (fun _=>pow_zero _)]
  simp only [powerFinsupp_apply,expTermValue,expMono]
  ring
def cleanTerm (t:ExpTerm 17 6):Prop := min (t.power 1) (t.power 2)=0 ∧ min (t.power 12) (t.power 13)=0
instance (t:ExpTerm 17 6):Decidable (cleanTerm t) := by unfold cleanTerm;infer_instance
lemma normWeight_clean (v:Fin 17→ℝ)(t:ExpTerm 17 6)(h:cleanTerm t):
    normWeight v (powerFinsupp t)=expMono v t.power := by
  rcases h with ⟨h0,h1⟩
  have H (i:Fin 17):take (powerFinsupp t) i=0 := by
    simp [take,powerFinsupp_apply,h0,h1]
  unfold normWeight expMono
  simp only [H,Nat.sub_zero,powerFinsupp_apply,h0,h1,pow_zero,mul_one]
lemma normLinear_expectedTerm_of_clean (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(c:ℚ)(t:ExpTerm 17 6)(h:cleanTerm t):
    normLinear v (expectedTerm θ c t)=(c:ℝ)*expTermValue v θ t := by
  rw [expectedTerm,normLinear_monomial,normWeight_clean v t h,expTermValue]
  ring
end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15
open MvPolynomial Astra2.FourStraightNormalizedPolynomialV1
open scoped BigOperators
def zeroSlack (v:Fin 17→ℝ)(i:Fin 17):ℝ := if i=15 then 0 else v i
noncomputable def zeroPairSub (i:Fin 17):MvPolynomial (Fin 17) ℝ :=
  if i=1∨i=2∨i=15 then 0 else X i
noncomputable def zeroPairSpecialize : MvPolynomial (Fin 17) ℝ→+*MvPolynomial (Fin 17) ℝ :=
  MvPolynomial.eval₂Hom C zeroPairSub
lemma zeroPairSpecialize_monomial_clean (e:Fin 17→₀ℕ)(c:ℝ)
    (h1:e 1=0)(h2:e 2=0)(h15:e 15=0) :
    zeroPairSpecialize (monomial e c)=monomial e c := by
  change MvPolynomial.eval₂ C zeroPairSub (monomial e c)=_
  rw [MvPolynomial.eval₂_monomial,monomial_eq]
  rw [Finsupp.prod_fintype e (fun i n=>(zeroPairSub i)^n) (fun _=>pow_zero _),
      Finsupp.prod_fintype e (fun i n=>(X i:MvPolynomial (Fin 17) ℝ)^n) (fun _=>pow_zero _)]
  refine congrArg (fun z : MvPolynomial (Fin 17) ℝ => C c * z) ?_
  apply Finset.prod_congr rfl
  intro i hi
  by_cases a:i=1
  · subst i; simp [h1]
  by_cases b:i=2
  · subst i; simp [h2]
  by_cases c:i=15
  · subst i; simp [h15]
  · simp [zeroPairSub,a,b,c]
lemma zeroPairSpecialize_monomial_dirty (e:Fin 17→₀ℕ)(c:ℝ)
    (i:Fin 17)(hi:i=1∨i=2∨i=15)(he:e i≠0) :
    zeroPairSpecialize (monomial e c)=0 := by
  change MvPolynomial.eval₂ C zeroPairSub (monomial e c)=0
  rw [MvPolynomial.eval₂_monomial,Finsupp.prod_fintype e (fun j n=>(zeroPairSub j)^n) (fun _=>pow_zero _)]
  have Z : (∏ j, (zeroPairSub j)^e j)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zeroPairSub,hi,zero_pow he])
  rw [Z,mul_zero]
lemma zeroPairSpecialize_monomial (e:Fin 17→₀ℕ)(c:ℝ):
    zeroPairSpecialize (monomial e c)=if e 1=0∧e 2=0∧e 15=0 then monomial e c else 0 := by
  by_cases h1:e 1=0
  · by_cases h2:e 2=0
    · by_cases h15:e 15=0
      · simp [h1,h2,h15,zeroPairSpecialize_monomial_clean e c h1 h2 h15]
      · simp [h1,h2,h15,zeroPairSpecialize_monomial_dirty e c 15 (by decide) h15]
    · simp [h1,h2,zeroPairSpecialize_monomial_dirty e c 2 (by decide) h2]
  · simp [h1,zeroPairSpecialize_monomial_dirty e c 1 (by decide) h1]
lemma normWeight_zeroSlack_invariant (v:Fin 17→ℝ)(e:Fin 17→₀ℕ)
    (h15:e 15=0)(h12:min (e 1) (e 2)=0) :
    normWeight (zeroSlack v) e=normWeight v e := by
  have E : (∏ i,(zeroSlack v i)^(e i-take e i))=
      ∏ i,v i^(e i-take e i) := by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h:i=15
    · subst i; simp [h15]
    · simp [zeroSlack,h]
  unfold normWeight
  rw [E]
  simp [zeroSlack,h12]
theorem normLinear_zeroPair_zeroSlack (v:Fin 17→ℝ)(P:MvPolynomial (Fin 17) ℝ):
    normLinear (zeroSlack v) (zeroPairSpecialize P)=normLinear v (zeroPairSpecialize P) := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [zeroPairSpecialize_monomial]
  by_cases h:e 1=0∧e 2=0∧e 15=0
  · rw [if_pos h,normLinear_monomial,normLinear_monomial,
      normWeight_zeroSlack_invariant v e h.2.2 (by simp [h.1,h.2.1])]
  · simp [h]
lemma normLinear_zeroPair_single_zeroSlack (v:Fin 17→ℝ)(P:MvPolynomial (Fin 17) ℝ)
    (j:Fin 17)(hj:j=1∨j=2):
    normLinear (zeroSlack v) (zeroPairSpecialize P*X j)=
      normLinear v (zeroPairSpecialize P*X j) := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  rw [zeroPairSpecialize_monomial]
  by_cases h:e 1=0∧e 2=0∧e 15=0
  · rw [if_pos h]
    unfold X
    rw [monomial_mul,mul_one,normLinear_monomial,normLinear_monomial]
    congr 1
    apply normWeight_zeroSlack_invariant
    · rcases hj with rfl|rfl <;> simp [Finsupp.add_apply,Finsupp.single_apply,h.2.2]
    · rcases hj with rfl|rfl <;> simp [Finsupp.add_apply,Finsupp.single_apply,h.1,h.2.1]
  · simp [h]
lemma normLinear_mul_X0pow (v:Fin 17→ℝ)(P:MvPolynomial (Fin 17) ℝ)(n:ℕ) :
    normLinear v (P*(X 0)^n)=normLinear v P*(v 0)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,←mul_assoc,normLinear_mul_free v _ 0 (by decide) (by decide)
      (by decide) (by decide),ih,pow_succ,mul_assoc]
/-- Exact normalized residual for a mixed diagonal cofactor, whenever the
four entries of the bilinear expansion are free of the selected pair. -/
theorem normLinear_bilinear_cofactor_diffSlack (v:Fin 17→ℝ)(A B C D:MvPolynomial (Fin 17) ℝ) :
    let Q:=zeroPairSpecialize A+
      (zeroPairSpecialize B*X 1)*(X 0)^2+
      (zeroPairSpecialize C*X 2)*(X 0)^2+
      ((zeroPairSpecialize D*(X 0)^4)*X 1)*X 2
    normLinear v Q-normLinear (zeroSlack v) Q=
      normLinear v (zeroPairSpecialize D)*(v 0)^4*v 15 := by
  dsimp only
  simp only [map_add,normLinear_mul_X0pow,normLinear_mul_pair_1_2,
    normLinear_zeroPair_zeroSlack,normLinear_zeroPair_single_zeroSlack _ _ 1 (by decide),
    normLinear_zeroPair_single_zeroSlack _ _ 2 (by decide)]
  have Z0 : zeroSlack v 0=v 0 := rfl
  have Z3 : zeroSlack v 3=v 3 := rfl
  have Z15 : zeroSlack v 15=0 := rfl
  rw [Z0,Z3,Z15]
  ring
def zeroPairVals (v:Fin 17→ℝ)(i:Fin 17):ℝ := if i=1∨i=2∨i=15 then 0 else v i
theorem eval_zeroPairSpecialize (v:Fin 17→ℝ)(P:MvPolynomial (Fin 17) ℝ):
    MvPolynomial.eval v (zeroPairSpecialize P)=MvPolynomial.eval (zeroPairVals v) P := by
  rw [zeroPairSpecialize,MvPolynomial.map_eval₂Hom]
  have C0 : (MvPolynomial.eval v).comp (C : ℝ→+* MvPolynomial (Fin 17) ℝ)=RingHom.id ℝ := by
    ext x; simp
  rw [C0]
  change MvPolynomial.eval (fun i=>MvPolynomial.eval v (zeroPairSub i)) P=_
  have E : (fun i=>MvPolynomial.eval v (zeroPairSub i))=zeroPairVals v := by
    funext i
    by_cases h : i=1∨i=2∨i=15 <;> simp [zeroPairSub,zeroPairVals,h]
  rw [E]
end Astra2.FourStraightNormalizedPolynomialV1.Sector15
end

section
namespace Astra2.BenzenoidTwoDiagonalCofactor
open Matrix
variable {R : Type*} [CommRing R] {n : ℕ}
def diagUnit (i:Fin n) : Fin n→R := fun j=>if j=i then 1 else 0
def diagonalBump (A:Matrix (Fin n) (Fin n) R)(i:Fin n)(x:R) : Matrix (Fin n) (Fin n) R :=
  A.updateRow i (A i + x • diagUnit i)
def unitRow (A:Matrix (Fin n) (Fin n) R)(i:Fin n) : Matrix (Fin n) (Fin n) R :=
  A.updateRow i (diagUnit i)
lemma det_diagonalBump (A:Matrix (Fin n) (Fin n) R)(i:Fin n)(x:R) :
    (diagonalBump A i x).det=A.det+x*(unitRow A i).det := by
  rw [diagonalBump,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,Matrix.det_updateRow_smul]
  rfl
lemma unitRow_diagonalBump_comm (A:Matrix (Fin n) (Fin n) R)(i j:Fin n)(h:i≠j)(x:R) :
    unitRow (diagonalBump A i x) j=diagonalBump (unitRow A j) i x := by
  ext r c
  by_cases hr:r=i
  · subst r
    simp [unitRow,diagonalBump,Matrix.updateRow_apply,h,Ne.symm h]
  · by_cases hrj:r=j
    · subst r
      simp [unitRow,diagonalBump,Matrix.updateRow_apply,h,Ne.symm h]
    · simp [unitRow,diagonalBump,Matrix.updateRow_apply,hr,hrj]
/-- Exact two-diagonal perturbation: the mixed coefficient is the
determinant with the two corresponding rows replaced by unit rows. -/
theorem det_two_diagonal_bumps (A:Matrix (Fin n) (Fin n) R)(i j:Fin n)(h:i≠j)(x y:R) :
    (diagonalBump (diagonalBump A i x) j y).det=
      A.det+x*(unitRow A i).det+y*(unitRow A j).det+x*y*(unitRow (unitRow A j) i).det := by
  rw [det_diagonalBump,det_diagonalBump,unitRow_diagonalBump_comm A i j h x,det_diagonalBump]
  ring
end Astra2.BenzenoidTwoDiagonalCofactor
end

section
namespace Astra2.BenzenoidTwoDiagonalCofactor
open Matrix
open scoped BigOperators
variable {R : Type*} [CommRing R]
lemma det_unitRow_minor {n:ℕ}(A:Matrix (Fin (n+1)) (Fin (n+1)) R)(i:Fin (n+1)):
    (unitRow A i).det=(A.submatrix i.succAbove i.succAbove).det := by
  have E : (unitRow A i).submatrix i.succAbove i.succAbove=
      A.submatrix i.succAbove i.succAbove := by
    ext r c
    simp [unitRow,Matrix.submatrix_apply,Matrix.updateRow_apply,Fin.succAbove_ne]
  rw [Matrix.det_succ_row _ i,Finset.sum_eq_single i]
  · have S : (-1:R)^(i.val+i.val)=1 := by
      rw [←two_mul,pow_mul]
      norm_num
    simp [unitRow,diagUnit,S,E]
  · intro j hj hji
    simp [unitRow,diagUnit,hji]
  · simp
theorem det_sector15_unitRows_minor (A:Matrix (Fin 12) (Fin 12) R):
    (unitRow (unitRow A 7) 5).det=
      (A.submatrix ![0,1,2,3,4,6,8,9,10,11] ![0,1,2,3,4,6,8,9,10,11]).det := by
  rw [det_unitRow_minor]
  have E : (unitRow A 7).submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove=
    unitRow (A.submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove) (6:Fin 11) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [E,det_unitRow_minor]
  have F : (A.submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove).submatrix
      (6:Fin 11).succAbove (6:Fin 11).succAbove=
      A.submatrix ![0,1,2,3,4,6,8,9,10,11] ![0,1,2,3,4,6,8,9,10,11] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [F]
end Astra2.BenzenoidTwoDiagonalCofactor
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
noncomputable def baseMatrix (θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ):=(let I:=C Complex.I;let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e j (s:ℤ):=C (Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+0+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+0+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
end Astra2.FourStraightNormalizedPolynomialV1.Sector15
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
lemma polyMatrix_bumps_row0 (θ:Fin 6→ℝ)(b:Fin 10) :
    (polyMatrix θ) 0 b=(diagonalBump (diagonalBump (baseMatrix θ) 4 (X 0^2*X 1)) 6 (X 0^2*X 2)) 0 b := by
  fin_cases b <;> simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,Matrix.of_apply] <;> ring
lemma polyMatrix_bumps_row1 (θ:Fin 6→ℝ)(b:Fin 10) :
    (polyMatrix θ) 1 b=(diagonalBump (diagonalBump (baseMatrix θ) 4 (X 0^2*X 1)) 6 (X 0^2*X 2)) 1 b := by
  fin_cases b <;> simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,Matrix.of_apply] <;> ring
lemma polyMatrix_bumps_row2 (θ:Fin 6→ℝ)(b:Fin 10) :
    (polyMatrix θ) 2 b=(diagonalBump (diagonalBump (baseMatrix θ) 4 (X 0^2*X 1)) 6 (X 0^2*X 2)) 2 b := by
  fin_cases b <;> simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,Matrix.of_apply] <;> ring
end Astra2.FourStraightNormalizedPolynomialV1.Sector15
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
lemma polyMatrix_bumps_row3 (θ:Fin 6→ℝ)(b:Fin 10) :
    (polyMatrix θ) 3 b=(diagonalBump (diagonalBump (baseMatrix θ) 4 (X 0^2*X 1)) 6 (X 0^2*X 2)) 3 b := by
  fin_cases b <;> simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,Matrix.of_apply] <;> ring
lemma polyMatrix_bumps_row4 (θ:Fin 6→ℝ)(b:Fin 10) :
    (polyMatrix θ) 4 b=(diagonalBump (diagonalBump (baseMatrix θ) 4 (X 0^2*X 1)) 6 (X 0^2*X 2)) 4 b := by
  fin_cases b <;> simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,Matrix.of_apply] <;> ring
lemma polyMatrix_bumps_row5 (θ:Fin 6→ℝ)(b:Fin 10) :
    (polyMatrix θ) 5 b=(diagonalBump (diagonalBump (baseMatrix θ) 4 (X 0^2*X 1)) 6 (X 0^2*X 2)) 5 b := by
  fin_cases b <;> simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,Matrix.of_apply] <;> ring
end Astra2.FourStraightNormalizedPolynomialV1.Sector15
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
lemma polyMatrix_bumps_row6 (θ:Fin 6→ℝ)(b:Fin 10) :
    (polyMatrix θ) 6 b=(diagonalBump (diagonalBump (baseMatrix θ) 4 (X 0^2*X 1)) 6 (X 0^2*X 2)) 6 b := by
  fin_cases b <;> simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,Matrix.of_apply] <;> ring
lemma polyMatrix_bumps_row7 (θ:Fin 6→ℝ)(b:Fin 10) :
    (polyMatrix θ) 7 b=(diagonalBump (diagonalBump (baseMatrix θ) 4 (X 0^2*X 1)) 6 (X 0^2*X 2)) 7 b := by
  fin_cases b <;> simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,Matrix.of_apply] <;> ring
lemma polyMatrix_bumps_row8 (θ:Fin 6→ℝ)(b:Fin 10) :
    (polyMatrix θ) 8 b=(diagonalBump (diagonalBump (baseMatrix θ) 4 (X 0^2*X 1)) 6 (X 0^2*X 2)) 8 b := by
  fin_cases b <;> simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,Matrix.of_apply] <;> ring
end Astra2.FourStraightNormalizedPolynomialV1.Sector15
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
lemma polyMatrix_bumps_row9 (θ:Fin 6→ℝ)(b:Fin 10) :
    (polyMatrix θ) 9 b=(diagonalBump (diagonalBump (baseMatrix θ) 4 (X 0^2*X 1)) 6 (X 0^2*X 2)) 9 b := by
  fin_cases b <;> simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,Matrix.of_apply] <;> ring
end Astra2.FourStraightNormalizedPolynomialV1.Sector15
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
theorem polyMatrix_bumps (θ:Fin 6→ℝ):
    polyMatrix θ=diagonalBump (diagonalBump (baseMatrix θ) 4 (X 0^2*X 1)) 6 (X 0^2*X 2) := by
  apply Matrix.ext
  intro a b
  fin_cases a
  · exact polyMatrix_bumps_row0 θ b
  · exact polyMatrix_bumps_row1 θ b
  · exact polyMatrix_bumps_row2 θ b
  · exact polyMatrix_bumps_row3 θ b
  · exact polyMatrix_bumps_row4 θ b
  · exact polyMatrix_bumps_row5 θ b
  · exact polyMatrix_bumps_row6 θ b
  · exact polyMatrix_bumps_row7 θ b
  · exact polyMatrix_bumps_row8 θ b
  · exact polyMatrix_bumps_row9 θ b
theorem polyMatrix_det (θ:Fin 6→ℝ):
    (polyMatrix θ).det=(baseMatrix θ).det+
      (X 0^2*X 1)*(unitRow (baseMatrix θ) 4).det+
      (X 0^2*X 2)*(unitRow (baseMatrix θ) 6).det+
      (X 0^2*X 1)*(X 0^2*X 2)*(unitRow (unitRow (baseMatrix θ) 6) 4).det := by
  rw [polyMatrix_bumps,det_two_diagonal_bumps _ 4 6 (by decide)]
end Astra2.FourStraightNormalizedPolynomialV1.Sector15
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
private lemma baseMatrix_eval_zeroPair_row0 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(b:Fin 10) :
    ((baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))) 0 b=((baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 0 b := by
  fin_cases b <;> simp [baseMatrix,zeroPairVals,Matrix.map_apply,Matrix.of_apply]
private lemma baseMatrix_eval_zeroPair_row1 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(b:Fin 10) :
    ((baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))) 1 b=((baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 1 b := by
  fin_cases b <;> simp [baseMatrix,zeroPairVals,Matrix.map_apply,Matrix.of_apply]
private lemma baseMatrix_eval_zeroPair_row2 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(b:Fin 10) :
    ((baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))) 2 b=((baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 2 b := by
  fin_cases b <;> simp [baseMatrix,zeroPairVals,Matrix.map_apply,Matrix.of_apply]
private lemma baseMatrix_eval_zeroPair_row3 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(b:Fin 10) :
    ((baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))) 3 b=((baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 3 b := by
  fin_cases b <;> simp [baseMatrix,zeroPairVals,Matrix.map_apply,Matrix.of_apply]
private lemma baseMatrix_eval_zeroPair_row4 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(b:Fin 10) :
    ((baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))) 4 b=((baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 4 b := by
  fin_cases b <;> simp [baseMatrix,zeroPairVals,Matrix.map_apply,Matrix.of_apply]
private lemma baseMatrix_eval_zeroPair_row5 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(b:Fin 10) :
    ((baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))) 5 b=((baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 5 b := by
  fin_cases b <;> simp [baseMatrix,zeroPairVals,Matrix.map_apply,Matrix.of_apply]
private lemma baseMatrix_eval_zeroPair_row6 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(b:Fin 10) :
    ((baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))) 6 b=((baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 6 b := by
  fin_cases b <;> simp [baseMatrix,zeroPairVals,Matrix.map_apply,Matrix.of_apply]
private lemma baseMatrix_eval_zeroPair_row7 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(b:Fin 10) :
    ((baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))) 7 b=((baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 7 b := by
  fin_cases b <;> simp [baseMatrix,zeroPairVals,Matrix.map_apply,Matrix.of_apply]
private lemma baseMatrix_eval_zeroPair_row8 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(b:Fin 10) :
    ((baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))) 8 b=((baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 8 b := by
  fin_cases b <;> simp [baseMatrix,zeroPairVals,Matrix.map_apply,Matrix.of_apply]
private lemma baseMatrix_eval_zeroPair_row9 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(b:Fin 10) :
    ((baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))) 9 b=((baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))) 9 b := by
  fin_cases b <;> simp [baseMatrix,zeroPairVals,Matrix.map_apply,Matrix.of_apply]
theorem baseMatrix_eval_zeroPair (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    (baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))=
      (baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ))) := by
  apply Matrix.ext
  intro a b
  fin_cases a
  · exact baseMatrix_eval_zeroPair_row0 v θ b
  · exact baseMatrix_eval_zeroPair_row1 v θ b
  · exact baseMatrix_eval_zeroPair_row2 v θ b
  · exact baseMatrix_eval_zeroPair_row3 v θ b
  · exact baseMatrix_eval_zeroPair_row4 v θ b
  · exact baseMatrix_eval_zeroPair_row5 v θ b
  · exact baseMatrix_eval_zeroPair_row6 v θ b
  · exact baseMatrix_eval_zeroPair_row7 v θ b
  · exact baseMatrix_eval_zeroPair_row8 v θ b
  · exact baseMatrix_eval_zeroPair_row9 v θ b
lemma map_unitRow_cofactor {R S:Type*} [CommRing R] [CommRing S]
    (f:R→+*S){n:ℕ}(A:Matrix (Fin n) (Fin n) R)(i:Fin n):
    (unitRow A i).map f=unitRow (A.map f) i := by
  apply Matrix.ext
  intro r c
  by_cases hr:r=i
  · subst r
    simp [unitRow,diagUnit,Matrix.map_apply,Matrix.updateRow_apply]
  · simp [unitRow,Matrix.map_apply,Matrix.updateRow_apply,hr]
lemma eval_polyRealPart_det_gap (v:Fin 17→ℝ)
    (A B:Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ)):
    MvPolynomial.eval v (polyRealPart (A.det-B.det))=
      ((A.map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det -
        (B.map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re := by
  rw [eval_polyRealPart,map_sub,RingHom.map_det,RingHom.map_det] <;> rfl
lemma zeroPairSpecialize_realDetGap (A B:Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ))
    (hA:∀v:Fin 17→ℝ,(A.map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ))))=
      A.map (MvPolynomial.eval (fun i=>(v i:ℂ))))
    (hB:∀v:Fin 17→ℝ,(B.map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ))))=
      B.map (MvPolynomial.eval (fun i=>(v i:ℂ)))) :
    zeroPairSpecialize (polyRealPart (A.det-B.det))=polyRealPart (A.det-B.det) := by
  apply MvPolynomial.funext
  intro v
  rw [eval_zeroPairSpecialize,eval_polyRealPart_det_gap,eval_polyRealPart_det_gap,hA v,hB v]
end Astra2.FourStraightNormalizedPolynomialV1.Sector15
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
noncomputable def rowChoice (j:Fin 4)(A:Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ)) :=
  if j=0 then A else if j=1 then unitRow A 4 else if j=2 then unitRow A 6
  else unitRow (unitRow A 6) 4
noncomputable def coefficient (θ:Fin 6→ℝ)(j:Fin 4):MvPolynomial (Fin 17) ℝ :=
  polyRealPart ((rowChoice j (baseMatrix 0)).det-(rowChoice j (baseMatrix θ)).det)
lemma rowChoice_map_zeroPair (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 4):
  (rowChoice j (baseMatrix θ)).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))=
    (rowChoice j (baseMatrix θ)).map (MvPolynomial.eval (fun i=>(v i:ℂ))) := by
  unfold rowChoice
  split
  · exact baseMatrix_eval_zeroPair v θ
  · split
    · simp only [map_unitRow_cofactor,baseMatrix_eval_zeroPair]
    · split <;> simp only [map_unitRow_cofactor,baseMatrix_eval_zeroPair]
lemma coefficient_specialize (θ:Fin 6→ℝ)(j:Fin 4):
    zeroPairSpecialize (coefficient θ j)=coefficient θ j := by
  exact zeroPairSpecialize_realDetGap _ _ (fun v=>rowChoice_map_zeroPair v 0 j)
    (fun v=>rowChoice_map_zeroPair v θ j)
theorem realGap_bilinear (θ:Fin 6→ℝ):
    realGap θ=zeroPairSpecialize (coefficient θ 0)+
      (zeroPairSpecialize (coefficient θ 1)*X 1)*(X 0)^2+
      (zeroPairSpecialize (coefficient θ 2)*X 2)*(X 0)^2+
      ((zeroPairSpecialize (coefficient θ 3)*(X 0)^4)*X 1)*X 2 := by
  simp only [coefficient_specialize]
  change polyRealPart (gap θ)=_
  rw [gap,polyMatrix_det 0,polyMatrix_det θ]
  have E : (baseMatrix 0).det+X 0^2*X 1*(unitRow (baseMatrix 0) 4).det+
      X 0^2*X 2*(unitRow (baseMatrix 0) 6).det+
      X 0^2*X 1*(X 0^2*X 2)*(unitRow (unitRow (baseMatrix 0) 6) 4).det-
      ((baseMatrix θ).det+X 0^2*X 1*(unitRow (baseMatrix θ) 4).det+
      X 0^2*X 2*(unitRow (baseMatrix θ) 6).det+
      X 0^2*X 1*(X 0^2*X 2)*(unitRow (unitRow (baseMatrix θ) 6) 4).det)=
    (baseMatrix 0).det-(baseMatrix θ).det+
      (((unitRow (baseMatrix 0) 4).det-(unitRow (baseMatrix θ) 4).det)*X 1)*(X 0)^2+
      (((unitRow (baseMatrix 0) 6).det-(unitRow (baseMatrix θ) 6).det)*X 2)*(X 0)^2+
      ((((unitRow (unitRow (baseMatrix 0) 6) 4).det-
      (unitRow (unitRow (baseMatrix θ) 6) 4).det)*(X 0)^4)*X 1)*X 2 := by ring
  rw [E]
  simp only [polyRealPart_add,polyRealPart_mul_X,polyRealPart_mul_Xpow]
  rfl
theorem normalized_actual_cofactor (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    normLinear v (realGap θ)-normLinear (zeroSlack v) (realGap θ)=
      normLinear v (coefficient θ 3)*(v 0)^4*v 15 := by
  rw [realGap_bilinear]
  exact (normLinear_bilinear_cofactor_diffSlack v (coefficient θ 0) (coefficient θ 1)
    (coefficient θ 2) (coefficient θ 3)).trans (by rw [coefficient_specialize])
end Astra2.FourStraightNormalizedPolynomialV1.Sector15
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
noncomputable def minor (θ:Fin 6→ℝ):Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 17) ℂ) :=
  (polyMatrix θ).submatrix ![0,1,2,3,5,7,8,9] ![0,1,2,3,5,7,8,9]
lemma base_minor (θ:Fin 6→ℝ): (baseMatrix θ).submatrix ![0,1,2,3,5,7,8,9] ![0,1,2,3,5,7,8,9]=minor θ := by
  apply Matrix.ext
  intro a b
  let r : Fin 8→Fin 10 := ![0,1,2,3,5,7,8,9]
  have h4 : r a ≠ 4 := by fin_cases a <;> decide
  have h6 : r a ≠ 6 := by fin_cases a <;> decide
  change baseMatrix θ (r a) (r b)=polyMatrix θ (r a) (r b)
  rw [polyMatrix_bumps]
  simp [diagonalBump,Matrix.updateRow_apply,h4,h6]
theorem det_unitRows_minor {R:Type*}[CommRing R](A:Matrix (Fin 10) (Fin 10) R):
    (unitRow (unitRow A 6) 4).det=(A.submatrix ![0,1,2,3,5,7,8,9] ![0,1,2,3,5,7,8,9]).det := by
  rw [det_unitRow_minor]
  have E : (unitRow A 6).submatrix (4:Fin 10).succAbove (4:Fin 10).succAbove=
    unitRow (A.submatrix (4:Fin 10).succAbove (4:Fin 10).succAbove) (5:Fin 9) := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [E,det_unitRow_minor]
  have F : (A.submatrix (4:Fin 10).succAbove (4:Fin 10).succAbove).submatrix
      (5:Fin 9).succAbove (5:Fin 9).succAbove=A.submatrix ![0,1,2,3,5,7,8,9] ![0,1,2,3,5,7,8,9] := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [F]
theorem coefficient_three_minor (θ:Fin 6→ℝ):
    coefficient θ 3=polyRealPart ((minor 0).det-(minor θ).det) := by
  change polyRealPart ((unitRow (unitRow (baseMatrix 0) 6) 4).det-
    (unitRow (unitRow (baseMatrix θ) 6) 4).det)=_
  rw [det_unitRows_minor,det_unitRows_minor,base_minor,base_minor]
end Astra2.FourStraightNormalizedPolynomialV1.Sector15
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped Matrix BigOperators
lemma normalized_cofactor_split_sum (v:Fin 17→ℝ)(p:MvPolynomial (Fin 17) ℂ):
    normLinear v (polyRealPart p)=∑ e∈p.support,(p.coeff e).re*normWeight v e := by
  rw [polyRealPart,map_sum]
  simp only [normLinear_monomial]
theorem actual_historical_cofactor_identity : Astra2.OriginalStraightSector15CofactorFacts.H1 := by
  intro v φ
  let w (i:Fin 17):ℝ := if i=16 then 0 else v i
  have E : zeroSlack w=(fun i=>if i=15∨i=16 then 0 else v i) := by
    funext i
    by_cases h:i=15 <;> by_cases h':i=16 <;> simp [zeroSlack,w,h,h']
  have T:=normalized_actual_cofactor w φ
  rw [coefficient_three_minor,normalized_cofactor_split_sum,realGap,normalized_cofactor_split_sum,
    normalized_cofactor_split_sum,E] at T
  exact T
end Astra2.FourStraightNormalizedPolynomialV1.Sector15
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior

/-- Each physical debt is paid by a literal list of angular charges. -/
theorem expCharges_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : ExpTerm n m) (a : List ExpCharge)
    (h : ∀ x∈a,expChargeValid p d.lower d.cap d.unbounded k x) :
    (((a.map expChargeAmount).sum:ℚ):ℝ)*expTermValue d.v θ k≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (a.flatMap expChargeCosts) := by
  induction a with
  | nil => simp [expCostsValue]
  | cons x a ih =>
    have H := expChargeValid_sound d θ p k x (h x (by simp))
    have G := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,expCostsValue_append,Rat.cast_add]
    rw [add_mul]
    exact add_le_add H G

structure ExpDebt where
  index : ℕ
  charges : List ExpCharge

def expDebtAmount (a : ExpDebt) : ℚ := (a.charges.map expChargeAmount).sum
def expDebtCosts (a : ExpDebt) : ExpCosts := a.charges.flatMap expChargeCosts

/-- Independent debt pages may be joined without repeating any scalar
ratio or angle check. -/
theorem expDebtBook_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p k : ℕ→ExpTerm n m) (a : List ExpDebt)
    (h : ∀ e∈a,∀ x∈e.charges,expChargeValid p d.lower d.cap d.unbounded (k e.index) x) :
    expCostsValue (fun i=>expTermValue d.v θ (k i)) (a.map (fun e=>(e.index,expDebtAmount e)))≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (a.flatMap expDebtCosts) := by
  induction a with
  | nil => simp [expCostsValue]
  | cons e a ih =>
    simp only [List.map_cons,List.flatMap_cons,expCostsValue_cons,expCostsValue_append]
    exact add_le_add (expCharges_sound d θ p (k e.index) e.charges (h e (by simp)))
      (ih (fun f hf=>h f (List.mem_cons_of_mem _ hf)))

lemma expCostsValue_perm (v : ℕ→ℝ) {a b : ExpCosts} (h : a.Perm b) :
    expCostsValue v a=expCostsValue v b := by
  unfold expCostsValue
  exact (h.map _).sum_eq

/-- Collapse adjacent payments at the same actual donor, exactly over ℚ. -/
def expCostsCollapseAux (p : ℕ×ℚ) : ExpCosts→ExpCosts
  | []=>[p]
  | q::qs=>if p.1=q.1 then expCostsCollapseAux (p.1,p.2+q.2) qs
    else p::expCostsCollapseAux q qs

def expCostsCollapse : ExpCosts→ExpCosts
  | []=>[]
  | p::ps=>expCostsCollapseAux p ps

lemma expCostsCollapseAux_sound (v : ℕ→ℝ) (p : ℕ×ℚ) (a : ExpCosts) :
    expCostsValue v (expCostsCollapseAux p a)=expCostsValue v (p::a) := by
  induction a generalizing p with
  | nil => rfl
  | cons q a ih =>
    unfold expCostsCollapseAux
    by_cases h : p.1=q.1
    · rw [if_pos h,ih]
      simp only [expCostsValue_cons,Prod.fst,Prod.snd,Rat.cast_add,h]
      ring
    · rw [if_neg h,expCostsValue_cons,ih]
      rfl

lemma expCostsCollapse_sound (v : ℕ→ℝ) (a : ExpCosts) :
    expCostsValue v (expCostsCollapse a)=expCostsValue v a := by
  cases a with
  | nil => rfl
  | cons p a => exact expCostsCollapseAux_sound v p a

def expCostsSortedCompact (a : ExpCosts) : ExpCosts :=
  expCostsCollapse (a.mergeSort (fun p q=>p.1≤q.1))

lemma expCostsSortedCompact_sound (v : ℕ→ℝ) (a : ExpCosts) :
    expCostsValue v (expCostsSortedCompact a)=expCostsValue v a := by
  rw [expCostsSortedCompact,expCostsCollapse_sound]
  exact expCostsValue_perm v (List.mergeSort_perm _ _)

/-- Equality of an exact compact payment book plus nonnegative unused
capacity with the original coefficient list verifies no donor overspent. -/
theorem expCostsBudget_sound (v : ℕ→ℝ) (pay spare capacity : ExpCosts)
    (hv : ∀ i,0≤v i) (hs : ∀ p∈spare,0≤p.2)
    (h : expCostsSortedCompact (pay++spare)=capacity) :
    expCostsValue v pay≤expCostsValue v capacity := by
  have H := expCostsSortedCompact_sound v (pay++spare)
  rw [h,expCostsValue_append] at H
  rw [H]
  exact le_add_of_nonneg_right (expCostsValue_nonneg v spare hv hs)

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidTwoAdjacent

open Matrix

/-- Literal four-by-four determinant expansion, used to authenticate the exact
    four-terminal Fourier gap table. -/
theorem det_four_literal (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
    M 0 0*(M 1 1*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 1*M 3 3-M 2 3*M 3 1)+M 1 3*(M 2 1*M 3 2-M 2 2*M 3 1)) -
    M 0 1*(M 1 0*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 2-M 2 2*M 3 0)) +
    M 0 2*(M 1 0*(M 2 1*M 3 3-M 2 3*M 3 1)-M 1 1*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 1-M 2 1*M 3 0)) -
    M 0 3*(M 1 0*(M 2 1*M 3 2-M 2 2*M 3 1)-M 1 1*(M 2 0*M 3 2-M 2 2*M 3 0)+M 1 2*(M 2 0*M 3 1-M 2 1*M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove] <;> ring


end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_0 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) := by
  calc
    _ = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + (((d1 * (d2 * (e ^ 2))) * (v*V-1)) + ((((d1 * d3) * ((J ^ 2) * (g ^ 2))) * (y*Y-1)) + (((((((-2) * d1) * (e * (c ^ 2))) + (((V * d1) * (e * (c ^ 2))) + ((d1 * e) * (v * (c ^ 2))))) + ((((-2) * c) * (d1 * (d3 * g))) + ((((-2) * c) * (d1 * (e * g))) + ((2 * a) * (c * (d1 * g)))))) + ((((Y * c) * (d1 * (d3 * g))) + (((c * d1) * (d3 * (g * y))) + (((-1) * (Y * a)) * (c * (d1 * g))))) + ((((-1) * (a * c)) * (d1 * (g * y))) + (((V * (c * d1)) * (e * (g * y))) + ((Y * (c * d1)) * (e * (g * v))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_1 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f)))))))))))) = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) := by
  calc
    _ = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) + ((((((-1) * ((a ^ 2) * (b ^ 2))) + (d3 * (d4 * (b ^ 2)))) + (((V * a) * (e * (b ^ 2))) + (((a * e) * (v * (b ^ 2))) + (((-1) * V) * (v * ((b ^ 2) * (e ^ 2))))))) * (z*Z-1)) + ((((((-1) * ((a ^ 2) * (e ^ 2))) + ((-1) * ((b ^ 2) * (e ^ 2)))) + (((Z * a) * (b * (e ^ 2))) + ((a * b) * (z * (e ^ 2))))) * (v*V-1)) + (((((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (d4 * (c ^ 2)))) + ((((-1) * c) * (f * (a ^ 2))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * f) * (g * (a ^ 2)))))) + (((((-2) * b) * (e * (c ^ 2))) + (((2 * a) * (b * (c ^ 2))) + ((2 * a) * (e * (c ^ 2))))) + (((W * c) * (f * (a ^ 2))) + (((a * b) * (c * f)) + ((a * b) * (c * g)))))) + (((((a * b) * (f * g)) + ((a * c) * (d3 * g))) + (((a * c) * (d4 * f)) + (((a * c) * (e * f)) + ((a * c) * (e * g))))) + ((((a * e) * (f * g)) + (((b * d3) * (z * (c ^ 2))) + ((b * d4) * (z * (c ^ 2))))) + (((c * g) * (y * (a ^ 2))) + ((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * a) * (e * (v * (c ^ 2))))))))) + (((((((-1) * b) * (c * (d3 * g))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + ((((-1) * b) * (c * (e * g))) + (((-1) * b) * (e * (f * g)))))) + (((((-2) * a) * (b * (z * (c ^ 2)))) + (((V * b) * (e * (z * (c ^ 2)))) + ((W * f) * (g * (y * (a ^ 2)))))) + (((b * e) * (v * (z * (c ^ 2)))) + ((((-1) * (W * a)) * (c * (d4 * f))) + (((-1) * (a * c)) * (d3 * (g * y))))))) + (((((W * (b * c)) * (d4 * (f * z))) + ((b * (c * d3)) * (g * (y * z)))) + ((((-1) * (V * W)) * ((a * c) * (e * f))) + ((((-1) * (V * a)) * ((c * e) * (g * y))) + (((-1) * (W * a)) * ((b * c) * (f * z)))))) + (((((-1) * (a * b)) * ((c * g) * (y * z))) + (((V * (W * b)) * ((c * e) * (f * z))) + ((V * (b * c)) * ((e * g) * (y * z))))) + (((((-1) * V) * (W * a)) * ((e * f) * (g * y))) + (((((-1) * W) * (a * b)) * ((f * g) * (y * z))) + (((V * W) * (b * e)) * ((f * g) * (y * z))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_2 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) := by
  calc
    _ = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (f ^ 2))) + ((d2 * d4) * ((J ^ 2) * (f ^ 2)))) + ((((-1) * (Y * c)) * (g * ((J ^ 4) * (f ^ 2)))) + ((((-1) * (Y * y)) * ((J ^ 4) * ((f ^ 2) * (g ^ 2)))) + (((-1) * (c * g)) * (y * ((J ^ 4) * (f ^ 2))))))) * (w*W-1)) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (g ^ 2))) + (((-1) * (J ^ 4)) * ((f ^ 2) * (g ^ 2)))) + ((((-1) * (W * c)) * (f * ((J ^ 4) * (g ^ 2)))) + (((-1) * (c * f)) * (w * ((J ^ 4) * (g ^ 2)))))) * (y*Y-1)) + (((((((((-1) * (f * (c ^ 3))) + ((-1) * (g * (c ^ 3)))) + ((W * (f * (c ^ 3))) + (Y * (g * (c ^ 3))))) + (((a * (b * (c ^ 2))) + (a * (e * (c ^ 2)))) + ((f * ((J ^ 2) * (c ^ 3))) + ((g * ((J ^ 2) * (c ^ 3))) + (((-1) * b) * (d4 * (c ^ 2))))))) + ((((((-1) * b) * (e * (c ^ 2))) + (((-1) * c) * (f * (a ^ 2)))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * d2) * (e * (c ^ 2))))) + (((((-1) * f) * (g * (a ^ 2))) + (((-3) * f) * (g * (c ^ 2)))) + ((((-2) * c) * (f * (g ^ 2))) + ((((-2) * c) * (g * (f ^ 2))) + ((W * c) * (f * (g ^ 2)))))))) + ((((((Y * c) * (g * (a ^ 2))) + ((Y * c) * (g * (f ^ 2)))) + (((Z * b) * (d4 * (c ^ 2))) + ((a * b) * (c * f)))) + ((((a * b) * (c * g)) + ((a * b) * (f * g))) + (((a * c) * (d2 * f)) + (((a * c) * (d4 * f)) + ((a * c) * (e * f)))))) + (((((a * c) * (e * g)) + ((a * e) * (f * g))) + (((c * f) * (w * (a ^ 2))) + ((c * f) * (w * (g ^ 2))))) + ((((c * g) * (y * (f ^ 2))) + ((d2 * e) * (v * (c ^ 2)))) + ((((-1) * W) * (f * ((J ^ 2) * (c ^ 3)))) + ((((-1) * Y) * (g * ((J ^ 2) * (c ^ 3)))) + (((-1) * Z) * (a * (b * (c ^ 2)))))))))) + ((((((((-1) * a) * (e * (v * (c ^ 2)))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + (((-1) * b) * (c * (e * g))))) + (((((-1) * b) * (e * (f * g))) + (((-1) * c) * (d2 * (e * f)))) + ((((-2) * c) * (d2 * (d4 * f))) + (((2 * c) * (f * ((J ^ 2) * (g ^ 2)))) + ((2 * c) * (g * ((J ^ 2) * (f ^ 2)))))))) + (((((3 * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((W * Y) * (f * (g * (c ^ 2))))) + (((W * c) * (d2 * (d4 * f))) + ((W * f) * (g * (y * (c ^ 2)))))) + ((((Y * f) * (g * (w * (a ^ 2)))) + ((Y * f) * (g * (w * (c ^ 2))))) + (((Z * b) * (e * (v * (c ^ 2)))) + (((c * d2) * (d4 * (f * w))) + (((-1) * (W * c)) * (f * ((J ^ 2) * (g ^ 2))))))))) + (((((((-1) * (Y * c)) * (g * ((J ^ 2) * (f ^ 2)))) + (((-1) * (a * c)) * (d2 * (f * w)))) + ((((-1) * (a * c)) * (d4 * (f * w))) + (((-1) * (c * f)) * (w * ((J ^ 2) * (g ^ 2)))))) + (((((-1) * (c * g)) * (y * ((J ^ 2) * (f ^ 2)))) + ((Z * (b * c)) * (d4 * (f * w)))) + (((c * (d2 * e)) * (f * (v * w))) + ((((-1) * (W * Y)) * ((f * g) * ((J ^ 2) * (c ^ 2)))) + (((-1) * (W * f)) * ((g * y) * ((J ^ 2) * (c ^ 2)))))))) + ((((((-1) * (Y * Z)) * ((a * b) * (c * g))) + (((-1) * (Y * a)) * ((c * e) * (g * v)))) + ((((-1) * (Y * f)) * ((g * w) * ((J ^ 2) * (c ^ 2)))) + ((((-1) * (Z * a)) * ((b * c) * (f * w))) + (((-1) * (a * c)) * ((e * f) * (v * w)))))) + ((((Y * (Z * b)) * ((c * e) * (g * v))) + ((Z * (b * c)) * ((e * f) * (v * w)))) + (((((-1) * Y) * (Z * a)) * ((b * f) * (g * w))) + (((((-1) * Y) * (a * e)) * ((f * g) * (v * w))) + (((Y * Z) * (b * e)) * ((f * g) * (v * w)))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_3 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))) = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) := by
  calc
    _ = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) + ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (a * (b * (c ^ 2))))) + (((a * (e * (c ^ 2))) + (f * (g * (c ^ 2)))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3)))))) + ((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (e * (c ^ 2)))) + ((((-1) * d2) * (e * (c ^ 2))) + (((-1) * f) * ((J ^ 2) * (c ^ 3))))) + (((((-1) * g) * ((J ^ 2) * (c ^ 3))) + ((V * d2) * (e * (c ^ 2)))) + (((W * f) * ((J ^ 2) * (c ^ 3))) + ((Y * g) * ((J ^ 2) * (c ^ 3))))))) + (((((Z * b) * (d3 * (c ^ 2))) + (((a * c) * (d2 * f)) + ((a * c) * (d3 * g)))) + (((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * Z) * (a * (b * (c ^ 2))))) + ((((-1) * b) * (c * (d3 * g))) + (((-1) * c) * (d2 * (e * f)))))) + ((((((-1) * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((V * Z) * (b * (e * (c ^ 2))))) + ((((-1) * (W * Y)) * (f * (g * (c ^ 2)))) + (((-1) * (W * a)) * (c * (d2 * f))))) + (((((-1) * (Y * a)) * (c * (d3 * g))) + ((V * (W * c)) * (d2 * (e * f)))) + (((W * (Y * f)) * (g * ((J ^ 2) * (c ^ 2)))) + ((Y * (Z * b)) * (c * (d3 * g)))))))) * (J^2+1)) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix

/-- Join the independently checked four exact pages. -/
theorem four_terminal_fourier (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (!![d1, a - b, -J * (c + f), -J * c;
      a - b, d2, -J * c, -J * (c + g);
      -J * (c + f), -J * c, d3, a - e;
      -J * c, -J * (c + g), a - e, d4] : Matrix (Fin 4) (Fin 4) ℂ).det -
    (!![d1, a - b * z, -J * (c + f * w), -J * c;
      -Z * b + a, d2, -J * c, -J * (c + g * y);
      -J * (W * f + c), -J * c, d3, a - e * v;
      -J * c, -J * (Y * g + c), -V * e + a, d4] : Matrix (Fin 4) (Fin 4) ℂ).det =
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * (2 - y - Y) +
    (f * g * (a ^ 2 + c ^ 2)) * (2 - Y * w - W * y) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * (2 - w - W) +
    (-c * e * g * (a - d1)) * (2 - Y * v - V * y) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * (2 - v - V) +
    (-a * e * f * g) * (2 - Y * v * w - V * W * y) +
    (-c * e * f * (a - d2)) * (2 - v * w - V * W) +
    (b * c * e * f) * (2 - V * W * z - Z * v * w) +
    (b * e * f * g) * (2 - V * W * y * z - Y * Z * v * w) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - V * z - Z * v) +
    (b * c * e * g) * (2 - V * y * z - Y * Z * v) +
    (-b * c * f * (a - d4)) * (2 - W * z - Z * w) +
    (-a * b * f * g) * (2 - W * y * z - Y * Z * w) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * (2 - z - Z) +
    (-b * c * g * (a - d3)) * (2 - y * z - Y * Z) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - v * z - V * Z) := by
  rw [det_four_literal,det_four_literal]
  change ( (d1)*((d2)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))+(-J * (c + g))*((-J * c)*(a - e)-(d3)*(-J * (c + g)))) - (a - b)*((a - b)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(a - e)-(d3)*(-J * c))) + (-J * (c + f))*((a - b)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))-(d2)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c))) - (-J * c)*((a - b)*((-J * c)*(a - e)-(d3)*(-J * (c + g)))-(d2)*((-J * (c + f))*(a - e)-(d3)*(-J * c))+(-J * c)*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c)))) - ( (d1)*((d2)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))+(-J * (c + g * y))*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))) - (a - b * z)*((-Z * b + a)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))) + (-J * (c + f * w))*((-Z * b + a)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c))) - (-J * c)*((-Z * b + a)*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))+(-J * c)*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c)))) = _
  calc
    _ = ((((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) + (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))))))))) + (((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) + ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))))) := by ring
    _ = (((((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z))))))))))) + (((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))))) := by
      rw [fourier_page_0 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_1 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_2 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_3 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ]
    _ = _ := by ring

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
lemma phase_im (u : ℝ) : (phase u).im=Real.sin u := by simp [phase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
lemma phase_gap (u : ℝ) : (2:ℂ)-phase u-phase (-u)=((2*rgap u:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.re_ofNat,phase_re,Real.cos_neg,Complex.ofReal_re,rgap]
    ring
  · simp only [Complex.sub_im,Complex.im_ofNat,phase_im,Real.sin_neg,Complex.ofReal_im]
    ring

noncomputable def coreMatrix (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
    !![(d1 : ℂ), (a : ℂ) - (b : ℂ) * phase (φ), -Complex.I * ((c : ℂ) + (f : ℂ) * phase (η)), -Complex.I * (c : ℂ);
      -phase (-φ) * (b : ℂ) + (a : ℂ), (d2 : ℂ), -Complex.I * (c : ℂ), -Complex.I * ((c : ℂ) + (g : ℂ) * phase (ξ));
      -Complex.I * (phase (-η) * (f : ℂ) + (c : ℂ)), -Complex.I * (c : ℂ), (d3 : ℂ), (a : ℂ) - (e : ℂ) * phase (ψ);
      -Complex.I * (c : ℂ), -Complex.I * (phase (-ξ) * (g : ℂ) + (c : ℂ)), -phase (-ψ) * (e : ℂ) + (a : ℂ), (d4 : ℂ)]

noncomputable def gapTable (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) : ℝ :=
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * rgap (ξ) +
    (f * g * (a ^ 2 + c ^ 2)) * rgap (η - ξ) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * rgap (η) +
    (-c * e * g * (a - d1)) * rgap (-ξ + ψ) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * rgap (ψ) +
    (-a * e * f * g) * rgap (η - ξ + ψ) +
    (-c * e * f * (a - d2)) * rgap (η + ψ) +
    (b * c * e * f) * rgap (-η + φ - ψ) +
    (b * e * f * g) * rgap (-η + ξ + φ - ψ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ - ψ) +
    (b * c * e * g) * rgap (ξ + φ - ψ) +
    (-b * c * f * (a - d4)) * rgap (-η + φ) +
    (-a * b * f * g) * rgap (-η + ξ + φ) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * rgap (φ) +
    (-b * c * g * (a - d3)) * rgap (ξ + φ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ + ψ)

theorem four_terminal_real_gap (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det.re -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det.re =
    2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ := by
  have H := four_terminal_fourier (a:ℂ) (b:ℂ) (e:ℂ) (c:ℂ) (f:ℂ) (g:ℂ)
    (d1:ℂ) (d2:ℂ) (d3:ℂ) (d4:ℂ)
    (phase φ) (phase (-φ)) (phase ψ) (phase (-ψ))
    (phase η) (phase (-η)) (phase ξ) (phase (-ξ)) Complex.I
    (phase_unit φ) (phase_unit ψ) (phase_unit η) (phase_unit ξ) Complex.I_sq
  have h0 : (2:ℂ)-phase (ξ)-phase (-ξ) = ((2*rgap (ξ):ℝ):ℂ) := by
    exact phase_gap (ξ)
  have h1 : (2:ℂ)-phase (-ξ) * phase (η)-phase (-η) * phase (ξ) = ((2*rgap (η - ξ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (η)=phase (η - ξ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-η) * phase (ξ)=phase (-(η - ξ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ)
  have h2 : (2:ℂ)-phase (η)-phase (-η) = ((2*rgap (η):ℝ):ℂ) := by
    exact phase_gap (η)
  have h3 : (2:ℂ)-phase (-ξ) * phase (ψ)-phase (-ψ) * phase (ξ) = ((2*rgap (-ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ)=phase (-ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (ξ)=phase (-(-ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-ξ + ψ)
  have h4 : (2:ℂ)-phase (ψ)-phase (-ψ) = ((2*rgap (ψ):ℝ):ℂ) := by
    exact phase_gap (ψ)
  have h5 : (2:ℂ)-phase (-ξ) * phase (ψ) * phase (η)-phase (-ψ) * phase (-η) * phase (ξ) = ((2*rgap (η - ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ) * phase (η)=phase (η - ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η) * phase (ξ)=phase (-(η - ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ + ψ)
  have h6 : (2:ℂ)-phase (ψ) * phase (η)-phase (-ψ) * phase (-η) = ((2*rgap (η + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (η)=phase (η + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η)=phase (-(η + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η + ψ)
  have h7 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (φ)-phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (φ)=phase (-η + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ - ψ)
  have h8 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ - ψ)
  have h9 : (2:ℂ)-phase (-ψ) * phase (φ)-phase (-φ) * phase (ψ) = ((2*rgap (φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (φ)=phase (φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ)=phase (-(φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ - ψ)
  have h10 : (2:ℂ)-phase (-ψ) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) = ((2*rgap (ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (ξ) * phase (φ)=phase (ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ)=phase (-(ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ - ψ)
  have h11 : (2:ℂ)-phase (-η) * phase (φ)-phase (-φ) * phase (η) = ((2*rgap (-η + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (φ)=phase (-η + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (η)=phase (-(-η + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ)
  have h12 : (2:ℂ)-phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (η) = ((2*rgap (-η + ξ + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (η)=phase (-(-η + ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ)
  have h13 : (2:ℂ)-phase (φ)-phase (-φ) = ((2*rgap (φ):ℝ):ℂ) := by
    exact phase_gap (φ)
  have h14 : (2:ℂ)-phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) = ((2*rgap (ξ + φ):ℝ):ℂ) := by
    rw [show phase (ξ) * phase (φ)=phase (ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ)=phase (-(ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ)
  have h15 : (2:ℂ)-phase (ψ) * phase (φ)-phase (-ψ) * phase (-φ) = ((2*rgap (φ + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (φ)=phase (φ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-φ)=phase (-(φ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ + ψ)
  rw [h0] at H
  rw [h1] at H
  rw [h2] at H
  rw [h3] at H
  rw [h4] at H
  rw [h5] at H
  rw [h6] at H
  rw [h7] at H
  rw [h8] at H
  rw [h9] at H
  rw [h10] at H
  rw [h11] at H
  rw [h12] at H
  rw [h13] at H
  rw [h14] at H
  rw [h15] at H
  have HH : (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det =
      ((2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ:ℝ):ℂ) := by
    convert H using 1
    · congr 1
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coreMatrix,phase_zero] <;> ring
    · unfold gapTable
      push_cast
      ring
  simpa only [Complex.sub_re,Complex.ofReal_re] using congrArg Complex.re HH

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

lemma ExpTerm.ext {n m : ℕ} {a b : ExpTerm n m}
    (hp : ∀ i,a.power i=b.power i) (hq : ∀ i,a.phase i=b.phase i) : a=b := by
  cases a; cases b
  congr
  · exact funext hp
  · exact funext hq

instance {n m : ℕ} : DecidableEq (ExpTerm n m) := fun a b =>
  if h : (∀ i,a.power i=b.power i)∧(∀ i,a.phase i=b.phase i) then
    isTrue (ExpTerm.ext h.1 h.2)
  else isFalse (fun e=>h (by subst b; exact ⟨fun _=>rfl,fun _=>rfl⟩))

def expKeyZero (n m : ℕ) : ExpTerm n m := ⟨fun _=>0,fun _=>0⟩
def expKeyAdd {n m : ℕ} (a b : ExpTerm n m) : ExpTerm n m :=
  ⟨fun i=>a.power i+b.power i,fun i=>a.phase i+b.phase i⟩

/-- Gaussian integer coefficients track the physical imaginary diagonal/bond
factors exactly, without assuming the real determinant property. -/
structure ExpGaussian where
  re : ℤ
  im : ℤ
  deriving DecidableEq

def expGAdd (a b : ExpGaussian) : ExpGaussian := ⟨a.re+b.re,a.im+b.im⟩
def expGMul (a b : ExpGaussian) : ExpGaussian :=
  ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def expGScale (a : ℤ) (b : ExpGaussian) : ExpGaussian := ⟨a*b.re,a*b.im⟩
def expGZero : ExpGaussian := ⟨0,0⟩

noncomputable def expGEval (a : ExpGaussian) : ℂ := (a.re:ℂ)+(a.im:ℂ)*Complex.I

lemma expGAdd_eval (a b : ExpGaussian) : expGEval (expGAdd a b)=expGEval a+expGEval b := by
  simp [expGEval,expGAdd]; ring
lemma expGMul_eval (a b : ExpGaussian) : expGEval (expGMul a b)=expGEval a*expGEval b := by
  simp [expGEval,expGMul]
  ring_nf
  rw [Complex.I_sq]
  ring
lemma expGScale_eval (a : ℤ) (b : ExpGaussian) : expGEval (expGScale a b)=(a:ℂ)*expGEval b := by
  simp [expGEval,expGScale]; ring

structure ExpRawTerm (n m : ℕ) where
  coeff : ExpGaussian
  key : ExpTerm n m
  deriving DecidableEq

def expRawOne (n m : ℕ) : ExpRawTerm n m := ⟨⟨1,0⟩,expKeyZero n m⟩
def expRawMul {n m : ℕ} (a b : ExpRawTerm n m) : ExpRawTerm n m :=
  ⟨expGMul a.coeff b.coeff,expKeyAdd a.key b.key⟩
def expRawScale {n m : ℕ} (c : ℤ) (a : ExpRawTerm n m) : ExpRawTerm n m :=
  ⟨expGScale c a.coeff,a.key⟩

noncomputable def expRawEval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawTerm n m) : ℂ :=
  expGEval a.coeff*((expMono v a.key.power:ℝ):ℂ)*phase (expAngle θ a.key.phase)

lemma expRawOne_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) :
    expRawEval v θ (expRawOne n m)=1 := by
  simp [expRawEval,expRawOne,expGEval,expKeyZero,expMono,expAngle,phase_zero]

lemma expRawMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawTerm n m) :
    expRawEval v θ (expRawMul a b)=expRawEval v θ a*expRawEval v θ b := by
  simp only [expRawEval,expRawMul,expKeyAdd,expGMul_eval,expMono_add,expAngle_add,phase_add]
  push_cast
  ring

lemma expRawScale_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (c : ℤ) (a : ExpRawTerm n m) :
    expRawEval v θ (expRawScale c a)=(c:ℂ)*expRawEval v θ a := by
  simp only [expRawEval,expRawScale,expGScale_eval]
  ring

abbrev ExpRawPoly (n m : ℕ) := List (ExpRawTerm n m)

noncomputable def expRawSum {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawPoly n m) : ℂ := (a.map (expRawEval v θ)).sum

lemma expRawSum_append {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawPoly n m) :
    expRawSum v θ (a++b)=expRawSum v θ a+expRawSum v θ b := by simp [expRawSum]

lemma expRawSum_perm {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) {a b : ExpRawPoly n m}
    (h : a.Perm b) : expRawSum v θ a=expRawSum v θ b := (h.map _).sum_eq

def expRawPolyMul {n m : ℕ} (a b : ExpRawPoly n m) : ExpRawPoly n m :=
  a.flatMap fun p=>b.map (expRawMul p)

lemma expRawSum_map_mul {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawTerm n m) (b : ExpRawPoly n m) :
    expRawSum v θ (b.map (expRawMul a))=expRawEval v θ a*expRawSum v θ b := by
  induction b with
  | nil => simp [expRawSum]
  | cons p b ih =>
    change expRawEval v θ (expRawMul a p)+expRawSum v θ (b.map (expRawMul a))=
      expRawEval v θ a*(expRawEval v θ p+expRawSum v θ b)
    rw [expRawMul_eval,ih,mul_add]

lemma expRawPolyMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawPoly n m) :
    expRawSum v θ (expRawPolyMul a b)=expRawSum v θ a*expRawSum v θ b := by
  induction a with
  | nil => simp [expRawPolyMul,expRawSum]
  | cons p a ih =>
    change expRawSum v θ (b.map (expRawMul p)++expRawPolyMul a b)=_
    rw [expRawSum_append,expRawSum_map_mul,ih]
    simp [expRawSum,add_mul]

lemma expRawPolyScale_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (c : ℤ) (a : ExpRawPoly n m) :
    expRawSum v θ (a.map (expRawScale c))=(c:ℂ)*expRawSum v θ a := by
  induction a with
  | nil => simp [expRawSum]
  | cons p a ih =>
    change expRawEval v θ (expRawScale c p)+expRawSum v θ (a.map (expRawScale c))=
      (c:ℂ)*(expRawEval v θ p+expRawSum v θ a)
    rw [expRawScale_eval,ih,mul_add]

lemma expRawSum_flatten {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : List (ExpRawPoly n m)) :
    expRawSum v θ a.flatten=(a.map (expRawSum v θ)).sum := by
  induction a with
  | nil => rfl
  | cons p a ih => simp [List.flatten_cons,expRawSum_append,ih]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open scoped BigOperators

/-- Little-endian radix 32 words, used for both nonnegative exponents
and degree-shifted angular exponents. The addition lemma proves exactly
when arithmetic addition is componentwise, rather than assuming it. -/
def expRadixEncode : (n : ℕ) → (Fin n→ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0+32*expRadixEncode n (fun j=>f j.succ)

def expRadixDigit : ℕ→ℕ→ℕ
  | a,0 => a%32
  | a,i+1 => expRadixDigit (a/32) i

def expRadixDecode (n a : ℕ) : Fin n→ℕ := fun i=>expRadixDigit a i.val

lemma expRadixEncode_add (n : ℕ) (a b : Fin n→ℕ) :
    expRadixEncode n (fun i=>a i+b i)=expRadixEncode n a+expRadixEncode n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expRadixEncode,ih]
    omega

lemma expRadixDecode_encode (n : ℕ) (a : Fin n→ℕ) (h : ∀ i,a i<32) :
    expRadixDecode n (expRadixEncode n a)=a := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · change (a 0+32*expRadixEncode n (fun j=>a j.succ))%32=a 0
      have K:=h 0
      omega
    · change expRadixDigit ((a 0+32*expRadixEncode n (fun j=>a j.succ))/32) j.val=a j.succ
      have K:=h 0
      have D : (a 0+32*expRadixEncode n (fun j=>a j.succ))/32=
          expRadixEncode n (fun j=>a j.succ) := by omega
      rw [D]
      exact congrFun (ih (fun j=>a j.succ) (fun j=>h j.succ)) j

def expRadixFits (n a : ℕ) : Prop := expRadixEncode n (expRadixDecode n a)=a

lemma expRadixDecode_add (n a b : ℕ)
    (ha : expRadixFits n a) (hb : expRadixFits n b)
    (h : ∀ i,expRadixDecode n a i+expRadixDecode n b i<32) :
    expRadixDecode n (a+b)=fun i=>expRadixDecode n a i+expRadixDecode n b i := by
  have E := expRadixDecode_encode n (fun i=>expRadixDecode n a i+expRadixDecode n b i) h
  rw [expRadixEncode_add,ha,hb] at E
  exact E

lemma expRadixFits_add (n a b : ℕ)
    (ha : expRadixFits n a) (hb : expRadixFits n b)
    (h : ∀ i,expRadixDecode n a i+expRadixDecode n b i<32) :
    expRadixFits n (a+b) := by
  unfold expRadixFits
  rw [expRadixDecode_add n a b ha hb h,expRadixEncode_add,ha,hb]

lemma expRadixEncode_zero (n : ℕ) : expRadixEncode n (fun _=>0)=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [expRadixEncode,ih]

lemma expRadixDecode_zero (n : ℕ) : expRadixDecode n 0=fun _=>0 := by
  have E := expRadixDecode_encode n (fun _=>0) (fun _=>by decide)
  rw [expRadixEncode_zero] at E
  exact E

lemma expRadixFits_zero (n : ℕ) : expRadixFits n 0 := by
  simp [expRadixFits,expRadixDecode_zero,expRadixEncode_zero]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open scoped BigOperators

/-- Only compact integers in a computational term. At multiplication
degree d, each angle digit stores the actual exponent plus d. Thus
ordinary natural-word addition is signed-phase addition whenever the
proved digit bound is within the radix. -/
structure ExpRadixTerm where
  powerCode : ℕ
  angleCode : ℕ
  coeff : ExpGaussian
  deriving DecidableEq

abbrev ExpRadixPoly := List ExpRadixTerm

def expRadixRaw (n m d : ℕ) (a : ExpRadixTerm) : ExpRawTerm n m :=
  ⟨a.coeff,⟨expRadixDecode n a.powerCode,fun i=>(expRadixDecode m a.angleCode i:ℤ)-(d:ℤ)⟩⟩

def expRadixGood (n m d : ℕ) (a : ExpRadixTerm) : Prop :=
  expRadixFits n a.powerCode ∧ expRadixFits m a.angleCode ∧
  (∀ i,expRadixDecode n a.powerCode i≤2*d) ∧ (∀ i,expRadixDecode m a.angleCode i≤2*d)

def expRadixMul (a b : ExpRadixTerm) : ExpRadixTerm :=
  ⟨a.powerCode+b.powerCode,a.angleCode+b.angleCode,expGMul a.coeff b.coeff⟩

def expRadixScale (c : ℤ) (a : ExpRadixTerm) : ExpRadixTerm :=
  ⟨a.powerCode,a.angleCode,expGScale c a.coeff⟩

def expRadixOne : ExpRadixTerm := ⟨0,0,⟨1,0⟩⟩

lemma expRadixOne_good (n m : ℕ) : expRadixGood n m 0 expRadixOne := by
  simp [expRadixGood,expRadixOne,expRadixFits_zero,expRadixDecode_zero]

lemma expRadixScale_good (n m d : ℕ) (c : ℤ) (a : ExpRadixTerm)
    (h : expRadixGood n m d a) : expRadixGood n m d (expRadixScale c a) := h

lemma expRadixMul_key_add (n m aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixDecode n (a.powerCode+b.powerCode)=(fun i=>expRadixDecode n a.powerCode i+expRadixDecode n b.powerCode i) ∧
    expRadixDecode m (a.angleCode+b.angleCode)=(fun i=>expRadixDecode m a.angleCode i+expRadixDecode m b.angleCode i) := by
  constructor
  · apply expRadixDecode_add n _ _ ha.1 hb.1
    intro i
    have H:=ha.2.2.1 i
    have J:=hb.2.2.1 i
    omega
  · apply expRadixDecode_add m _ _ ha.2.1 hb.2.1
    intro i
    have H:=ha.2.2.2 i
    have J:=hb.2.2.2 i
    omega

lemma expRadixMul_good (n m aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixGood n m (aDegree+bDegree) (expRadixMul a b) := by
  have E:=expRadixMul_key_add n m aDegree bDegree a b ha hb hd
  refine ⟨?_,?_,?_,?_⟩
  · apply expRadixFits_add n _ _ ha.1 hb.1
    intro i
    have A:=ha.2.2.1 i; have B:=hb.2.2.1 i
    omega
  · apply expRadixFits_add m _ _ ha.2.1 hb.2.1
    intro i
    have A:=ha.2.2.2 i; have B:=hb.2.2.2 i
    omega
  · intro i
    change expRadixDecode n (a.powerCode+b.powerCode) i≤_
    rw [E.1]
    have A:=ha.2.2.1 i; have B:=hb.2.2.1 i
    dsimp only
    omega
  · intro i
    change expRadixDecode m (a.angleCode+b.angleCode) i≤_
    rw [E.2]
    have A:=ha.2.2.2 i; have B:=hb.2.2.2 i
    dsimp only
    omega

lemma expRadixMul_raw (n m aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixRaw n m (aDegree+bDegree) (expRadixMul a b)=
      expRawMul (expRadixRaw n m aDegree a) (expRadixRaw n m bDegree b) := by
  have E:=expRadixMul_key_add n m aDegree bDegree a b ha hb hd
  unfold expRadixRaw expRawMul expRadixMul expKeyAdd
  congr 1
  apply ExpTerm.ext
  · intro i
    exact congrFun E.1 i
  · intro i
    dsimp only
    rw [E.2]
    push_cast
    ring

lemma expRadixScale_raw (n m d : ℕ) (c : ℤ) (a : ExpRadixTerm) :
    expRadixRaw n m d (expRadixScale c a)=expRawScale c (expRadixRaw n m d a) := rfl

lemma expRadixOne_raw (n m : ℕ) : expRadixRaw n m 0 expRadixOne=expRawOne n m := by
  simp [expRadixRaw,expRadixOne,expRadixDecode_zero,expRawOne,expKeyZero]

noncomputable def expRadixEval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRadixTerm) : ℂ := expRawEval v θ (expRadixRaw n m d a)

lemma expRadixMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b) (hd : aDegree+bDegree≤15) :
    expRadixEval (aDegree+bDegree) v θ (expRadixMul a b)=expRadixEval aDegree v θ a*expRadixEval bDegree v θ b := by
  unfold expRadixEval
  rw [expRadixMul_raw n m aDegree bDegree a b ha hb hd,expRawMul_eval]

lemma expRadixScale_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (d : ℕ) (c : ℤ) (a : ExpRadixTerm) :
    expRadixEval d v θ (expRadixScale c a)=(c:ℂ)*expRadixEval d v θ a := by
  unfold expRadixEval
  rw [expRadixScale_raw,expRawScale_eval]

lemma expRadixOne_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) :
    expRadixEval 0 v θ expRadixOne=1 := by
  unfold expRadixEval
  rw [expRadixOne_raw,expRawOne_eval]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

lemma starProd_append (v : Fin 16 → ℝ) (l r : List (Fin 16)) :
    starProd v (l++r)=starProd v l*starProd v r := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => simp [starProd,ih,mul_assoc]

lemma starProd_perm (v : Fin 16 → ℝ) {l r : List (Fin 16)} (h : l.Perm r) :
    starProd v l=starProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starProd,ih]
  | swap i j l => simp [starProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starPhaseCoeff (r : List (Fin 6 × ℤ)) (i : Fin 6) : ℤ :=
  ((r.filter fun p => p.1=i).map Prod.snd).sum

lemma starPhaseCoeff_append (l r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (l++r) i=starPhaseCoeff l i+starPhaseCoeff r i := by
  simp [starPhaseCoeff,List.filter_append,List.map_append,List.sum_append]

/-- Relation between literal signed angular words and their canonical
integer coefficient vector, useful as an independently checked
certificate normalization. -/
lemma starAngle_coeff_sum (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ r = ∑ i, (starPhaseCoeff r i:ℝ)*θ i := by
  induction r with
  | nil => simp [starAngle,starPhaseCoeff]
  | cons h r ih =>
    rcases h with ⟨j,k⟩
    have H (i : Fin 6) : starPhaseCoeff ((j,k)::r) i =
        (if j=i then k else 0)+starPhaseCoeff r i := by
      by_cases e : j=i <;> simp [starPhaseCoeff,e]
    rw [starAngle,ih]
    simp_rw [H,Int.cast_add,add_mul,Finset.sum_add_distrib]
    simp [Int.cast_ite,ite_mul,Finset.sum_ite_eq',eq_comm]

def starPhaseNorm (r : List (Fin 6 × ℤ)) : List (Fin 6 × ℤ) :=
  [(0,starPhaseCoeff r 0),(1,starPhaseCoeff r 1),(2,starPhaseCoeff r 2),
    (3,starPhaseCoeff r 3),(4,starPhaseCoeff r 4),(5,starPhaseCoeff r 5)]

lemma starPhaseNorm_coeff (r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (starPhaseNorm r) i=starPhaseCoeff r i := by
  fin_cases i <;> simp [starPhaseCoeff,starPhaseNorm]

lemma starAngle_norm (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ (starPhaseNorm r)=starAngle θ r := by
  rw [starAngle_coeff_sum,starAngle_coeff_sum]
  simp only [starPhaseNorm_coeff]

lemma starAngle_append (θ : Fin 6 → ℝ) (l r : List (Fin 6 × ℤ)) :
    starAngle θ (l++r)=starAngle θ l+starAngle θ r := by
  induction l with
  | nil => simp [starAngle]
  | cons h l ih =>
    rcases h with ⟨i,j⟩
    simp [starAngle,ih,add_assoc]

structure StarRawKey where
  scalar : List (Fin 16)
  angle : List (Fin 6 × ℤ)
  deriving DecidableEq

def starRawKeyCompare (a b : StarRawKey) : Ordering :=
  match compare a.scalar b.scalar with
  | .eq => compare (a.angle.map Prod.snd) (b.angle.map Prod.snd)
  | o => o

structure StarRawTerm where
  coeff : ℤ
  key : StarRawKey
  deriving DecidableEq

def starRawNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨t.key.scalar.mergeSort (fun a b => decide (a ≤ b)),starPhaseNorm t.key.angle⟩⟩

noncomputable def starRawEval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) : ℂ :=
  (t.coeff:ℂ)*((starProd v t.key.scalar:ℝ):ℂ)*phase (starAngle θ t.key.angle)

lemma starRawNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawNorm t)=starRawEval v θ t := by
  unfold starRawEval starRawNorm
  dsimp only
  rw [starProd_perm v (List.mergeSort_perm _ _),starAngle_norm]

def starRawMul (p q : StarRawTerm) : StarRawTerm :=
  ⟨p.coeff*q.coeff,⟨p.key.scalar++q.key.scalar,p.key.angle++q.key.angle⟩⟩

lemma starRawMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p q : StarRawTerm) :
    starRawEval v θ (starRawMul p q)=starRawEval v θ p*starRawEval v θ q := by
  unfold starRawEval starRawMul
  dsimp only
  rw [starProd_append,starAngle_append,phase_add]
  push_cast
  ring

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

noncomputable def starRawSum (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : List StarRawTerm → ℂ
  | [] => 0
  | a::r => starRawEval v θ a + starRawSum v θ r

lemma starRawSum_append (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (l r : List StarRawTerm) :
    starRawSum v θ (l++r)=starRawSum v θ l+starRawSum v θ r := by
  induction l with
  | nil => simp [starRawSum]
  | cons a l ih => simp [starRawSum,ih,add_assoc]

lemma starRawSum_perm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) {l r : List StarRawTerm}
    (h : l.Perm r) : starRawSum v θ l=starRawSum v θ r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starRawSum,ih]
  | swap i j l => simp [starRawSum]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starRawPolyMul (p q : List StarRawTerm) : List StarRawTerm :=
  p.flatMap fun a => q.map (starRawMul a)

lemma starRawSum_map_mul (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (a : StarRawTerm) (q : List StarRawTerm) :
    starRawSum v θ (q.map (starRawMul a))=starRawEval v θ a*starRawSum v θ q := by
  induction q with
  | nil => simp [starRawSum]
  | cons b q ih =>
    simp [starRawSum,starRawMul_eval,ih,mul_add]

lemma starRawPolyMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p q : List StarRawTerm) :
    starRawSum v θ (starRawPolyMul p q)=starRawSum v θ p*starRawSum v θ q := by
  induction p with
  | nil => simp [starRawPolyMul,starRawSum]
  | cons a p ih =>
    change starRawSum v θ (q.map (starRawMul a) ++ starRawPolyMul p q) = _
    rw [starRawSum_append,starRawSum_map_mul,ih,starRawSum,add_mul]

lemma starRawSum_map_norm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (p.map starRawNorm)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starRawNorm_eval,ih]

/-- Add adjacent equal normalized keys, after exact finite sorting. -/
def starRawCollect : List StarRawTerm → List StarRawTerm
  | [] => []
  | a::r =>
    match starRawCollect r with
    | [] => [a]
    | b::q =>
      if a.key=b.key then ⟨a.coeff+b.coeff,a.key⟩::q else a::b::q

lemma starRawEval_join (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (a b : StarRawTerm)
    (h : a.key=b.key) :
    starRawEval v θ ⟨a.coeff+b.coeff,a.key⟩=starRawEval v θ a+starRawEval v θ b := by
  unfold starRawEval
  dsimp only
  rw [←h]
  push_cast
  ring

lemma starRawCollect_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (starRawCollect p)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [starRawSum,←ih]
    simp only [starRawCollect]
    cases hp : starRawCollect p with
    | nil => simp [starRawSum]
    | cons b q =>
      by_cases h : a.key=b.key
      · simp only [if_pos h,starRawSum]
        rw [starRawEval_join v θ a b h,add_assoc]
      · simp [h,starRawSum]

lemma starRawSum_filter_nonzero (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (p.filter fun a => a.coeff≠0)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have I : starRawSum v θ (p.filter fun a => !decide (a.coeff=0))=starRawSum v θ p := by
      simpa only [decide_not] using ih
    by_cases h : a.coeff=0
    · simp [h,starRawSum,I,starRawEval]
    · simp [h,starRawSum,I]

def starRawNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect ((p.map starRawNorm).mergeSort fun a b => starRawKeyCompare a.key b.key != .gt)).filter
    (fun a => a.coeff≠0)

/-- Verified normalization of actual polynomial certificates; it is a
real algebraic theorem and the finite equality is checked separately
by kernel reduction. -/
theorem starRawNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (starRawNormalize p)=starRawSum v θ p := by
  unfold starRawNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (List.mergeSort_perm _ _),starRawSum_map_norm]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent

/-- Structurally recursive merge with explicit fuel, preserving every
term even if fuel is exhausted. This uses transparent kernel recursion
rather than the library's optimized well-founded sort. -/
def starMergeFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α → List α
  | 0,l,r => l++r
  | _+1,[],r => r
  | _+1,l,[] => l
  | n+1,a::l,b::r =>
    if cmp a b then a::starMergeFuel cmp n l (b::r)
    else b::starMergeFuel cmp n (a::l) r

lemma starMergeFuel_perm {α : Type*} (cmp : α → α → Bool) (n : ℕ) (l r : List α) :
    (starMergeFuel cmp n l r).Perm (l++r) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => simp [starMergeFuel]
    | cons a l =>
      cases r with
      | nil => simp [starMergeFuel]
      | cons b r =>
        by_cases h : cmp a b
        · simp only [starMergeFuel,h,if_pos,List.cons_append]
          exact (ih l (b::r)).cons a
        · simp only [starMergeFuel,h,if_neg,List.cons_append]
          exact ((ih (a::l) r).cons b).trans List.perm_middle.symm

def starSortFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α
  | 0,l => l
  | n+1,l =>
    if l.length≤1 then l
    else starMergeFuel cmp l.length (starSortFuel cmp n (l.take (l.length/2)))
      (starSortFuel cmp n (l.drop (l.length/2)))

lemma starSortFuel_perm {α : Type*} (cmp : α → α → Bool) (n : ℕ) (l : List α) :
    (starSortFuel cmp n l).Perm l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    by_cases h : l.length≤1
    · simp [starSortFuel,h]
    · rw [starSortFuel,if_neg h]
      exact (starMergeFuel_perm cmp _ _ _).trans (((ih _).append (ih _)).trans (by rw [List.take_append_drop]))

/-- Transparent scalar word and signed-key sorting. The proof of
preserved evaluation requires permutation only, not a completeness
claim for unbounded list normalization. -/
def starRawTransparentNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨starSortFuel (fun a b=>decide (a≤b)) t.key.scalar.length t.key.scalar,
    starPhaseNorm t.key.angle⟩⟩

lemma starRawTransparentNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawTransparentNorm t)=starRawEval v θ t := by
  unfold starRawTransparentNorm starRawEval
  dsimp only
  rw [starProd_perm v (starSortFuel_perm _ _ _),starAngle_norm]

lemma starRawSum_map_transparentNorm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (p.map starRawTransparentNorm)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starRawTransparentNorm_eval,ih]

def starRawTransparentNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect (starSortFuel (fun a b=>starRawKeyCompare a.key b.key != .gt)
    p.length (p.map starRawTransparentNorm))).filter (fun a=>a.coeff≠0)

theorem starRawTransparentNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (starRawTransparentNormalize p)=starRawSum v θ p := by
  unfold starRawTransparentNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (starSortFuel_perm _ _ _),starRawSum_map_transparentNorm]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidFourAdjacent
open scoped Matrix BigOperators

def expRawKeyCompare {n m : ℕ} (a b : ExpTerm n m) : Ordering :=
  match compare (List.ofFn a.power) (List.ofFn b.power) with
  | .eq => compare (List.ofFn a.phase) (List.ofFn b.phase)
  | o=>o

def expRawCollect {n m : ℕ} : ExpRawPoly n m→ExpRawPoly n m
  | []=>[]
  | a::r=>match expRawCollect r with
    | []=>[a]
    | b::q=>if a.key=b.key then ⟨expGAdd a.coeff b.coeff,a.key⟩::q else a::b::q

lemma expRawEval_coeff_add {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b : ExpRawTerm n m) (h : a.key=b.key) :
    expRawEval v θ ⟨expGAdd a.coeff b.coeff,a.key⟩=expRawEval v θ a+expRawEval v θ b := by
  simp only [expRawEval,expGAdd_eval]
  rw [h]
  ring

lemma expRawCollect_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (expRawCollect p)=expRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change expRawSum v θ (expRawCollect (a::p))=expRawEval v θ a+expRawSum v θ p
    rw [←ih]
    simp only [expRawCollect]
    cases hp : expRawCollect p with
    | nil => simp [expRawSum]
    | cons b q =>
      by_cases h : a.key=b.key
      · simp only [if_pos h,expRawSum,List.map_cons,List.sum_cons]
        rw [expRawEval_coeff_add v θ a b h,add_assoc]
      · simp [h,expRawSum]

lemma expRawSum_filter_nonzero {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (p.filter fun a=>a.coeff≠expGZero)=expRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have E : (a::p).filter (fun t=>t.coeff≠expGZero)=
      if a.coeff=expGZero then p.filter (fun t=>t.coeff≠expGZero)
      else a::p.filter (fun t=>t.coeff≠expGZero) := by
      by_cases h : a.coeff=expGZero <;> simp [h]
    rw [E]
    by_cases h : a.coeff=expGZero
    · rw [if_pos h,ih]
      change expRawSum v θ p=expRawEval v θ a+expRawSum v θ p
      have Z : expRawEval v θ a=0 := by simp [expRawEval,h,expGZero,expGEval]
      rw [Z,zero_add]
    · rw [if_neg h]
      change expRawEval v θ a+expRawSum v θ (p.filter (fun t=>t.coeff≠expGZero))=
        expRawEval v θ a+expRawSum v θ p
      rw [ih]

def expRawNormalize {n m : ℕ} (p : ExpRawPoly n m) : ExpRawPoly n m :=
  (expRawCollect (starSortFuel (fun a b=>expRawKeyCompare a.key b.key != .gt) p.length p)).filter
    (fun a=>a.coeff≠expGZero)

theorem expRawNormalize_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (expRawNormalize p)=expRawSum v θ p := by
  rw [expRawNormalize,expRawSum_filter_nonzero,expRawCollect_eval]
  exact expRawSum_perm v θ (starSortFuel_perm _ _ _)

/-- Genuine sparse row-zero Laplace expansion, now normalized at each
smaller minor. All complex coefficients and every physical monomial
have an exact arithmetic representation. -/
def expRawSparseDet {n m : ℕ} : (k : ℕ)→Matrix (Fin k) (Fin k) (ExpRawPoly n m)→ExpRawPoly n m
  | 0,_ => [expRawOne n m]
  | k+1,A=>expRawNormalize
      ((List.ofFn fun j : Fin (k+1)=>
        if A 0 j=[] then []
        else (expRawPolyMul (A 0 j) (expRawSparseDet k (A.submatrix Fin.succ j.succAbove))).map
          (expRawScale ((-1:ℤ)^j.val))).flatten)

noncomputable def expRawMatrixEval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin k) (Fin k) (ExpRawPoly n m)) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j=>expRawSum v θ (A i j)

theorem expRawSparseDet_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (k : ℕ) (A : Matrix (Fin k) (Fin k) (ExpRawPoly n m)) :
    expRawSum v θ (expRawSparseDet k A)=(expRawMatrixEval v θ A).det := by
  induction k with
  | zero => simp [expRawSparseDet,expRawSum,expRawOne_eval]
  | succ k ih =>
    unfold expRawSparseDet
    rw [expRawNormalize_eval,expRawSum_flatten]
    simp only [List.map_ofFn,List.sum_ofFn,id_eq]
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : A 0 j=[]
    · simp [h,expRawSum,expRawMatrixEval]
    · dsimp only [Function.comp_apply]
      rw [if_neg h,expRawPolyScale_eval,expRawPolyMul_eval,ih]
      have hM : expRawMatrixEval v θ (A.submatrix Fin.succ j.succAbove)=
        (expRawMatrixEval v θ A).submatrix Fin.succ j.succAbove := rfl
      rw [hM]
      change (((-1:ℤ)^j.val:ℤ):ℂ)*
          (expRawSum v θ (A 0 j)*((expRawMatrixEval v θ A).submatrix Fin.succ j.succAbove).det)=_
      push_cast
      simp only [expRawMatrixEval]
      ring

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidFourAdjacent
open scoped BigOperators

noncomputable def expRadixSum {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRadixPoly) : ℂ := (p.map (expRadixEval d v θ)).sum

def expRadixPolyGood (n m d : ℕ) (p : ExpRadixPoly) : Prop :=
  ∀ a∈p,expRadixGood n m d a

lemma expRadixSum_erase {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ p=expRawSum v θ (p.map (expRadixRaw n m d)) := by
  simp only [expRadixSum,expRawSum,List.map_map]
  rfl

lemma expRadixSum_append {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRadixPoly) :
    expRadixSum d v θ (a++b)=expRadixSum d v θ a+expRadixSum d v θ b := by simp [expRadixSum]

lemma expRadixSum_perm {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    {a b : ExpRadixPoly} (h : a.Perm b) : expRadixSum d v θ a=expRadixSum d v θ b := (h.map _).sum_eq

lemma expRadixSum_flatten {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : List ExpRadixPoly) :
    expRadixSum d v θ a.flatten=(a.map (expRadixSum d v θ)).sum := by
  induction a with
  | nil=>rfl
  | cons p a ih=>simp [List.flatten_cons,expRadixSum_append,ih]

def expRadixPolyMul (a b : ExpRadixPoly) : ExpRadixPoly :=
  a.flatMap fun p=>b.map (expRadixMul p)

lemma expRadixPolyMul_good (n m aDegree bDegree : ℕ) (a b : ExpRadixPoly)
    (ha : expRadixPolyGood n m aDegree a) (hb : expRadixPolyGood n m bDegree b)
    (hd : aDegree+bDegree≤15) : expRadixPolyGood n m (aDegree+bDegree) (expRadixPolyMul a b) := by
  intro t ht
  simp only [expRadixPolyMul,List.mem_flatMap,List.mem_map] at ht
  obtain ⟨p,hp,q,hq,rfl⟩:=ht
  exact expRadixMul_good n m aDegree bDegree p q (ha p hp) (hb q hq) hd

lemma expRadixSum_map_mul {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (aDegree bDegree : ℕ)
    (a : ExpRadixTerm) (b : ExpRadixPoly) (ha : expRadixGood n m aDegree a)
    (hb : expRadixPolyGood n m bDegree b) (hd : aDegree+bDegree≤15) :
    expRadixSum (aDegree+bDegree) v θ (b.map (expRadixMul a))=expRadixEval aDegree v θ a*expRadixSum bDegree v θ b := by
  induction b with
  | nil=>simp [expRadixSum]
  | cons p b ih=>
    change expRadixEval (aDegree+bDegree) v θ (expRadixMul a p)+expRadixSum (aDegree+bDegree) v θ (b.map (expRadixMul a))=
      expRadixEval aDegree v θ a*(expRadixEval bDegree v θ p+expRadixSum bDegree v θ b)
    rw [expRadixMul_eval v θ aDegree bDegree a p ha (hb p (by simp)) hd,
      ih (fun q hq=>hb q (by simp [hq])),mul_add]

lemma expRadixPolyMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (aDegree bDegree : ℕ)
    (a b : ExpRadixPoly) (ha : expRadixPolyGood n m aDegree a) (hb : expRadixPolyGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixSum (aDegree+bDegree) v θ (expRadixPolyMul a b)=expRadixSum aDegree v θ a*expRadixSum bDegree v θ b := by
  induction a with
  | nil=>simp [expRadixPolyMul,expRadixSum]
  | cons p a ih=>
    change expRadixSum (aDegree+bDegree) v θ (b.map (expRadixMul p)++expRadixPolyMul a b)=_
    rw [expRadixSum_append,expRadixSum_map_mul v θ aDegree bDegree p b (ha p (by simp)) hb hd,
      ih (fun q hq=>ha q (by simp [hq]))]
    simp [expRadixSum,add_mul]

lemma expRadixPolyScale_good (n m d : ℕ) (c : ℤ) (p : ExpRadixPoly)
    (h : expRadixPolyGood n m d p) : expRadixPolyGood n m d (p.map (expRadixScale c)) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
  exact expRadixScale_good n m d c b (h b hb)

lemma expRadixPolyScale_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (c : ℤ) (a : ExpRadixPoly) :
    expRadixSum d v θ (a.map (expRadixScale c))=(c:ℂ)*expRadixSum d v θ a := by
  induction a with
  | nil=>simp [expRadixSum]
  | cons p a ih=>
    change expRadixEval d v θ (expRadixScale c p)+expRadixSum d v θ (a.map (expRadixScale c))=
      (c:ℂ)*(expRadixEval d v θ p+expRadixSum d v θ a)
    rw [expRadixScale_eval,ih,mul_add]

/-- Comparison and equality both use only compact exact natural words.
Identical words imply identical actual decoded keys, independently of
any bounds; the digit invariant is needed only for multiplication. -/
def expRadixKey (a : ExpRadixTerm) : ℕ×ℕ := (a.angleCode,a.powerCode)

def expRadixCollect : ExpRadixPoly→ExpRadixPoly
  | []=>[]
  | a::r=>match expRadixCollect r with
    | []=>[a]
    | b::q=>if expRadixKey a=expRadixKey b then
        ⟨a.powerCode,a.angleCode,expGAdd a.coeff b.coeff⟩::q
      else a::b::q

lemma expRadixCollect_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ (expRadixCollect p)=expRadixSum d v θ p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    change expRadixSum d v θ (expRadixCollect (a::p))=expRadixEval d v θ a+expRadixSum d v θ p
    rw [←ih]
    simp only [expRadixCollect]
    cases hp : expRadixCollect p with
    | nil=>simp [expRadixSum]
    | cons b q=>
      by_cases h : expRadixKey a=expRadixKey b
      · have hk : (expRadixRaw n m d a).key=(expRadixRaw n m d b).key := by
          simp only [expRadixKey,Prod.mk.injEq] at h
          simp only [expRadixRaw,h.1,h.2]
        simp only [if_pos h,expRadixSum,List.map_cons,List.sum_cons,expRadixEval]
        have E := expRawEval_coeff_add v θ (expRadixRaw n m d a) (expRadixRaw n m d b) hk
        exact (congrArg (fun z=>z+(q.map (expRadixEval d v θ)).sum) E).trans (add_assoc _ _ _)
      · simp [h,expRadixSum]

lemma expRadixCollect_good (n m d : ℕ) (p : ExpRadixPoly) (h : expRadixPolyGood n m d p) :
    expRadixPolyGood n m d (expRadixCollect p) := by
  induction p with
  | nil=>exact h
  | cons a p ih=>
    have H:=ih (fun q hq=>h q (by simp [hq]))
    have A:=h a (by simp)
    simp only [expRadixCollect]
    cases hp : expRadixCollect p with
    | nil=>
      intro b hb
      simp only [List.mem_singleton] at hb
      simpa [hb] using A
    | cons b q=>
      rw [hp] at H
      change expRadixPolyGood n m d (if expRadixKey a=expRadixKey b then
        ⟨a.powerCode,a.angleCode,expGAdd a.coeff b.coeff⟩::q else a::b::q)
      by_cases K : expRadixKey a=expRadixKey b
      · rw [if_pos K]
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact A
        · exact H t (List.mem_cons_of_mem _ ht)
      · rw [if_neg K]
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact A
        · exact H t ht

lemma expRadixSum_filter_nonzero {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ (p.filter fun a=>a.coeff≠expGZero)=expRadixSum d v θ p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    have E : (a::p).filter (fun t=>t.coeff≠expGZero)=
      if a.coeff=expGZero then p.filter (fun t=>t.coeff≠expGZero)
      else a::p.filter (fun t=>t.coeff≠expGZero) := by
      by_cases h : a.coeff=expGZero <;> simp [h]
    rw [E]
    by_cases h : a.coeff=expGZero
    · rw [if_pos h,ih]
      change expRadixSum d v θ p=expRadixEval d v θ a+expRadixSum d v θ p
      have Z : expRadixEval d v θ a=0 := by simp [expRadixEval,expRawEval,expRadixRaw,h,expGZero,expGEval]
      rw [Z,zero_add]
    · rw [if_neg h]
      change expRadixEval d v θ a+expRadixSum d v θ (p.filter (fun t=>t.coeff≠expGZero))=
        expRadixEval d v θ a+expRadixSum d v θ p
      rw [ih]

def expRadixKeyLE (a b : ExpRadixTerm) : Bool :=
  if a.angleCode=b.angleCode then decide (a.powerCode≤b.powerCode) else decide (a.angleCode≤b.angleCode)

def expRadixNormalize (p : ExpRadixPoly) : ExpRadixPoly :=
  (expRadixCollect (starSortFuel expRadixKeyLE p.length p)).filter
    (fun a=>a.coeff≠expGZero)

theorem expRadixNormalize_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ (expRadixNormalize p)=expRadixSum d v θ p := by
  rw [expRadixNormalize,expRadixSum_filter_nonzero,expRadixCollect_eval]
  exact expRadixSum_perm d v θ (starSortFuel_perm _ _ _)

theorem expRadixNormalize_good (n m d : ℕ) (p : ExpRadixPoly) (h : expRadixPolyGood n m d p) :
    expRadixPolyGood n m d (expRadixNormalize p) := by
  intro a ha
  unfold expRadixNormalize at ha
  apply expRadixCollect_good n m d (starSortFuel expRadixKeyLE p.length p)
  · intro b hb
    exact h b ((starSortFuel_perm expRadixKeyLE p.length p).mem_iff.mp hb)
  · exact (List.mem_filter.mp ha).1

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
open scoped Matrix BigOperators

def expRadixExpand {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) : ExpRadixPoly :=
  expRadixNormalize ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (expRadixPolyMul (C j) (A i j)).map (expRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten)

def expRadixMatrixGood (n m k : ℕ) (A : Matrix (Fin k) (Fin k) ExpRadixPoly) : Prop :=
  ∀ i j,expRadixPolyGood n m 1 (A i j)

noncomputable def expRadixMatrixEval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin k) (Fin k) ExpRadixPoly) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j=>expRadixSum 1 v θ (A i j)

lemma expRadixExpand_good {n m k : ℕ}
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly)
    (HA : expRadixMatrixGood n m (k+1) A) (HC : ∀ j,A i j≠[]→expRadixPolyGood n m k (C j))
    (hk : k+1≤15) : expRadixPolyGood n m (k+1) (expRadixExpand A i C) := by
  apply expRadixNormalize_good
  intro t ht
  obtain ⟨p,hp,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hp
  by_cases h : A i j=[]
  · simp [h] at ht
  · rw [if_neg h] at ht
    exact expRadixPolyScale_good n m (k+1) _ _ (expRadixPolyMul_good n m k 1 _ _ (HC j h) (HA i j) hk) t ht

theorem expRadixExpand_eval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly)
    (HA : expRadixMatrixGood n m (k+1) A)
    (HC : ∀ j,A i j≠[]→expRadixPolyGood n m k (C j))
    (H : ∀ j,A i j≠[]→expRadixSum k v θ (C j)=
      ((expRadixMatrixEval v θ A).submatrix i.succAbove j.succAbove).det)
    (hk : k+1≤15) : expRadixSum (k+1) v θ (expRadixExpand A i C)=(expRadixMatrixEval v θ A).det := by
  unfold expRadixExpand
  rw [expRadixNormalize_eval,expRadixSum_flatten]
  simp only [List.map_ofFn,List.sum_ofFn,id_eq]
  rw [Matrix.det_succ_row _ i]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A i j=[]
  · simp [h,expRadixSum,expRadixMatrixEval]
  · dsimp only [Function.comp_apply]
    rw [if_neg h,expRadixPolyScale_eval,expRadixPolyMul_eval v θ k 1 _ _ (HC j h) (HA i j) hk,H j h]
    push_cast
    simp only [expRadixMatrixEval]
    ring

def expRadixRowScore {k : ℕ} (A : Matrix (Fin k) (Fin k) ExpRadixPoly) (i : Fin k) : ℕ×ℕ :=
  let e:=List.ofFn (A i)
  ((e.filter fun r=>r≠[]).length,(e.map List.length).sum)

def expRadixPickRow {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) : Fin (k+1) :=
  (List.finRange (k+1)).foldl (fun i j=>if (expRadixRowScore A j).1<(expRadixRowScore A i).1 ∨
    ((expRadixRowScore A j).1=(expRadixRowScore A i).1 ∧ (expRadixRowScore A j).2<(expRadixRowScore A i).2) then j else i) 0

def expRadixSparseDet : (k : ℕ)→Matrix (Fin k) (Fin k) ExpRadixPoly→ExpRadixPoly
  | 0,_=>[expRadixOne]
  | k+1,A=>
    let i:=expRadixPickRow A
    expRadixExpand A i (fun j=>if A i j=[] then [] else expRadixSparseDet k (A.submatrix i.succAbove j.succAbove))

theorem expRadixSparseDet_correct {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (k : ℕ) (A : Matrix (Fin k) (Fin k) ExpRadixPoly) (HA : expRadixMatrixGood n m k A) (hk : k≤15) :
    expRadixPolyGood n m k (expRadixSparseDet k A) ∧ expRadixSum k v θ (expRadixSparseDet k A)=(expRadixMatrixEval v θ A).det := by
  induction k with
  | zero=>
    constructor
    · intro a ha
      simp only [expRadixSparseDet,List.mem_singleton] at ha
      subst a
      exact expRadixOne_good n m
    · simp [expRadixSparseDet,expRadixSum,expRadixOne_eval]
  | succ k ih =>
    let i:=expRadixPickRow A
    let C : Fin (k+1)→ExpRadixPoly := fun j=>if A i j=[] then [] else expRadixSparseDet k (A.submatrix i.succAbove j.succAbove)
    have H (j : Fin (k+1)) (h : A i j≠[]) :
        expRadixPolyGood n m k (C j) ∧ expRadixSum k v θ (C j)=((expRadixMatrixEval v θ A).submatrix i.succAbove j.succAbove).det := by
      dsimp only [C]
      rw [if_neg h]
      exact ih (A.submatrix i.succAbove j.succAbove) (fun u w=>HA (i.succAbove u) (j.succAbove w)) (by omega)
    change expRadixPolyGood n m (k+1) (expRadixExpand A i C) ∧ expRadixSum (k+1) v θ (expRadixExpand A i C)=(expRadixMatrixEval v θ A).det
    exact ⟨expRadixExpand_good A i C HA (fun j h=>(H j h).1) hk,
      expRadixExpand_eval v θ A i C HA (fun j h=>(H j h).1) (fun j h=>(H j h).2) hk⟩

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
local instance (n m d:ℕ)(a:ExpRadixTerm):Decidable (expRadixGood n m d a) := by
  unfold expRadixGood expRadixFits
  infer_instance
def straightNativeOriginalRadix (i j:Fin 10):ExpRadixPoly := match i.val,j.val with
  | 0,0 => [⟨0,34636833,⟨(1),(0)⟩⟩]
  | 0,1 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 0,3 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 0,8 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 1,0 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 1,1 => [⟨0,34636833,⟨(1),(0)⟩⟩]
  | 1,4 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 1,6 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 2,2 => [⟨0,34636833,⟨(1),(0)⟩⟩]
  | 2,3 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 2,7 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 2,9 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 3,0 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 3,2 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 3,3 => [⟨0,34636833,⟨(1),(0)⟩⟩]
  | 3,5 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 4,1 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 4,4 => [⟨0,34636833,⟨(1),(0)⟩⟩, ⟨34,34636833,⟨(1),(0)⟩⟩, ⟨1048578,34636833,⟨(1),(0)⟩⟩]
  | 4,5 => [⟨1048578,34636865,⟨(1),(0)⟩⟩]
  | 4,6 => [⟨32770,34636834,⟨(-1),(0)⟩⟩]
  | 5,3 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 5,4 => [⟨1048578,34636801,⟨(1),(0)⟩⟩]
  | 5,5 => [⟨0,34636833,⟨(1),(0)⟩⟩, ⟨1048578,34636833,⟨(1),(0)⟩⟩, ⟨33554434,34636833,⟨(1),(0)⟩⟩]
  | 5,7 => [⟨34359738370,34637857,⟨(0),(-1)⟩⟩]
  | 6,1 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 6,4 => [⟨32770,34636832,⟨(-1),(0)⟩⟩]
  | 6,6 => [⟨0,34636833,⟨(1),(0)⟩⟩, ⟨1026,34636833,⟨(1),(0)⟩⟩, ⟨1099511627778,34636833,⟨(1),(0)⟩⟩]
  | 6,8 => [⟨1125899906842626,34669601,⟨(0),(-1)⟩⟩]
  | 7,2 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 7,5 => [⟨34359738370,34635809,⟨(0),(-1)⟩⟩]
  | 7,7 => [⟨0,34636833,⟨(1),(0)⟩⟩, ⟨1073741826,34636833,⟨(1),(0)⟩⟩, ⟨1152921504606846978,34636833,⟨(1),(0)⟩⟩]
  | 7,9 => [⟨1180591620717411303426,68191265,⟨(-1),(0)⟩⟩]
  | 8,0 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 8,6 => [⟨1125899906842626,34604065,⟨(0),(-1)⟩⟩]
  | 8,8 => [⟨0,34636833,⟨(1),(0)⟩⟩, ⟨35184372088834,34636833,⟨(1),(0)⟩⟩, ⟨36028797018963970,34636833,⟨(1),(0)⟩⟩]
  | 8,9 => [⟨36028797018963970,35685409,⟨(1),(0)⟩⟩]
  | 9,2 => [⟨1,34636833,⟨(0),(1)⟩⟩]
  | 9,7 => [⟨1180591620717411303426,1082401,⟨(-1),(0)⟩⟩]
  | 9,8 => [⟨36028797018963970,33588257,⟨(1),(0)⟩⟩]
  | 9,9 => [⟨0,34636833,⟨(1),(0)⟩⟩, ⟨36028797018963970,34636833,⟨(1),(0)⟩⟩, ⟨36893488147419103234,34636833,⟨(1),(0)⟩⟩]
  | _,_ => []
theorem straightNativeOriginalRadix_good : expRadixMatrixGood 17 6 10 straightNativeOriginalRadix := by
  have H : ∀ i j:Fin 10,(straightNativeOriginalRadix i j).all (fun a=>decide (expRadixGood 17 6 1 a))=true := by
    decide +kernel
  intro i j a ha
  exact of_decide_eq_true (List.all_eq_true.mp (H i j) a ha)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
def straightNativeSector15CofactorMatrix : Matrix (Fin 8) (Fin 8) ExpRadixPoly := Matrix.submatrix straightNativeOriginalRadix ![0,1,2,3,5,7,8,9] ![0,1,2,3,5,7,8,9]
def straightNativeSector15CofactorPoly : ExpRadixPoly := [
  ⟨1180591620751771041799,243539208,⟨(1),(0)⟩⟩,
  ⟨1180591620751771041801,243539208,⟨(2),(0)⟩⟩,
  ⟨1180591655936143130633,243539208,⟨(1),(0)⟩⟩,
  ⟨1180591655936143130635,243539208,⟨(1),(0)⟩⟩,
  ⟨1180627649548790005769,243539208,⟨(1),(0)⟩⟩,
  ⟨1180627649548790005771,243539208,⟨(1),(0)⟩⟩,
  ⟨1180591620717411303428,243540232,⟨(1),(0)⟩⟩,
  ⟨1180591620717411303430,243540232,⟨(4),(0)⟩⟩,
  ⟨1180591620717411303432,243540232,⟨(2),(0)⟩⟩,
  ⟨1180591620717412352006,243540232,⟨(1),(0)⟩⟩,
  ⟨1180591620717412352008,243540232,⟨(3),(0)⟩⟩,
  ⟨1180591620717444857862,243540232,⟨(1),(0)⟩⟩,
  ⟨1180591620717444857864,243540232,⟨(3),(0)⟩⟩,
  ⟨1180591655901783392262,243540232,⟨(1),(0)⟩⟩,
  ⟨1180591655901783392264,243540232,⟨(3),(0)⟩⟩,
  ⟨1180591655901783392266,243540232,⟨(1),(0)⟩⟩,
  ⟨1180591655901784440840,243540232,⟨(1),(0)⟩⟩,
  ⟨1180591655901784440842,243540232,⟨(2),(0)⟩⟩,
  ⟨1180591655901816946696,243540232,⟨(1),(0)⟩⟩,
  ⟨1180591655901816946698,243540232,⟨(2),(0)⟩⟩,
  ⟨1180627649514430267398,243540232,⟨(1),(0)⟩⟩,
  ⟨1180627649514430267400,243540232,⟨(3),(0)⟩⟩,
  ⟨1180627649514430267402,243540232,⟨(1),(0)⟩⟩,
  ⟨1180627649514431315976,243540232,⟨(1),(0)⟩⟩,
  ⟨1180627649514431315978,243540232,⟨(2),(0)⟩⟩,
  ⟨1180627649514463821832,243540232,⟨(1),(0)⟩⟩,
  ⟨1180627649514463821834,243540232,⟨(2),(0)⟩⟩,
  ⟨1180627649548790005769,244587784,⟨(-1),(0)⟩⟩,
  ⟨1180627649514430267400,244588808,⟨(1),(0)⟩⟩,
  ⟨1180627649514431315978,244588808,⟨(1),(0)⟩⟩,
  ⟨1180627649514463821834,244588808,⟨(1),(0)⟩⟩,
  ⟨36028797018963974,276046088,⟨(1),(0)⟩⟩,
  ⟨36028797020012552,276046088,⟨(1),(0)⟩⟩,
  ⟨36028797052518408,276046088,⟨(1),(0)⟩⟩,
  ⟨36028798092705800,276046088,⟨(1),(0)⟩⟩,
  ⟨36028798093754378,276046088,⟨(1),(0)⟩⟩,
  ⟨36028798126260234,276046088,⟨(1),(0)⟩⟩,
  ⟨36028865738440714,276046088,⟨(1),(0)⟩⟩,
  ⟨1188950301625810952,276046088,⟨(1),(0)⟩⟩,
  ⟨1188950301626859530,276046088,⟨(1),(0)⟩⟩,
  ⟨1188950301659365386,276046088,⟨(1),(0)⟩⟩,
  ⟨36028831378702345,276047112,⟨(1),(0)⟩⟩,
  ⟨34359738373,277093640,⟨(1),(0)⟩⟩,
  ⟨34359738375,277093640,⟨(2),(0)⟩⟩,
  ⟨35218731827207,277093640,⟨(1),(0)⟩⟩,
  ⟨35218731827209,277093640,⟨(1),(0)⟩⟩,
  ⟨36028831378702343,277093640,⟨(2),(0)⟩⟩,
  ⟨36028831378702345,277093640,⟨(3),(0)⟩⟩,
  ⟨36064015750791177,277093640,⟨(1),(0)⟩⟩,
  ⟨36064015750791179,277093640,⟨(1),(0)⟩⟩,
  ⟨36893488181778841607,277093640,⟨(1),(0)⟩⟩,
  ⟨36893488181778841609,277093640,⟨(2),(0)⟩⟩,
  ⟨36893523366150930441,277093640,⟨(1),(0)⟩⟩,
  ⟨36893523366150930443,277093640,⟨(1),(0)⟩⟩,
  ⟨36929516978797805577,277093640,⟨(1),(0)⟩⟩,
  ⟨36929516978797805579,277093640,⟨(1),(0)⟩⟩,
  ⟨0,277094664,⟨(1),(0)⟩⟩,
  ⟨2,277094664,⟨(7),(0)⟩⟩,
  ⟨4,277094664,⟨(12),(0)⟩⟩,
  ⟨6,277094664,⟨(4),(0)⟩⟩,
  ⟨1048578,277094664,⟨(1),(0)⟩⟩,
  ⟨1048580,277094664,⟨(6),(0)⟩⟩,
  ⟨1048582,277094664,⟨(8),(0)⟩⟩,
  ⟨33554434,277094664,⟨(1),(0)⟩⟩,
  ⟨33554436,277094664,⟨(6),(0)⟩⟩,
  ⟨33554438,277094664,⟨(8),(0)⟩⟩,
  ⟨1073741826,277094664,⟨(1),(0)⟩⟩,
  ⟨1073741828,277094664,⟨(6),(0)⟩⟩,
  ⟨1073741830,277094664,⟨(8),(0)⟩⟩,
  ⟨1073741832,277094664,⟨(2),(0)⟩⟩,
  ⟨1074790404,277094664,⟨(1),(0)⟩⟩,
  ⟨1074790406,277094664,⟨(5),(0)⟩⟩,
  ⟨1074790408,277094664,⟨(5),(0)⟩⟩,
  ⟨1107296260,277094664,⟨(1),(0)⟩⟩,
  ⟨1107296262,277094664,⟨(5),(0)⟩⟩,
  ⟨1107296264,277094664,⟨(5),(0)⟩⟩,
  ⟨68719476740,277094664,⟨(1),(0)⟩⟩,
  ⟨68719476742,277094664,⟨(5),(0)⟩⟩,
  ⟨68719476744,277094664,⟨(5),(0)⟩⟩,
  ⟨35184372088834,277094664,⟨(1),(0)⟩⟩,
  ⟨35184372088836,277094664,⟨(6),(0)⟩⟩,
  ⟨35184372088838,277094664,⟨(8),(0)⟩⟩,
  ⟨35184372088840,277094664,⟨(2),(0)⟩⟩,
  ⟨35184373137412,277094664,⟨(1),(0)⟩⟩,
  ⟨35184373137414,277094664,⟨(5),(0)⟩⟩,
  ⟨35184373137416,277094664,⟨(5),(0)⟩⟩,
  ⟨35184405643268,277094664,⟨(1),(0)⟩⟩,
  ⟨35184405643270,277094664,⟨(5),(0)⟩⟩,
  ⟨35184405643272,277094664,⟨(5),(0)⟩⟩,
  ⟨35185445830660,277094664,⟨(1),(0)⟩⟩,
  ⟨35185445830662,277094664,⟨(5),(0)⟩⟩,
  ⟨35185445830664,277094664,⟨(5),(0)⟩⟩,
  ⟨35185445830666,277094664,⟨(1),(0)⟩⟩,
  ⟨35185446879238,277094664,⟨(1),(0)⟩⟩,
  ⟨35185446879240,277094664,⟨(4),(0)⟩⟩,
  ⟨35185446879242,277094664,⟨(3),(0)⟩⟩,
  ⟨35185479385094,277094664,⟨(1),(0)⟩⟩,
  ⟨35185479385096,277094664,⟨(4),(0)⟩⟩,
  ⟨35185479385098,277094664,⟨(3),(0)⟩⟩,
  ⟨35253091565574,277094664,⟨(1),(0)⟩⟩,
  ⟨35253091565576,277094664,⟨(4),(0)⟩⟩,
  ⟨35253091565578,277094664,⟨(3),(0)⟩⟩,
  ⟨36028797018963970,277094664,⟨(2),(0)⟩⟩,
  ⟨36028797018963972,277094664,⟨(12),(0)⟩⟩,
  ⟨36028797018963974,277094664,⟨(16),(0)⟩⟩,
  ⟨36028797018963976,277094664,⟨(4),(0)⟩⟩,
  ⟨36028797020012548,277094664,⟨(2),(0)⟩⟩,
  ⟨36028797020012550,277094664,⟨(10),(0)⟩⟩,
  ⟨36028797020012552,277094664,⟨(10),(0)⟩⟩,
  ⟨36028797052518404,277094664,⟨(2),(0)⟩⟩,
  ⟨36028797052518406,277094664,⟨(10),(0)⟩⟩,
  ⟨36028797052518408,277094664,⟨(10),(0)⟩⟩,
  ⟨36028798092705796,277094664,⟨(2),(0)⟩⟩,
  ⟨36028798092705798,277094664,⟨(10),(0)⟩⟩,
  ⟨36028798092705800,277094664,⟨(9),(0)⟩⟩,
  ⟨36028798092705802,277094664,⟨(1),(0)⟩⟩,
  ⟨36028798093754374,277094664,⟨(2),(0)⟩⟩,
  ⟨36028798093754376,277094664,⟨(8),(0)⟩⟩,
  ⟨36028798093754378,277094664,⟨(5),(0)⟩⟩,
  ⟨36028798126260230,277094664,⟨(2),(0)⟩⟩,
  ⟨36028798126260232,277094664,⟨(8),(0)⟩⟩,
  ⟨36028798126260234,277094664,⟨(5),(0)⟩⟩,
  ⟨36028865738440710,277094664,⟨(2),(0)⟩⟩,
  ⟨36028865738440712,277094664,⟨(8),(0)⟩⟩,
  ⟨36028865738440714,277094664,⟨(5),(0)⟩⟩,
  ⟨36063981391052804,277094664,⟨(1),(0)⟩⟩,
  ⟨36063981391052806,277094664,⟨(5),(0)⟩⟩,
  ⟨36063981391052808,277094664,⟨(5),(0)⟩⟩,
  ⟨36063981391052810,277094664,⟨(1),(0)⟩⟩,
  ⟨36063981392101382,277094664,⟨(1),(0)⟩⟩,
  ⟨36063981392101384,277094664,⟨(4),(0)⟩⟩,
  ⟨36063981392101386,277094664,⟨(3),(0)⟩⟩,
  ⟨36063981424607238,277094664,⟨(1),(0)⟩⟩,
  ⟨36063981424607240,277094664,⟨(4),(0)⟩⟩,
  ⟨36063981424607242,277094664,⟨(3),(0)⟩⟩,
  ⟨36063982464794630,277094664,⟨(1),(0)⟩⟩,
  ⟨36063982464794632,277094664,⟨(4),(0)⟩⟩,
  ⟨36063982464794634,277094664,⟨(2),(0)⟩⟩,
  ⟨36063982465843208,277094664,⟨(1),(0)⟩⟩,
  ⟨36063982465843210,277094664,⟨(3),(0)⟩⟩,
  ⟨36063982465843212,277094664,⟨(1),(0)⟩⟩,
  ⟨36063982498349064,277094664,⟨(1),(0)⟩⟩,
  ⟨36063982498349066,277094664,⟨(3),(0)⟩⟩,
  ⟨36063982498349068,277094664,⟨(1),(0)⟩⟩,
  ⟨36064050110529544,277094664,⟨(1),(0)⟩⟩,
  ⟨36064050110529546,277094664,⟨(3),(0)⟩⟩,
  ⟨36064050110529548,277094664,⟨(1),(0)⟩⟩,
  ⟨1152921504606846978,277094664,⟨(1),(0)⟩⟩,
  ⟨1152921504606846980,277094664,⟨(6),(0)⟩⟩,
  ⟨1152921504606846982,277094664,⟨(8),(0)⟩⟩,
  ⟨1152921504606846984,277094664,⟨(2),(0)⟩⟩,
  ⟨1152921504607895556,277094664,⟨(1),(0)⟩⟩,
  ⟨1152921504607895558,277094664,⟨(5),(0)⟩⟩,
  ⟨1152921504607895560,277094664,⟨(5),(0)⟩⟩,
  ⟨1152921504640401412,277094664,⟨(1),(0)⟩⟩,
  ⟨1152921504640401414,277094664,⟨(5),(0)⟩⟩,
  ⟨1152921504640401416,277094664,⟨(5),(0)⟩⟩,
  ⟨1152956688978935812,277094664,⟨(1),(0)⟩⟩,
  ⟨1152956688978935814,277094664,⟨(5),(0)⟩⟩,
  ⟨1152956688978935816,277094664,⟨(5),(0)⟩⟩,
  ⟨1152956688978935818,277094664,⟨(1),(0)⟩⟩,
  ⟨1152956688979984390,277094664,⟨(1),(0)⟩⟩,
  ⟨1152956688979984392,277094664,⟨(4),(0)⟩⟩,
  ⟨1152956688979984394,277094664,⟨(3),(0)⟩⟩,
  ⟨1152956689012490246,277094664,⟨(1),(0)⟩⟩,
  ⟨1152956689012490248,277094664,⟨(4),(0)⟩⟩,
  ⟨1152956689012490250,277094664,⟨(3),(0)⟩⟩,
  ⟨1188950301625810948,277094664,⟨(2),(0)⟩⟩,
  ⟨1188950301625810950,277094664,⟨(10),(0)⟩⟩,
  ⟨1188950301625810952,277094664,⟨(9),(0)⟩⟩,
  ⟨1188950301625810954,277094664,⟨(1),(0)⟩⟩,
  ⟨1188950301626859526,277094664,⟨(2),(0)⟩⟩,
  ⟨1188950301626859528,277094664,⟨(8),(0)⟩⟩,
  ⟨1188950301626859530,277094664,⟨(5),(0)⟩⟩,
  ⟨1188950301659365382,277094664,⟨(2),(0)⟩⟩,
  ⟨1188950301659365384,277094664,⟨(8),(0)⟩⟩,
  ⟨1188950301659365386,277094664,⟨(5),(0)⟩⟩,
  ⟨1188985485997899782,277094664,⟨(1),(0)⟩⟩,
  ⟨1188985485997899784,277094664,⟨(4),(0)⟩⟩,
  ⟨1188985485997899786,277094664,⟨(2),(0)⟩⟩,
  ⟨1188985485998948360,277094664,⟨(1),(0)⟩⟩,
  ⟨1188985485998948362,277094664,⟨(3),(0)⟩⟩,
  ⟨1188985485998948364,277094664,⟨(1),(0)⟩⟩,
  ⟨1188985486031454216,277094664,⟨(1),(0)⟩⟩,
  ⟨1188985486031454218,277094664,⟨(3),(0)⟩⟩,
  ⟨1188985486031454220,277094664,⟨(1),(0)⟩⟩,
  ⟨36893488147419103234,277094664,⟨(1),(0)⟩⟩,
  ⟨36893488147419103236,277094664,⟨(6),(0)⟩⟩,
  ⟨36893488147419103238,277094664,⟨(8),(0)⟩⟩,
  ⟨36893488147419103240,277094664,⟨(2),(0)⟩⟩,
  ⟨36893488147420151812,277094664,⟨(1),(0)⟩⟩,
  ⟨36893488147420151814,277094664,⟨(5),(0)⟩⟩,
  ⟨36893488147420151816,277094664,⟨(5),(0)⟩⟩,
  ⟨36893488147452657668,277094664,⟨(1),(0)⟩⟩,
  ⟨36893488147452657670,277094664,⟨(5),(0)⟩⟩,
  ⟨36893488147452657672,277094664,⟨(5),(0)⟩⟩,
  ⟨36893488148492845060,277094664,⟨(1),(0)⟩⟩,
  ⟨36893488148492845062,277094664,⟨(5),(0)⟩⟩,
  ⟨36893488148492845064,277094664,⟨(4),(0)⟩⟩,
  ⟨36893488148493893638,277094664,⟨(1),(0)⟩⟩,
  ⟨36893488148493893640,277094664,⟨(4),(0)⟩⟩,
  ⟨36893488148493893642,277094664,⟨(2),(0)⟩⟩,
  ⟨36893488148526399494,277094664,⟨(1),(0)⟩⟩,
  ⟨36893488148526399496,277094664,⟨(4),(0)⟩⟩,
  ⟨36893488148526399498,277094664,⟨(2),(0)⟩⟩,
  ⟨36893488216138579974,277094664,⟨(1),(0)⟩⟩,
  ⟨36893488216138579976,277094664,⟨(4),(0)⟩⟩,
  ⟨36893488216138579978,277094664,⟨(2),(0)⟩⟩,
  ⟨36893523331791192068,277094664,⟨(1),(0)⟩⟩,
  ⟨36893523331791192070,277094664,⟨(5),(0)⟩⟩,
  ⟨36893523331791192072,277094664,⟨(5),(0)⟩⟩,
  ⟨36893523331791192074,277094664,⟨(1),(0)⟩⟩,
  ⟨36893523331792240646,277094664,⟨(1),(0)⟩⟩,
  ⟨36893523331792240648,277094664,⟨(4),(0)⟩⟩,
  ⟨36893523331792240650,277094664,⟨(3),(0)⟩⟩,
  ⟨36893523331824746502,277094664,⟨(1),(0)⟩⟩,
  ⟨36893523331824746504,277094664,⟨(4),(0)⟩⟩,
  ⟨36893523331824746506,277094664,⟨(3),(0)⟩⟩,
  ⟨36893523332864933894,277094664,⟨(1),(0)⟩⟩,
  ⟨36893523332864933896,277094664,⟨(4),(0)⟩⟩,
  ⟨36893523332864933898,277094664,⟨(2),(0)⟩⟩,
  ⟨36893523332865982472,277094664,⟨(1),(0)⟩⟩,
  ⟨36893523332865982474,277094664,⟨(3),(0)⟩⟩,
  ⟨36893523332865982476,277094664,⟨(1),(0)⟩⟩,
  ⟨36893523332898488328,277094664,⟨(1),(0)⟩⟩,
  ⟨36893523332898488330,277094664,⟨(3),(0)⟩⟩,
  ⟨36893523332898488332,277094664,⟨(1),(0)⟩⟩,
  ⟨36893523400510668808,277094664,⟨(1),(0)⟩⟩,
  ⟨36893523400510668810,277094664,⟨(3),(0)⟩⟩,
  ⟨36893523400510668812,277094664,⟨(1),(0)⟩⟩,
  ⟨36929516944438067204,277094664,⟨(1),(0)⟩⟩,
  ⟨36929516944438067206,277094664,⟨(5),(0)⟩⟩,
  ⟨36929516944438067208,277094664,⟨(5),(0)⟩⟩,
  ⟨36929516944438067210,277094664,⟨(1),(0)⟩⟩,
  ⟨36929516944439115782,277094664,⟨(1),(0)⟩⟩,
  ⟨36929516944439115784,277094664,⟨(4),(0)⟩⟩,
  ⟨36929516944439115786,277094664,⟨(3),(0)⟩⟩,
  ⟨36929516944471621638,277094664,⟨(1),(0)⟩⟩,
  ⟨36929516944471621640,277094664,⟨(4),(0)⟩⟩,
  ⟨36929516944471621642,277094664,⟨(3),(0)⟩⟩,
  ⟨36929516945511809030,277094664,⟨(1),(0)⟩⟩,
  ⟨36929516945511809032,277094664,⟨(4),(0)⟩⟩,
  ⟨36929516945511809034,277094664,⟨(2),(0)⟩⟩,
  ⟨36929516945512857608,277094664,⟨(1),(0)⟩⟩,
  ⟨36929516945512857610,277094664,⟨(3),(0)⟩⟩,
  ⟨36929516945512857612,277094664,⟨(1),(0)⟩⟩,
  ⟨36929516945545363464,277094664,⟨(1),(0)⟩⟩,
  ⟨36929516945545363466,277094664,⟨(3),(0)⟩⟩,
  ⟨36929516945545363468,277094664,⟨(1),(0)⟩⟩,
  ⟨36929517013157543944,277094664,⟨(1),(0)⟩⟩,
  ⟨36929517013157543946,277094664,⟨(3),(0)⟩⟩,
  ⟨36929517013157543948,277094664,⟨(1),(0)⟩⟩,
  ⟨38046409652025950212,277094664,⟨(1),(0)⟩⟩,
  ⟨38046409652025950214,277094664,⟨(5),(0)⟩⟩,
  ⟨38046409652025950216,277094664,⟨(4),(0)⟩⟩,
  ⟨38046409652026998790,277094664,⟨(1),(0)⟩⟩,
  ⟨38046409652026998792,277094664,⟨(4),(0)⟩⟩,
  ⟨38046409652026998794,277094664,⟨(2),(0)⟩⟩,
  ⟨38046409652059504646,277094664,⟨(1),(0)⟩⟩,
  ⟨38046409652059504648,277094664,⟨(4),(0)⟩⟩,
  ⟨38046409652059504650,277094664,⟨(2),(0)⟩⟩,
  ⟨38046444836398039046,277094664,⟨(1),(0)⟩⟩,
  ⟨38046444836398039048,277094664,⟨(4),(0)⟩⟩,
  ⟨38046444836398039050,277094664,⟨(2),(0)⟩⟩,
  ⟨38046444836399087624,277094664,⟨(1),(0)⟩⟩,
  ⟨38046444836399087626,277094664,⟨(3),(0)⟩⟩,
  ⟨38046444836399087628,277094664,⟨(1),(0)⟩⟩,
  ⟨38046444836431593480,277094664,⟨(1),(0)⟩⟩,
  ⟨38046444836431593482,277094664,⟨(3),(0)⟩⟩,
  ⟨38046444836431593484,277094664,⟨(1),(0)⟩⟩,
  ⟨38082438449044914182,277094664,⟨(1),(0)⟩⟩,
  ⟨38082438449044914184,277094664,⟨(4),(0)⟩⟩,
  ⟨38082438449044914186,277094664,⟨(2),(0)⟩⟩,
  ⟨38082438449045962760,277094664,⟨(1),(0)⟩⟩,
  ⟨38082438449045962762,277094664,⟨(3),(0)⟩⟩,
  ⟨38082438449045962764,277094664,⟨(1),(0)⟩⟩,
  ⟨38082438449078468616,277094664,⟨(1),(0)⟩⟩,
  ⟨38082438449078468618,277094664,⟨(3),(0)⟩⟩,
  ⟨38082438449078468620,277094664,⟨(1),(0)⟩⟩,
  ⟨2361183241434822606852,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361183241434822606854,277094664,⟨(-5),(0)⟩⟩,
  ⟨2361183241434822606856,277094664,⟨(-4),(0)⟩⟩,
  ⟨2361183241434823655430,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361183241434823655432,277094664,⟨(-4),(0)⟩⟩,
  ⟨2361183241434823655434,277094664,⟨(-2),(0)⟩⟩,
  ⟨2361183241434856161286,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361183241434856161288,277094664,⟨(-4),(0)⟩⟩,
  ⟨2361183241434856161290,277094664,⟨(-2),(0)⟩⟩,
  ⟨2361183276619194695686,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361183276619194695688,277094664,⟨(-4),(0)⟩⟩,
  ⟨2361183276619194695690,277094664,⟨(-2),(0)⟩⟩,
  ⟨2361183276619195744264,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361183276619195744266,277094664,⟨(-3),(0)⟩⟩,
  ⟨2361183276619195744268,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361183276619228250120,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361183276619228250122,277094664,⟨(-3),(0)⟩⟩,
  ⟨2361183276619228250124,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361219270231841570822,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361219270231841570824,277094664,⟨(-4),(0)⟩⟩,
  ⟨2361219270231841570826,277094664,⟨(-2),(0)⟩⟩,
  ⟨2361219270231842619400,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361219270231842619402,277094664,⟨(-3),(0)⟩⟩,
  ⟨2361219270231842619404,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361219270231875125256,277094664,⟨(-1),(0)⟩⟩,
  ⟨2361219270231875125258,277094664,⟨(-3),(0)⟩⟩,
  ⟨2361219270231875125260,277094664,⟨(-1),(0)⟩⟩,
  ⟨34359738373,277095688,⟨(1),(0)⟩⟩,
  ⟨34359738375,277095688,⟨(2),(0)⟩⟩,
  ⟨35218731827207,277095688,⟨(1),(0)⟩⟩,
  ⟨35218731827209,277095688,⟨(1),(0)⟩⟩,
  ⟨36028831378702343,277095688,⟨(2),(0)⟩⟩,
  ⟨36028831378702345,277095688,⟨(3),(0)⟩⟩,
  ⟨36064015750791177,277095688,⟨(1),(0)⟩⟩,
  ⟨36064015750791179,277095688,⟨(1),(0)⟩⟩,
  ⟨36893488181778841607,277095688,⟨(1),(0)⟩⟩,
  ⟨36893488181778841609,277095688,⟨(2),(0)⟩⟩,
  ⟨36893523366150930441,277095688,⟨(1),(0)⟩⟩,
  ⟨36893523366150930443,277095688,⟨(1),(0)⟩⟩,
  ⟨36929516978797805577,277095688,⟨(1),(0)⟩⟩,
  ⟨36929516978797805579,277095688,⟨(1),(0)⟩⟩,
  ⟨36028831378702345,278142216,⟨(1),(0)⟩⟩,
  ⟨36028797018963974,278143240,⟨(1),(0)⟩⟩,
  ⟨36028797020012552,278143240,⟨(1),(0)⟩⟩,
  ⟨36028797052518408,278143240,⟨(1),(0)⟩⟩,
  ⟨36028798092705800,278143240,⟨(1),(0)⟩⟩,
  ⟨36028798093754378,278143240,⟨(1),(0)⟩⟩,
  ⟨36028798126260234,278143240,⟨(1),(0)⟩⟩,
  ⟨36028865738440714,278143240,⟨(1),(0)⟩⟩,
  ⟨1188950301625810952,278143240,⟨(1),(0)⟩⟩,
  ⟨1188950301626859530,278143240,⟨(1),(0)⟩⟩,
  ⟨1188950301659365386,278143240,⟨(1),(0)⟩⟩,
  ⟨1180627649514430267400,309600520,⟨(1),(0)⟩⟩,
  ⟨1180627649514431315978,309600520,⟨(1),(0)⟩⟩,
  ⟨1180627649514463821834,309600520,⟨(1),(0)⟩⟩,
  ⟨1180627649548790005769,309601544,⟨(-1),(0)⟩⟩,
  ⟨1180591620717411303428,310649096,⟨(1),(0)⟩⟩,
  ⟨1180591620717411303430,310649096,⟨(4),(0)⟩⟩,
  ⟨1180591620717411303432,310649096,⟨(2),(0)⟩⟩,
  ⟨1180591620717412352006,310649096,⟨(1),(0)⟩⟩,
  ⟨1180591620717412352008,310649096,⟨(3),(0)⟩⟩,
  ⟨1180591620717444857862,310649096,⟨(1),(0)⟩⟩,
  ⟨1180591620717444857864,310649096,⟨(3),(0)⟩⟩,
  ⟨1180591655901783392262,310649096,⟨(1),(0)⟩⟩,
  ⟨1180591655901783392264,310649096,⟨(3),(0)⟩⟩,
  ⟨1180591655901783392266,310649096,⟨(1),(0)⟩⟩,
  ⟨1180591655901784440840,310649096,⟨(1),(0)⟩⟩,
  ⟨1180591655901784440842,310649096,⟨(2),(0)⟩⟩,
  ⟨1180591655901816946696,310649096,⟨(1),(0)⟩⟩,
  ⟨1180591655901816946698,310649096,⟨(2),(0)⟩⟩,
  ⟨1180627649514430267398,310649096,⟨(1),(0)⟩⟩,
  ⟨1180627649514430267400,310649096,⟨(3),(0)⟩⟩,
  ⟨1180627649514430267402,310649096,⟨(1),(0)⟩⟩,
  ⟨1180627649514431315976,310649096,⟨(1),(0)⟩⟩,
  ⟨1180627649514431315978,310649096,⟨(2),(0)⟩⟩,
  ⟨1180627649514463821832,310649096,⟨(1),(0)⟩⟩,
  ⟨1180627649514463821834,310649096,⟨(2),(0)⟩⟩,
  ⟨1180591620751771041799,310650120,⟨(1),(0)⟩⟩,
  ⟨1180591620751771041801,310650120,⟨(2),(0)⟩⟩,
  ⟨1180591655936143130633,310650120,⟨(1),(0)⟩⟩,
  ⟨1180591655936143130635,310650120,⟨(1),(0)⟩⟩,
  ⟨1180627649548790005769,310650120,⟨(1),(0)⟩⟩,
  ⟨1180627649548790005771,310650120,⟨(1),(0)⟩⟩
]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

/-- Standalone purely integer data kernel for the same degree-shifted
radix determinant algorithm. It needs no real/complex analytic imports.
The separately checked bridge identifies these computations with the
mathematically proved radix determinant, rather than assuming a native
result. -/
structure PureRadixTerm where
  powerCode : ℕ
  angleCode : ℕ
  re : ℤ
  im : ℤ
  deriving DecidableEq

abbrev PureRadixPoly := List PureRadixTerm
abbrev PureRadixMatrix (k : ℕ) := Fin k→Fin k→PureRadixPoly

def pureRadixMul (a b : PureRadixTerm) : PureRadixTerm :=
  ⟨a.powerCode+b.powerCode,a.angleCode+b.angleCode,a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩

def pureRadixScale (c : ℤ) (a : PureRadixTerm) : PureRadixTerm :=
  ⟨a.powerCode,a.angleCode,c*a.re,c*a.im⟩

def pureRadixOne : PureRadixTerm := ⟨0,0,1,0⟩

def pureRadixKey (a : PureRadixTerm) : ℕ×ℕ := (a.angleCode,a.powerCode)

def pureRadixKeyLE (a b : PureRadixTerm) : Bool :=
  if a.angleCode=b.angleCode then decide (a.powerCode≤b.powerCode) else decide (a.angleCode≤b.angleCode)

def pureRadixMergeFuel {α : Type*} (cmp : α→α→Bool) : ℕ→List α→List α→List α
  | 0,l,r=>l++r
  | _+1,[],r=>r
  | _+1,l,[]=>l
  | n+1,a::l,b::r=>if cmp a b then a::pureRadixMergeFuel cmp n l (b::r)
    else b::pureRadixMergeFuel cmp n (a::l) r

def pureRadixSortFuel {α : Type*} (cmp : α→α→Bool) : ℕ→List α→List α
  | 0,l=>l
  | n+1,l=>if l.length≤1 then l else
    pureRadixMergeFuel cmp l.length (pureRadixSortFuel cmp n (l.take (l.length/2)))
      (pureRadixSortFuel cmp n (l.drop (l.length/2)))

def pureRadixCollect : PureRadixPoly→PureRadixPoly
  | []=>[]
  | a::r=>match pureRadixCollect r with
    | []=>[a]
    | b::q=>if pureRadixKey a=pureRadixKey b then
        ⟨a.powerCode,a.angleCode,a.re+b.re,a.im+b.im⟩::q
      else a::b::q

def pureRadixNormalize (p : PureRadixPoly) : PureRadixPoly :=
  (pureRadixCollect (pureRadixSortFuel pureRadixKeyLE p.length p)).filter
    (fun a=>a.re≠0∨a.im≠0)

def pureRadixPolyMul (a b : PureRadixPoly) : PureRadixPoly :=
  a.flatMap fun p=>b.map (pureRadixMul p)

def pureRadixRowScore {k : ℕ} (A : PureRadixMatrix k) (i : Fin k) : ℕ×ℕ :=
  let e:=List.ofFn (A i)
  ((e.filter fun r=>r≠[]).length,(e.map List.length).sum)

def pureRadixPickRow {k : ℕ} (A : PureRadixMatrix (k+1)) : Fin (k+1) :=
  (List.finRange (k+1)).foldl (fun i j=>if (pureRadixRowScore A j).1<(pureRadixRowScore A i).1 ∨
    ((pureRadixRowScore A j).1=(pureRadixRowScore A i).1 ∧ (pureRadixRowScore A j).2<(pureRadixRowScore A i).2) then j else i) 0

def pureRadixExpand {k : ℕ} (A : PureRadixMatrix (k+1)) (i : Fin (k+1))
    (C : Fin (k+1)→PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (pureRadixPolyMul (C j) (A i j)).map (pureRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten)

def pureRadixSparseDet : (k : ℕ)→PureRadixMatrix k→PureRadixPoly
  | 0,_=>[pureRadixOne]
  | k+1,A=>
    let i:=pureRadixPickRow A
    pureRadixExpand A i (fun j=>if A i j=[] then [] else
      pureRadixSparseDet k (fun u v=>A (i.succAbove u) (j.succAbove v)))

def pureRadixZeroPhase (d : ℕ) : ℕ→ℕ
  | 0=>0
  | m+1=>d+32*pureRadixZeroPhase d m

def pureRadixNonconstant (m d : ℕ) (p : PureRadixPoly) : PureRadixPoly :=
  p.filter fun a=>a.angleCode≠pureRadixZeroPhase d m

def pureRadixExpandGap (m : ℕ) {k : ℕ} (A : PureRadixMatrix (k+1)) (i : Fin (k+1))
    (C : Fin (k+1)→PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize (pureRadixNonconstant m (k+1) ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (pureRadixPolyMul (C j) (A i j)).map (pureRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten))

def pureRadixRootGapPoly (m : ℕ) {k : ℕ} (A : PureRadixMatrix (k+1)) : PureRadixPoly :=
  let i:=pureRadixPickRow A
  pureRadixExpandGap m A i (fun j=>if A i j=[] then [] else
    pureRadixSparseDet k (fun u v=>A (i.succAbove u) (j.succAbove v)))

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

def expPSDBase {n : ℕ} (k : Fin n→ℕ) (a b : Fin n) : Fin n→ℕ :=
  fun i=>k i-expSingle a 1 i-expSingle b 1 i

def expPSDStep {n m : ℕ} (a b s p : Fin n) (r : ExpRawTerm n m) : ExpRawPoly n m :=
  if 0<r.key.power a ∧ 0<r.key.power b then
    let base := expPSDBase r.key.power a b
    [⟨r.coeff,⟨fun i=>base i+expSingle p 1 i,r.key.phase⟩⟩,
     ⟨r.coeff,⟨fun i=>base i+expSingle s 2 i,r.key.phase⟩⟩]
  else [r]

lemma expPSDBase_eq {n : ℕ} (k : Fin n→ℕ) (a b : Fin n)
    (hab : a≠b) (ha : 0<k a) (hb : 0<k b) :
    k=(fun i=>(expPSDBase k a b i+expSingle a 1 i)+expSingle b 1 i) := by
  funext i
  by_cases hia : i=a
  · subst i; simp [expPSDBase,expSingle,hab] <;> omega
  · by_cases hib : i=b
    · subst i; simp [expPSDBase,expSingle,hab.symm] <;> omega
    · simp [expPSDBase,expSingle,hia,hib]

lemma expPSDStep_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (h : v a*v b=v p+(v s)^2)
    (r : ExpRawTerm n m) : expRawSum v θ (expPSDStep a b s p r)=expRawEval v θ r := by
  by_cases H : 0<r.key.power a ∧ 0<r.key.power b
  · have E := expPSDBase_eq r.key.power a b hab H.1 H.2
    have G : expMono v r.key.power=expMono v (expPSDBase r.key.power a b)*(v p+(v s)^2) := by
      conv_lhs=>rw [E]
      rw [expMono_add,expMono_add,expMono_single,expMono_single,pow_one,pow_one,mul_assoc,h]
    rw [expPSDStep,if_pos H]
    simp only [expRawSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,expRawEval,
      expMono_add,expMono_single,pow_one,G]
    push_cast
    ring
  · simp [expPSDStep,H,expRawSum]

def expPSDPolyStep {n m : ℕ} (a b s p : Fin n) (r : ExpRawPoly n m) : ExpRawPoly n m :=
  r.flatMap (expPSDStep a b s p)

lemma expPSDPolyStep_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (h : v a*v b=v p+(v s)^2)
    (r : ExpRawPoly n m) : expRawSum v θ (expPSDPolyStep a b s p r)=expRawSum v θ r := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    change expRawSum v θ (expPSDStep a b s p t++expPSDPolyStep a b s p r)=_
    rw [expRawSum_append,expPSDStep_eval v θ a b s p hab h,ih]
    rfl

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

noncomputable def expRawGap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) : ℂ :=
  expRawSum v 0 p-expRawSum v θ p

lemma expAngle_zero {m : ℕ} (q : Fin m→ℤ) : expAngle 0 q=0 := by simp [expAngle]

lemma expRawEval_re_pure {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m)
    (h : t.coeff.im=0) :
    (expRawEval v θ t).re=(t.coeff.re:ℝ)*expMono v t.key.power*Real.cos (expAngle θ t.key.phase) := by
  simp [expRawEval,expGEval,h,Complex.mul_re,Complex.mul_im,phase_re]

noncomputable def expRawGapTerm {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m) : ℝ :=
  (t.coeff.re:ℝ)*expTermValue v θ t.key

noncomputable def expRawGapSum {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) : ℝ :=
  (p.map (expRawGapTerm v θ)).sum

theorem expRawGap_re_eq {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m)
    (h : ∀ a∈p,a.coeff.im=0) :
    (expRawGap v θ p).re=expRawGapSum v θ p := by
  induction p with
  | nil => simp [expRawGap,expRawSum,expRawGapSum]
  | cons a p ih =>
    have H := h a (by simp)
    have G := ih (fun t ht=>h t (List.mem_cons_of_mem _ ht))
    simp only [expRawGap,expRawSum,expRawGapSum,List.map_cons,List.sum_cons,Complex.sub_re,
      Complex.add_re,expRawEval_re_pure v 0 a H,expRawEval_re_pure v θ a H,expAngle_zero,
      Real.cos_zero,mul_one,expRawGapTerm,expTermValue,rgap] at G ⊢
    linear_combination G

def expRawCanonical {n m : ℕ} (t : ExpRawTerm n m) : ExpRawTerm n m :=
  let q := t.key.phase
  let r := fun i=> -q i
  ⟨t.coeff,⟨t.key.power,if compare (List.ofFn q) (List.ofFn r)=.lt then r else q⟩⟩

lemma expRawCanonical_gap_term {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m) :
    expRawGapTerm v θ (expRawCanonical t)=expRawGapTerm v θ t := by
  unfold expRawCanonical expRawGapTerm expTermValue
  dsimp only
  split
  · rw [expAngle_neg,rgap_neg]
  · rfl

theorem expRawCanonical_gap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) :
    expRawGapSum v θ (p.map expRawCanonical)=expRawGapSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change expRawGapTerm v θ (expRawCanonical a)+expRawGapSum v θ (p.map expRawCanonical)=_
    rw [expRawCanonical_gap_term,ih]
    rfl

def expRawNonconstant {n m : ℕ} (t : ExpRawTerm n m) : Prop := ∃ i,t.key.phase i≠0
instance {n m : ℕ} (t : ExpRawTerm n m) : Decidable (expRawNonconstant t) := by
  unfold expRawNonconstant; infer_instance

def expRawNonconstantTerms {n m : ℕ} (p : ExpRawPoly n m) : ExpRawPoly n m :=
  p.filter fun t=>decide (expRawNonconstant t)

lemma expRawGapTerm_constant {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m)
    (h : ¬expRawNonconstant t) : expRawGapTerm v θ t=0 := by
  have H (i : Fin m) : t.key.phase i=0 := by
    by_contra hn
    exact h ⟨i,hn⟩
  have E : expAngle θ t.key.phase=0 := by simp [expAngle,H]
  simp [expRawGapTerm,expTermValue,E,rgap]

theorem expRawNonconstant_gap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) :
    expRawGapSum v θ (expRawNonconstantTerms p)=expRawGapSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : expRawNonconstant a
    · simp [expRawNonconstantTerms,expRawGapSum,h] at ih ⊢
      rw [ih]
    · simp [expRawNonconstantTerms,expRawGapSum,h,expRawGapTerm_constant v θ a h] at ih ⊢
      exact ih

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidTwoAdjacent
open scoped Matrix BigOperators

noncomputable def expRadixGap {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) : ℂ :=
  expRadixSum d v (0 : Fin m→ℝ) p-expRadixSum d v θ p

def expRadixZeroPhase (m d : ℕ) : ℕ := expRadixEncode m (fun _=>d)

def expRadixNonconstant (m d : ℕ) (p : ExpRadixPoly) : ExpRadixPoly :=
  p.filter fun t=>t.angleCode≠expRadixZeroPhase m d

lemma expRadixZeroPhase_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : ExpRadixTerm)
    (hd : d<32) (h : a.angleCode=expRadixZeroPhase m d) :
    expRadixEval d v (0 : Fin m→ℝ) a=expRadixEval d v θ a := by
  have E : (expRadixRaw n m d a).key.phase=fun _=>0 := by
    funext i
    change (expRadixDecode m a.angleCode i:ℤ)-(d:ℤ)=0
    rw [h,expRadixZeroPhase,expRadixDecode_encode m (fun _=>d) (fun _=>hd)]
    simp
  unfold expRadixEval
  simp [expRawEval,E,expAngle,phase_zero]

lemma expRadixGap_cons {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : ExpRadixTerm) (p : ExpRadixPoly) :
    expRadixGap d v θ (a::p)=expRadixEval d v (0 : Fin m→ℝ) a-expRadixEval d v θ a+expRadixGap d v θ p := by
  unfold expRadixGap expRadixSum
  simp only [List.map_cons,List.sum_cons]
  ring

theorem expRadixNonconstant_gap {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRadixPoly) (hd : d<32) : expRadixGap d v θ (expRadixNonconstant m d p)=expRadixGap d v θ p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    have E : expRadixNonconstant m d (a::p)=if a.angleCode=expRadixZeroPhase m d then expRadixNonconstant m d p
      else a::expRadixNonconstant m d p := by
      by_cases h : a.angleCode=expRadixZeroPhase m d <;> simp [expRadixNonconstant,h]
    rw [E,expRadixGap_cons]
    by_cases h : a.angleCode=expRadixZeroPhase m d
    · rw [if_pos h,ih,expRadixZeroPhase_eval d v θ a hd h,sub_self,zero_add]
    · rw [if_neg h,expRadixGap_cons,ih]

/-- At the final row only, exact degree-shifted zero phase may be
omitted before numeric sorting and merging. -/
def expRadixExpandGap (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) : ExpRadixPoly :=
  expRadixNormalize (expRadixNonconstant m (k+1) ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (expRadixPolyMul (C j) (A i j)).map (expRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten))

lemma expRadixExpandGap_eq {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) (hk : k+1<32) :
    expRadixGap (k+1) v θ (expRadixExpandGap m A i C)=expRadixGap (k+1) v θ (expRadixExpand A i C) := by
  unfold expRadixExpandGap expRadixExpand
  have norm (p : ExpRadixPoly) : expRadixGap (k+1) v θ (expRadixNormalize p)=expRadixGap (k+1) v θ p := by
    unfold expRadixGap
    rw [expRadixNormalize_eval,expRadixNormalize_eval]
  rw [norm,norm,expRadixNonconstant_gap _ v θ _ hk]

def expRadixRootGapPoly (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) : ExpRadixPoly :=
  let i:=expRadixPickRow A
  expRadixExpandGap m A i (fun j=>if A i j=[] then [] else expRadixSparseDet k (A.submatrix i.succAbove j.succAbove))

theorem expRadixRootGapPoly_eval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (HA : expRadixMatrixGood n m (k+1) A) (hk : k+1≤15) :
    expRadixGap (k+1) v θ (expRadixRootGapPoly m A)=
      (expRadixMatrixEval v (0 : Fin m→ℝ) A).det-(expRadixMatrixEval v θ A).det := by
  unfold expRadixRootGapPoly
  rw [expRadixExpandGap_eq v θ _ _ _ (by omega)]
  change expRadixGap (k+1) v θ (expRadixSparseDet (k+1) A)=_
  unfold expRadixGap
  rw [(expRadixSparseDet_correct v (0 : Fin m→ℝ) (k+1) A HA hk).2,
    (expRadixSparseDet_correct v θ (k+1) A HA hk).2]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidFourAdjacent

/-- The narrow implementation is a lossless change of record layout,
with the same numeric keys and Gaussian integer coefficients. -/
def expRadixToPure (a : ExpRadixTerm) : PureRadixTerm :=
  ⟨a.powerCode,a.angleCode,a.coeff.re,a.coeff.im⟩
def pureRadixToExp (a : PureRadixTerm) : ExpRadixTerm :=
  ⟨a.powerCode,a.angleCode,⟨a.re,a.im⟩⟩

@[simp] lemma pureRadixToExp_toPure (a : ExpRadixTerm) : pureRadixToExp (expRadixToPure a)=a := by
  cases a with
  | mk p q c=>cases c;rfl

lemma expRadixToPure_list_injective : Function.Injective (List.map expRadixToPure) := by
  intro a b h
  have E := congrArg (List.map pureRadixToExp) h
  simpa [List.map_map,Function.comp_def] using E

lemma expRadixToPure_mul (a b : ExpRadixTerm) :
    expRadixToPure (expRadixMul a b)=pureRadixMul (expRadixToPure a) (expRadixToPure b) := rfl
lemma expRadixToPure_scale (c : ℤ) (a : ExpRadixTerm) :
    expRadixToPure (expRadixScale c a)=pureRadixScale c (expRadixToPure a) := rfl
lemma expRadixToPure_key (a : ExpRadixTerm) : pureRadixKey (expRadixToPure a)=expRadixKey a := rfl
lemma expRadixToPure_keyLE (a b : ExpRadixTerm) :
    pureRadixKeyLE (expRadixToPure a) (expRadixToPure b)=expRadixKeyLE a b := rfl

lemma pureRadixMerge_map {α β : Type*} (f : α→β) (ca : α→α→Bool) (cb : β→β→Bool)
    (h : ∀ a b,cb (f a) (f b)=ca a b) (n : ℕ) (l r : List α) :
    (starMergeFuel ca n l r).map f=pureRadixMergeFuel cb n (l.map f) (r.map f) := by
  induction n generalizing l r with
  | zero=>simp [starMergeFuel,pureRadixMergeFuel]
  | succ n ih=>
    cases l with
    | nil=>simp [starMergeFuel,pureRadixMergeFuel]
    | cons a l=>
      cases r with
      | nil=>simp [starMergeFuel,pureRadixMergeFuel]
      | cons b r=>
        by_cases H : ca a b
        · simp only [starMergeFuel,pureRadixMergeFuel,List.map_cons,h,H,if_pos,ih]
        · simp [starMergeFuel,pureRadixMergeFuel,h,H,ih]

lemma pureRadixSort_map {α β : Type*} (f : α→β) (ca : α→α→Bool) (cb : β→β→Bool)
    (h : ∀ a b,cb (f a) (f b)=ca a b) (n : ℕ) (l : List α) :
    (starSortFuel ca n l).map f=pureRadixSortFuel cb n (l.map f) := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>
    by_cases H : l.length≤1
    · simp [starSortFuel,pureRadixSortFuel,H]
    · simp only [starSortFuel,pureRadixSortFuel,List.length_map,if_neg H]
      rw [pureRadixMerge_map f ca cb h,ih,ih]
      simp [List.map_take,List.map_drop]

lemma expRadixCollect_map (p : ExpRadixPoly) :
    (expRadixCollect p).map expRadixToPure=pureRadixCollect (p.map expRadixToPure) := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    simp only [expRadixCollect,List.map_cons,pureRadixCollect,←ih]
    cases hp : expRadixCollect p with
    | nil=>rfl
    | cons b q=>
      by_cases h : expRadixKey a=expRadixKey b
      · have H : pureRadixKey (expRadixToPure a)=pureRadixKey (expRadixToPure b) := h
        simp only [if_pos h,if_pos H,List.map_cons]
        rfl
      · have H : pureRadixKey (expRadixToPure a)≠pureRadixKey (expRadixToPure b) := h
        simp only [if_neg h,if_neg H,List.map_cons]

lemma expRadixToPure_nonzero (a : ExpRadixTerm) :
    a.coeff≠expGZero ↔ (expRadixToPure a).re≠0∨(expRadixToPure a).im≠0 := by
  cases a with
  | mk p q c=>
    cases c with
    | mk r i=>simp [expRadixToPure,expGZero,ExpGaussian.mk.injEq] <;> tauto

lemma expRadixToPure_filter (p : ExpRadixPoly) :
    (p.filter (fun a=>a.coeff≠expGZero)).map expRadixToPure=
      (p.map expRadixToPure).filter (fun a=>a.re≠0∨a.im≠0) := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    by_cases h : a.coeff≠expGZero
    · have h' := (expRadixToPure_nonzero a).mp h
      simp [h,h'] at ih ⊢ <;> exact ih
    · have h' : ¬((expRadixToPure a).re≠0∨(expRadixToPure a).im≠0) := fun H=>h ((expRadixToPure_nonzero a).mpr H)
      simp [h,h'] at ih ⊢ <;> exact ih

theorem expRadixNormalize_map (p : ExpRadixPoly) :
    (expRadixNormalize p).map expRadixToPure=pureRadixNormalize (p.map expRadixToPure) := by
  unfold expRadixNormalize pureRadixNormalize
  rw [expRadixToPure_filter,expRadixCollect_map,pureRadixSort_map expRadixToPure expRadixKeyLE pureRadixKeyLE expRadixToPure_keyLE,
    List.length_map]

lemma expRadixPolyMul_map (a b : ExpRadixPoly) :
    (expRadixPolyMul a b).map expRadixToPure=pureRadixPolyMul (a.map expRadixToPure) (b.map expRadixToPure) := by
  induction a with
  | nil=>rfl
  | cons p a ih=>
    change ((b.map (expRadixMul p)++expRadixPolyMul a b).map expRadixToPure)=
      (b.map expRadixToPure).map (pureRadixMul (expRadixToPure p))++pureRadixPolyMul (a.map expRadixToPure) (b.map expRadixToPure)
    simp only [List.map_append,ih,List.map_map,Function.comp_def,expRadixToPure_mul]

lemma expRadixPolyScale_map (c : ℤ) (p : ExpRadixPoly) :
    (p.map (expRadixScale c)).map expRadixToPure=(p.map expRadixToPure).map (pureRadixScale c) := by
  simp [List.map_map,Function.comp_def,expRadixToPure_scale]

def expRadixMatrixToPure {k : ℕ} (A : Matrix (Fin k) (Fin k) ExpRadixPoly) : PureRadixMatrix k :=
  fun i j=>(A i j).map expRadixToPure

lemma expRadixMatrixToPure_submatrix {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i j : Fin (k+1)) (u v : Fin k) :
    expRadixMatrixToPure (A.submatrix i.succAbove j.succAbove) u v=
      expRadixMatrixToPure A (i.succAbove u) (j.succAbove v) := rfl

lemma expRadixMap_nil (p : ExpRadixPoly) : p.map expRadixToPure=[]↔p=[] := by simp

lemma expRadixPure_rowScore {k : ℕ} (A : Matrix (Fin k) (Fin k) ExpRadixPoly) (i : Fin k) :
    pureRadixRowScore (expRadixMatrixToPure A) i=expRadixRowScore A i := by
  unfold pureRadixRowScore expRadixRowScore expRadixMatrixToPure
  have E : List.ofFn (fun j=>(A i j).map expRadixToPure)=(List.ofFn (A i)).map (fun p=>p.map expRadixToPure) := by
    simp [List.map_ofFn,Function.comp_def]
  rw [E]
  dsimp only
  apply Prod.ext
  · have H (p : List ExpRadixPoly) : ((p.map (fun q=>q.map expRadixToPure)).filter (fun r=>r≠[])).length=
        (p.filter (fun r=>r≠[])).length := by
      induction p with
      | nil=>rfl
      | cons a p ih=>
        by_cases h : a=[]
        · simp [h] at ih ⊢ <;> exact ih
        · simp [h,expRadixMap_nil] at ih ⊢ <;> exact ih
    exact H _
  · simp [List.map_map,Function.comp_def]

lemma expRadixPure_pickRow {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) :
    pureRadixPickRow (expRadixMatrixToPure A)=expRadixPickRow A := by
  simp only [pureRadixPickRow,expRadixPickRow,expRadixPure_rowScore]

lemma expRadixExpand_map {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) :
    (expRadixExpand A i C).map expRadixToPure=
      pureRadixExpand (expRadixMatrixToPure A) i (fun j=>(C j).map expRadixToPure) := by
  unfold expRadixExpand pureRadixExpand
  rw [expRadixNormalize_map,List.map_flatten,List.map_ofFn]
  congr 2
  congr 1
  funext j
  dsimp only [Function.comp_apply]
  by_cases h : A i j=[]
  · simp [h,expRadixMatrixToPure]
  · have H : expRadixMatrixToPure A i j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
    rw [if_neg h,if_neg H,expRadixPolyScale_map,expRadixPolyMul_map]
    rfl

theorem expRadixSparseDet_map (k : ℕ) (A : Matrix (Fin k) (Fin k) ExpRadixPoly) :
    (expRadixSparseDet k A).map expRadixToPure=pureRadixSparseDet k (expRadixMatrixToPure A) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    unfold expRadixSparseDet pureRadixSparseDet
    dsimp only
    rw [expRadixPure_pickRow,expRadixExpand_map]
    congr 1
    funext j
    by_cases h : A (expRadixPickRow A) j=[]
    · simp [h,expRadixMatrixToPure]
    · have H : expRadixMatrixToPure A (expRadixPickRow A) j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
      rw [if_neg h,if_neg H,ih]
      rfl

lemma pureRadixZeroPhase_eq (m d : ℕ) : pureRadixZeroPhase d m=expRadixZeroPhase m d := by
  unfold expRadixZeroPhase
  induction m with
  | zero=>rfl
  | succ m ih=>simp [pureRadixZeroPhase,expRadixEncode,ih]

lemma expRadixNonconstant_map (m d : ℕ) (p : ExpRadixPoly) :
    (expRadixNonconstant m d p).map expRadixToPure=pureRadixNonconstant m d (p.map expRadixToPure) := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    by_cases H : a.angleCode=expRadixZeroPhase m d
    · simp [expRadixNonconstant,pureRadixNonconstant,pureRadixZeroPhase_eq,expRadixToPure,H] at ih ⊢ <;> exact ih
    · simp [expRadixNonconstant,pureRadixNonconstant,pureRadixZeroPhase_eq,expRadixToPure,H] at ih ⊢ <;> exact ih

lemma expRadixExpandGap_map (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) :
    (expRadixExpandGap m A i C).map expRadixToPure=
      pureRadixExpandGap m (expRadixMatrixToPure A) i (fun j=>(C j).map expRadixToPure) := by
  unfold expRadixExpandGap pureRadixExpandGap
  rw [expRadixNormalize_map,expRadixNonconstant_map,List.map_flatten,List.map_ofFn]
  congr 3
  congr 1
  funext j
  dsimp only [Function.comp_apply]
  by_cases h : A i j=[]
  · simp [h,expRadixMatrixToPure]
  · have H : expRadixMatrixToPure A i j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
    rw [if_neg h,if_neg H,expRadixPolyScale_map,expRadixPolyMul_map]
    rfl

theorem expRadixRootGapPoly_map (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) :
    (expRadixRootGapPoly m A).map expRadixToPure=pureRadixRootGapPoly m (expRadixMatrixToPure A) := by
  unfold expRadixRootGapPoly pureRadixRootGapPoly
  dsimp only
  rw [expRadixPure_pickRow,expRadixExpandGap_map]
  congr 1
  funext j
  by_cases h : A (expRadixPickRow A) j=[]
  · simp [h,expRadixMatrixToPure]
  · have H : expRadixMatrixToPure A (expRadixPickRow A) j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
    rw [if_neg h,if_neg H,expRadixSparseDet_map]
    rfl

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem straightNativeSector15CofactorRadix_exact : expRadixSparseDet 8 straightNativeSector15CofactorMatrix=straightNativeSector15CofactorPoly := by
  apply expRadixToPure_list_injective
  rw [expRadixSparseDet_map]
  decide +kernel
theorem straightNativeSector15CofactorRadix_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixSum 8 v θ straightNativeSector15CofactorPoly=(expRadixMatrixEval v θ straightNativeSector15CofactorMatrix).det := by
  rw [←straightNativeSector15CofactorRadix_exact]
  exact (expRadixSparseDet_correct v θ 8 _ (fun i j=>straightNativeOriginalRadix_good (![0,1,2,3,5,7,8,9] i) (![0,1,2,3,5,7,8,9] j)) (by decide)).2
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

abbrev ForkAPackedTerm := ℕ×ℕ×ℕ
def forkAUnpack (r : ForkAPackedTerm) : ExpTerm 18 7 :=
  ⟨fun i=>r.1 / 32^i.val % 32, fun i=>(Int.ofNat (r.2.1 / 3^i.val % 3))-1⟩
def forkALower : List (Fin 18×Fin 18) := [(1,3),(2,3),(5,7),(6,7),(9,11),(10,11),(12,14),(13,14)]
def forkACap (i : Fin 18) : ℚ := if i=3∨i=7∨i=14 then 1/2 else 1
def forkAUnbounded : Fin 18 := 0

def forkACone (v : Fin 18→ℝ) (hn : ∀ i,0≤v i)
    (hl : ∀ p∈forkALower,(v p.2)^2≤v p.1)
    (hc : ∀ i,i≠forkAUnbounded→v i≤(forkACap i:ℝ)) : ExpCone 18 :=
  ⟨v,forkALower,forkACap,forkAUnbounded,hn,hl,hc⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
def forkARawPacked (k q : ℕ) (a b : ℤ) : ExpRawTerm 18 7 :=
  ⟨⟨a,b⟩,forkAUnpack (k,q,0)⟩

/-- Literal retained five-center/seven-port original physical ForkA matrix:
one true empty-sector direct chord, eleven genuine retained bonds, six
exterior Schur sectors, no artificial deleted or invented physical edge. -/
def forkAOriginalRaw (i j : Fin 12) : ExpRawPoly 18 7 :=
  match i.val,j.val with
  | 0,0 => [forkARawPacked 0 1093 (1) (0)]
  | 0,1 => [forkARawPacked 1 1093 (0) (1)]
  | 0,2 => [forkARawPacked 1 1093 (0) (1)]
  | 0,4 => [forkARawPacked 1 1093 (0) (1)]
  | 1,0 => [forkARawPacked 1 1093 (0) (1)]
  | 1,1 => [forkARawPacked 0 1093 (1) (0)]
  | 1,5 => [forkARawPacked 1 1093 (0) (1)]
  | 1,7 => [forkARawPacked 1 1093 (0) (1)]
  | 2,0 => [forkARawPacked 1 1093 (0) (1)]
  | 2,2 => [forkARawPacked 0 1093 (1) (0)]
  | 2,6 => [forkARawPacked 1 1093 (0) (1)]
  | 2,8 => [forkARawPacked 1 1093 (0) (1)]
  | 3,3 => [forkARawPacked 0 1093 (1) (0)]
  | 3,4 => [forkARawPacked 1 1093 (0) (1)]
  | 3,10 => [forkARawPacked 1 1093 (0) (1)]
  | 3,11 => [forkARawPacked 1 1093 (0) (1)]
  | 4,0 => [forkARawPacked 1 1093 (0) (1)]
  | 4,3 => [forkARawPacked 1 1093 (0) (1)]
  | 4,4 => [forkARawPacked 0 1093 (1) (0)]
  | 4,9 => [forkARawPacked 1 1093 (0) (1)]
  | 5,1 => [forkARawPacked 1 1093 (0) (1)]
  | 5,5 => [forkARawPacked 0 1093 (1) (0), forkARawPacked 34 1093 (1) (0), forkARawPacked 1048578 1093 (1) (0)]
  | 5,6 => [forkARawPacked 1048578 1096 (1) (0)]
  | 5,7 => [forkARawPacked 32770 1094 (-1) (0)]
  | 6,2 => [forkARawPacked 1 1093 (0) (1)]
  | 6,5 => [forkARawPacked 1048578 1090 (1) (0)]
  | 6,6 => [forkARawPacked 0 1093 (1) (0), forkARawPacked 1048578 1093 (1) (0), forkARawPacked 33554434 1093 (1) (0)]
  | 6,8 => [forkARawPacked 34359738370 1102 (-1) (0)]
  | 7,1 => [forkARawPacked 1 1093 (0) (1)]
  | 7,5 => [forkARawPacked 32770 1092 (-1) (0)]
  | 7,7 => [forkARawPacked 0 1093 (1) (0), forkARawPacked 1026 1093 (1) (0), forkARawPacked 1099511627778 1093 (1) (0)]
  | 7,9 => [forkARawPacked 1099511627778 1120 (1) (0)]
  | 8,2 => [forkARawPacked 1 1093 (0) (1)]
  | 8,6 => [forkARawPacked 34359738370 1084 (-1) (0)]
  | 8,8 => [forkARawPacked 0 1093 (1) (0), forkARawPacked 1073741826 1093 (1) (0)]
  | 8,10 => [forkARawPacked 1 1174 (0) (1)]
  | 9,4 => [forkARawPacked 1 1093 (0) (1)]
  | 9,7 => [forkARawPacked 1099511627778 1066 (1) (0)]
  | 9,9 => [forkARawPacked 0 1093 (1) (0), forkARawPacked 1099511627778 1093 (1) (0), forkARawPacked 35184372088834 1093 (1) (0)]
  | 9,11 => [forkARawPacked 36028797018963970 1336 (0) (-1)]
  | 10,3 => [forkARawPacked 1 1093 (0) (1)]
  | 10,8 => [forkARawPacked 1 1012 (0) (1)]
  | 10,10 => [forkARawPacked 0 1093 (1) (0), forkARawPacked 1152921504606846978 1093 (1) (0)]
  | 10,11 => [forkARawPacked 1180591620717411303426 1822 (-1) (0)]
  | 11,3 => [forkARawPacked 1 1093 (0) (1)]
  | 11,9 => [forkARawPacked 36028797018963970 850 (0) (-1)]
  | 11,10 => [forkARawPacked 1180591620717411303426 364 (-1) (0)]
  | 11,11 => [forkARawPacked 0 1093 (1) (0), forkARawPacked 1125899906842626 1093 (1) (0), forkARawPacked 36893488147419103234 1093 (1) (0)]
  | _,_ => []
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
instance expRadixGoodDecidable (n m d : ℕ) (a : ExpRadixTerm) : Decidable (expRadixGood n m d a) := by
  unfold expRadixGood expRadixFits
  infer_instance

def forkAOriginalRadix (i j : Fin 12) : ExpRadixPoly :=
  match i.val,j.val with
  | 0,0 => [⟨0,1108378657,⟨(1),(0)⟩⟩]
  | 0,1 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 0,2 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 0,4 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 1,0 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 1,1 => [⟨0,1108378657,⟨(1),(0)⟩⟩]
  | 1,5 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 1,7 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 2,0 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 2,2 => [⟨0,1108378657,⟨(1),(0)⟩⟩]
  | 2,6 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 2,8 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 3,3 => [⟨0,1108378657,⟨(1),(0)⟩⟩]
  | 3,4 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 3,10 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 3,11 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 4,0 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 4,3 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 4,4 => [⟨0,1108378657,⟨(1),(0)⟩⟩]
  | 4,9 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 5,1 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 5,5 => [⟨0,1108378657,⟨(1),(0)⟩⟩, ⟨34,1108378657,⟨(1),(0)⟩⟩, ⟨1048578,1108378657,⟨(1),(0)⟩⟩]
  | 5,6 => [⟨1048578,1108378689,⟨(1),(0)⟩⟩]
  | 5,7 => [⟨32770,1108378658,⟨(-1),(0)⟩⟩]
  | 6,2 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 6,5 => [⟨1048578,1108378625,⟨(1),(0)⟩⟩]
  | 6,6 => [⟨0,1108378657,⟨(1),(0)⟩⟩, ⟨1048578,1108378657,⟨(1),(0)⟩⟩, ⟨33554434,1108378657,⟨(1),(0)⟩⟩]
  | 6,8 => [⟨34359738370,1108379681,⟨(-1),(0)⟩⟩]
  | 7,1 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 7,5 => [⟨32770,1108378656,⟨(-1),(0)⟩⟩]
  | 7,7 => [⟨0,1108378657,⟨(1),(0)⟩⟩, ⟨1026,1108378657,⟨(1),(0)⟩⟩, ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩]
  | 7,9 => [⟨1099511627778,1108411425,⟨(1),(0)⟩⟩]
  | 8,2 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 8,6 => [⟨34359738370,1108377633,⟨(-1),(0)⟩⟩]
  | 8,8 => [⟨0,1108378657,⟨(1),(0)⟩⟩, ⟨1073741826,1108378657,⟨(1),(0)⟩⟩]
  | 8,10 => [⟨1,1109427233,⟨(0),(1)⟩⟩]
  | 9,4 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 9,7 => [⟨1099511627778,1108345889,⟨(1),(0)⟩⟩]
  | 9,9 => [⟨0,1108378657,⟨(1),(0)⟩⟩, ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩, ⟨35184372088834,1108378657,⟨(1),(0)⟩⟩]
  | 9,11 => [⟨36028797018963970,1141933089,⟨(0),(-1)⟩⟩]
  | 10,3 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 10,8 => [⟨1,1107330081,⟨(0),(1)⟩⟩]
  | 10,10 => [⟨0,1108378657,⟨(1),(0)⟩⟩, ⟨1152921504606846978,1108378657,⟨(1),(0)⟩⟩]
  | 10,11 => [⟨1180591620717411303426,2182120481,⟨(-1),(0)⟩⟩]
  | 11,3 => [⟨1,1108378657,⟨(0),(1)⟩⟩]
  | 11,9 => [⟨36028797018963970,1074824225,⟨(0),(-1)⟩⟩]
  | 11,10 => [⟨1180591620717411303426,34636833,⟨(-1),(0)⟩⟩]
  | 11,11 => [⟨0,1108378657,⟨(1),(0)⟩⟩, ⟨1125899906842626,1108378657,⟨(1),(0)⟩⟩, ⟨36893488147419103234,1108378657,⟨(1),(0)⟩⟩]
  | _,_ => []

theorem forkAOriginalRadix_good : expRadixMatrixGood 18 7 12 forkAOriginalRadix := by
  have H : ∀ i j : Fin 12,(forkAOriginalRadix i j).all (fun a=>decide (expRadixGood 18 7 1 a))=true := by
    decide +kernel
  intro i j a ha
  exact of_decide_eq_true (List.all_eq_true.mp (H i j) a ha)

lemma expRadixDigit_div_pow (a i : ℕ) : expRadixDigit a i=a/32^i%32 := by
  induction i generalizing a with
  | zero=>simp [expRadixDigit]
  | succ i ih=>
    rw [expRadixDigit,ih,Nat.div_div_eq_div_mul,pow_succ]
    rw [Nat.mul_comm 32]

lemma forkAOriginalRadixTerm_raw (p q r : ℕ) (a b : ℤ)
    (h : ∀ i : Fin 7,(expRadixDecode 7 r i:ℤ)-1=((q/3^i.val%3:ℕ):ℤ)-1) :
    expRadixRaw 18 7 1 ⟨p,r,⟨a,b⟩⟩=forkARawPacked p q a b := by
  unfold expRadixRaw forkARawPacked forkAUnpack
  congr 1
  apply ExpTerm.ext
  · intro i
    exact expRadixDigit_div_pow p i.val
  · exact h

lemma forkAOriginalRadixTerm00_raw : expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩=forkARawPacked 0 1093 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm01_raw : expRadixRaw 18 7 1 ⟨1,1107330081,⟨(0),(1)⟩⟩=forkARawPacked 1 1012 (0) (1) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm02_raw : expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩=forkARawPacked 1 1093 (0) (1) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm03_raw : expRadixRaw 18 7 1 ⟨1,1109427233,⟨(0),(1)⟩⟩=forkARawPacked 1 1174 (0) (1) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm04_raw : expRadixRaw 18 7 1 ⟨34,1108378657,⟨(1),(0)⟩⟩=forkARawPacked 34 1093 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm05_raw : expRadixRaw 18 7 1 ⟨1026,1108378657,⟨(1),(0)⟩⟩=forkARawPacked 1026 1093 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm06_raw : expRadixRaw 18 7 1 ⟨32770,1108378656,⟨(-1),(0)⟩⟩=forkARawPacked 32770 1092 (-1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm07_raw : expRadixRaw 18 7 1 ⟨32770,1108378658,⟨(-1),(0)⟩⟩=forkARawPacked 32770 1094 (-1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm08_raw : expRadixRaw 18 7 1 ⟨1048578,1108378625,⟨(1),(0)⟩⟩=forkARawPacked 1048578 1090 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm09_raw : expRadixRaw 18 7 1 ⟨1048578,1108378657,⟨(1),(0)⟩⟩=forkARawPacked 1048578 1093 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm10_raw : expRadixRaw 18 7 1 ⟨1048578,1108378689,⟨(1),(0)⟩⟩=forkARawPacked 1048578 1096 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm11_raw : expRadixRaw 18 7 1 ⟨33554434,1108378657,⟨(1),(0)⟩⟩=forkARawPacked 33554434 1093 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm12_raw : expRadixRaw 18 7 1 ⟨1073741826,1108378657,⟨(1),(0)⟩⟩=forkARawPacked 1073741826 1093 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm13_raw : expRadixRaw 18 7 1 ⟨34359738370,1108377633,⟨(-1),(0)⟩⟩=forkARawPacked 34359738370 1084 (-1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm14_raw : expRadixRaw 18 7 1 ⟨34359738370,1108379681,⟨(-1),(0)⟩⟩=forkARawPacked 34359738370 1102 (-1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm15_raw : expRadixRaw 18 7 1 ⟨1099511627778,1108345889,⟨(1),(0)⟩⟩=forkARawPacked 1099511627778 1066 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm16_raw : expRadixRaw 18 7 1 ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩=forkARawPacked 1099511627778 1093 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm17_raw : expRadixRaw 18 7 1 ⟨1099511627778,1108411425,⟨(1),(0)⟩⟩=forkARawPacked 1099511627778 1120 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm18_raw : expRadixRaw 18 7 1 ⟨35184372088834,1108378657,⟨(1),(0)⟩⟩=forkARawPacked 35184372088834 1093 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm19_raw : expRadixRaw 18 7 1 ⟨1125899906842626,1108378657,⟨(1),(0)⟩⟩=forkARawPacked 1125899906842626 1093 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm20_raw : expRadixRaw 18 7 1 ⟨36028797018963970,1074824225,⟨(0),(-1)⟩⟩=forkARawPacked 36028797018963970 850 (0) (-1) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm21_raw : expRadixRaw 18 7 1 ⟨36028797018963970,1141933089,⟨(0),(-1)⟩⟩=forkARawPacked 36028797018963970 1336 (0) (-1) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm22_raw : expRadixRaw 18 7 1 ⟨1152921504606846978,1108378657,⟨(1),(0)⟩⟩=forkARawPacked 1152921504606846978 1093 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm23_raw : expRadixRaw 18 7 1 ⟨36893488147419103234,1108378657,⟨(1),(0)⟩⟩=forkARawPacked 36893488147419103234 1093 (1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm24_raw : expRadixRaw 18 7 1 ⟨1180591620717411303426,34636833,⟨(-1),(0)⟩⟩=forkARawPacked 1180591620717411303426 364 (-1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

lemma forkAOriginalRadixTerm25_raw : expRadixRaw 18 7 1 ⟨1180591620717411303426,2182120481,⟨(-1),(0)⟩⟩=forkARawPacked 1180591620717411303426 1822 (-1) (0) :=
  forkAOriginalRadixTerm_raw _ _ _ _ _ (by decide +kernel)

theorem forkAOriginalRadix_erase : ∀ i j : Fin 12,
    (forkAOriginalRadix i j).map (expRadixRaw 18 7 1)=forkAOriginalRaw i j := by
  intro i j
  fin_cases i
  · fin_cases j
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw]
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw]
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
  · fin_cases j
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨34,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1048578,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0), forkARawPacked 34 1093 (1) (0), forkARawPacked 1048578 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw, forkAOriginalRadixTerm04_raw, forkAOriginalRadixTerm09_raw]
    · change [expRadixRaw 18 7 1 ⟨1048578,1108378689,⟨(1),(0)⟩⟩] = [forkARawPacked 1048578 1096 (1) (0)]
      simp only [forkAOriginalRadixTerm10_raw]
    · change [expRadixRaw 18 7 1 ⟨32770,1108378658,⟨(-1),(0)⟩⟩] = [forkARawPacked 32770 1094 (-1) (0)]
      simp only [forkAOriginalRadixTerm07_raw]
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1048578,1108378625,⟨(1),(0)⟩⟩] = [forkARawPacked 1048578 1090 (1) (0)]
      simp only [forkAOriginalRadixTerm08_raw]
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1048578,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨33554434,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0), forkARawPacked 1048578 1093 (1) (0), forkARawPacked 33554434 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw, forkAOriginalRadixTerm09_raw, forkAOriginalRadixTerm11_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨34359738370,1108379681,⟨(-1),(0)⟩⟩] = [forkARawPacked 34359738370 1102 (-1) (0)]
      simp only [forkAOriginalRadixTerm14_raw]
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨32770,1108378656,⟨(-1),(0)⟩⟩] = [forkARawPacked 32770 1092 (-1) (0)]
      simp only [forkAOriginalRadixTerm06_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1026,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0), forkARawPacked 1026 1093 (1) (0), forkARawPacked 1099511627778 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw, forkAOriginalRadixTerm05_raw, forkAOriginalRadixTerm16_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1099511627778,1108411425,⟨(1),(0)⟩⟩] = [forkARawPacked 1099511627778 1120 (1) (0)]
      simp only [forkAOriginalRadixTerm17_raw]
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨34359738370,1108377633,⟨(-1),(0)⟩⟩] = [forkARawPacked 34359738370 1084 (-1) (0)]
      simp only [forkAOriginalRadixTerm13_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1073741826,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0), forkARawPacked 1073741826 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw, forkAOriginalRadixTerm12_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1109427233,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1174 (0) (1)]
      simp only [forkAOriginalRadixTerm03_raw]
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1099511627778,1108345889,⟨(1),(0)⟩⟩] = [forkARawPacked 1099511627778 1066 (1) (0)]
      simp only [forkAOriginalRadixTerm15_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨35184372088834,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0), forkARawPacked 1099511627778 1093 (1) (0), forkARawPacked 35184372088834 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw, forkAOriginalRadixTerm16_raw, forkAOriginalRadixTerm18_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨36028797018963970,1141933089,⟨(0),(-1)⟩⟩] = [forkARawPacked 36028797018963970 1336 (0) (-1)]
      simp only [forkAOriginalRadixTerm21_raw]
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1107330081,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1012 (0) (1)]
      simp only [forkAOriginalRadixTerm01_raw]
    · rfl
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1152921504606846978,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0), forkARawPacked 1152921504606846978 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw, forkAOriginalRadixTerm22_raw]
    · change [expRadixRaw 18 7 1 ⟨1180591620717411303426,2182120481,⟨(-1),(0)⟩⟩] = [forkARawPacked 1180591620717411303426 1822 (-1) (0)]
      simp only [forkAOriginalRadixTerm25_raw]
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [forkARawPacked 1 1093 (0) (1)]
      simp only [forkAOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 18 7 1 ⟨36028797018963970,1074824225,⟨(0),(-1)⟩⟩] = [forkARawPacked 36028797018963970 850 (0) (-1)]
      simp only [forkAOriginalRadixTerm20_raw]
    · change [expRadixRaw 18 7 1 ⟨1180591620717411303426,34636833,⟨(-1),(0)⟩⟩] = [forkARawPacked 1180591620717411303426 364 (-1) (0)]
      simp only [forkAOriginalRadixTerm24_raw]
    · change [expRadixRaw 18 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨1125899906842626,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 18 7 1 ⟨36893488147419103234,1108378657,⟨(1),(0)⟩⟩] = [forkARawPacked 0 1093 (1) (0), forkARawPacked 1125899906842626 1093 (1) (0), forkARawPacked 36893488147419103234 1093 (1) (0)]
      simp only [forkAOriginalRadixTerm00_raw, forkAOriginalRadixTerm19_raw, forkAOriginalRadixTerm23_raw]

theorem forkAOriginalRadix_eval (v : Fin 18→ℝ) (θ : Fin 7→ℝ) :
    expRadixMatrixEval v θ forkAOriginalRadix=expRawMatrixEval v θ forkAOriginalRaw := by
  ext i j
  change expRadixSum 1 v θ (forkAOriginalRadix i j)=expRawSum v θ (forkAOriginalRaw i j)
  rw [expRadixSum_erase,forkAOriginalRadix_erase]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma straightNativeRadixTerm00_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1180591620717411303426,1082401,⟨(-1),(0)⟩⟩=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 14:ℝ):ℂ)*phase ((-1:ℝ)*θ 5) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm01_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨36028797018963970,33588257,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 11:ℝ):ℂ)*phase ((-1:ℝ)*θ 4) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm02_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1125899906842626,34604065,⟨(0),(-1)⟩⟩=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 10:ℝ):ℂ)*phase ((-1:ℝ)*θ 3) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm03_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨34359738370,34635809,⟨(0),(-1)⟩⟩=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 7:ℝ):ℂ)*phase ((-1:ℝ)*θ 2) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm04_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1048578,34636801,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 4:ℝ):ℂ)*phase ((-1:ℝ)*θ 1) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm05_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨32770,34636832,⟨(-1),(0)⟩⟩=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 3:ℝ):ℂ)*phase ((-1:ℝ)*θ 0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma straightNativeRadixTerm06_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨0,34636833,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((1:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm07_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1,34636833,⟨(0),(1)⟩⟩=((0:ℂ)+(1:ℂ)*Complex.I)*((v 0:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm08_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨34,34636833,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 1:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm09_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1026,34636833,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 2:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm10_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1048578,34636833,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 4:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm11_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨33554434,34636833,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 5:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma straightNativeRadixTerm12_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1073741826,34636833,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 6:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm13_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1099511627778,34636833,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 8:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm14_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨35184372088834,34636833,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 9:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm15_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨36028797018963970,34636833,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 11:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm16_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1152921504606846978,34636833,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 12:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm17_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨36893488147419103234,34636833,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 13:ℝ):ℂ)*phase (0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma straightNativeRadixTerm18_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨32770,34636834,⟨(-1),(0)⟩⟩=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 3:ℝ):ℂ)*phase ((1:ℝ)*θ 0) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm19_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1048578,34636865,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 4:ℝ):ℂ)*phase ((1:ℝ)*θ 1) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm20_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨34359738370,34637857,⟨(0),(-1)⟩⟩=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 7:ℝ):ℂ)*phase ((1:ℝ)*θ 2) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm21_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1125899906842626,34669601,⟨(0),(-1)⟩⟩=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 10:ℝ):ℂ)*phase ((1:ℝ)*θ 3) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm22_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨36028797018963970,35685409,⟨(1),(0)⟩⟩=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 11:ℝ):ℂ)*phase ((1:ℝ)*θ 4) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma straightNativeRadixTerm23_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixEval 1 v θ ⟨1180591620717411303426,68191265,⟨(-1),(0)⟩⟩=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 14:ℝ):ℂ)*phase ((1:ℝ)*θ 5) := by
  norm_num [expRadixEval,expRadixRaw,expRawEval,expGEval,expMono,expAngle,expRadixDecode,expRadixDigit_div_pow,
    Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
theorem straightNativeOriginalRadix_row00 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    (expRadixMatrixEval v θ straightNativeOriginalRadix) 0 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 0 j := by
  fin_cases j <;> simp [expRadixMatrixEval,straightNativeOriginalRadix,expRadixSum,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply,
    straightNativeRadixTerm00_eval, straightNativeRadixTerm01_eval, straightNativeRadixTerm02_eval, straightNativeRadixTerm03_eval, straightNativeRadixTerm04_eval, straightNativeRadixTerm05_eval, straightNativeRadixTerm06_eval, straightNativeRadixTerm07_eval, straightNativeRadixTerm08_eval, straightNativeRadixTerm09_eval, straightNativeRadixTerm10_eval, straightNativeRadixTerm11_eval, straightNativeRadixTerm12_eval, straightNativeRadixTerm13_eval, straightNativeRadixTerm14_eval, straightNativeRadixTerm15_eval, straightNativeRadixTerm16_eval, straightNativeRadixTerm17_eval, straightNativeRadixTerm18_eval, straightNativeRadixTerm19_eval, straightNativeRadixTerm20_eval, straightNativeRadixTerm21_eval, straightNativeRadixTerm22_eval, straightNativeRadixTerm23_eval,phase] <;> push_cast <;> ring
theorem straightNativeOriginalRadix_row01 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    (expRadixMatrixEval v θ straightNativeOriginalRadix) 1 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 1 j := by
  fin_cases j <;> simp [expRadixMatrixEval,straightNativeOriginalRadix,expRadixSum,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply,
    straightNativeRadixTerm00_eval, straightNativeRadixTerm01_eval, straightNativeRadixTerm02_eval, straightNativeRadixTerm03_eval, straightNativeRadixTerm04_eval, straightNativeRadixTerm05_eval, straightNativeRadixTerm06_eval, straightNativeRadixTerm07_eval, straightNativeRadixTerm08_eval, straightNativeRadixTerm09_eval, straightNativeRadixTerm10_eval, straightNativeRadixTerm11_eval, straightNativeRadixTerm12_eval, straightNativeRadixTerm13_eval, straightNativeRadixTerm14_eval, straightNativeRadixTerm15_eval, straightNativeRadixTerm16_eval, straightNativeRadixTerm17_eval, straightNativeRadixTerm18_eval, straightNativeRadixTerm19_eval, straightNativeRadixTerm20_eval, straightNativeRadixTerm21_eval, straightNativeRadixTerm22_eval, straightNativeRadixTerm23_eval,phase] <;> push_cast <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
theorem straightNativeOriginalRadix_row02 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    (expRadixMatrixEval v θ straightNativeOriginalRadix) 2 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 2 j := by
  fin_cases j <;> simp [expRadixMatrixEval,straightNativeOriginalRadix,expRadixSum,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply,
    straightNativeRadixTerm00_eval, straightNativeRadixTerm01_eval, straightNativeRadixTerm02_eval, straightNativeRadixTerm03_eval, straightNativeRadixTerm04_eval, straightNativeRadixTerm05_eval, straightNativeRadixTerm06_eval, straightNativeRadixTerm07_eval, straightNativeRadixTerm08_eval, straightNativeRadixTerm09_eval, straightNativeRadixTerm10_eval, straightNativeRadixTerm11_eval, straightNativeRadixTerm12_eval, straightNativeRadixTerm13_eval, straightNativeRadixTerm14_eval, straightNativeRadixTerm15_eval, straightNativeRadixTerm16_eval, straightNativeRadixTerm17_eval, straightNativeRadixTerm18_eval, straightNativeRadixTerm19_eval, straightNativeRadixTerm20_eval, straightNativeRadixTerm21_eval, straightNativeRadixTerm22_eval, straightNativeRadixTerm23_eval,phase] <;> push_cast <;> ring
theorem straightNativeOriginalRadix_row03 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    (expRadixMatrixEval v θ straightNativeOriginalRadix) 3 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 3 j := by
  fin_cases j <;> simp [expRadixMatrixEval,straightNativeOriginalRadix,expRadixSum,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply,
    straightNativeRadixTerm00_eval, straightNativeRadixTerm01_eval, straightNativeRadixTerm02_eval, straightNativeRadixTerm03_eval, straightNativeRadixTerm04_eval, straightNativeRadixTerm05_eval, straightNativeRadixTerm06_eval, straightNativeRadixTerm07_eval, straightNativeRadixTerm08_eval, straightNativeRadixTerm09_eval, straightNativeRadixTerm10_eval, straightNativeRadixTerm11_eval, straightNativeRadixTerm12_eval, straightNativeRadixTerm13_eval, straightNativeRadixTerm14_eval, straightNativeRadixTerm15_eval, straightNativeRadixTerm16_eval, straightNativeRadixTerm17_eval, straightNativeRadixTerm18_eval, straightNativeRadixTerm19_eval, straightNativeRadixTerm20_eval, straightNativeRadixTerm21_eval, straightNativeRadixTerm22_eval, straightNativeRadixTerm23_eval,phase] <;> push_cast <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
theorem straightNativeOriginalRadix_row04 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    (expRadixMatrixEval v θ straightNativeOriginalRadix) 4 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 4 j := by
  fin_cases j <;> simp [expRadixMatrixEval,straightNativeOriginalRadix,expRadixSum,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply,
    straightNativeRadixTerm00_eval, straightNativeRadixTerm01_eval, straightNativeRadixTerm02_eval, straightNativeRadixTerm03_eval, straightNativeRadixTerm04_eval, straightNativeRadixTerm05_eval, straightNativeRadixTerm06_eval, straightNativeRadixTerm07_eval, straightNativeRadixTerm08_eval, straightNativeRadixTerm09_eval, straightNativeRadixTerm10_eval, straightNativeRadixTerm11_eval, straightNativeRadixTerm12_eval, straightNativeRadixTerm13_eval, straightNativeRadixTerm14_eval, straightNativeRadixTerm15_eval, straightNativeRadixTerm16_eval, straightNativeRadixTerm17_eval, straightNativeRadixTerm18_eval, straightNativeRadixTerm19_eval, straightNativeRadixTerm20_eval, straightNativeRadixTerm21_eval, straightNativeRadixTerm22_eval, straightNativeRadixTerm23_eval,phase] <;> push_cast <;> ring
theorem straightNativeOriginalRadix_row05 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    (expRadixMatrixEval v θ straightNativeOriginalRadix) 5 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 5 j := by
  fin_cases j <;> simp [expRadixMatrixEval,straightNativeOriginalRadix,expRadixSum,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply,
    straightNativeRadixTerm00_eval, straightNativeRadixTerm01_eval, straightNativeRadixTerm02_eval, straightNativeRadixTerm03_eval, straightNativeRadixTerm04_eval, straightNativeRadixTerm05_eval, straightNativeRadixTerm06_eval, straightNativeRadixTerm07_eval, straightNativeRadixTerm08_eval, straightNativeRadixTerm09_eval, straightNativeRadixTerm10_eval, straightNativeRadixTerm11_eval, straightNativeRadixTerm12_eval, straightNativeRadixTerm13_eval, straightNativeRadixTerm14_eval, straightNativeRadixTerm15_eval, straightNativeRadixTerm16_eval, straightNativeRadixTerm17_eval, straightNativeRadixTerm18_eval, straightNativeRadixTerm19_eval, straightNativeRadixTerm20_eval, straightNativeRadixTerm21_eval, straightNativeRadixTerm22_eval, straightNativeRadixTerm23_eval,phase] <;> push_cast <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
theorem straightNativeOriginalRadix_row06 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    (expRadixMatrixEval v θ straightNativeOriginalRadix) 6 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 6 j := by
  fin_cases j <;> simp [expRadixMatrixEval,straightNativeOriginalRadix,expRadixSum,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply,
    straightNativeRadixTerm00_eval, straightNativeRadixTerm01_eval, straightNativeRadixTerm02_eval, straightNativeRadixTerm03_eval, straightNativeRadixTerm04_eval, straightNativeRadixTerm05_eval, straightNativeRadixTerm06_eval, straightNativeRadixTerm07_eval, straightNativeRadixTerm08_eval, straightNativeRadixTerm09_eval, straightNativeRadixTerm10_eval, straightNativeRadixTerm11_eval, straightNativeRadixTerm12_eval, straightNativeRadixTerm13_eval, straightNativeRadixTerm14_eval, straightNativeRadixTerm15_eval, straightNativeRadixTerm16_eval, straightNativeRadixTerm17_eval, straightNativeRadixTerm18_eval, straightNativeRadixTerm19_eval, straightNativeRadixTerm20_eval, straightNativeRadixTerm21_eval, straightNativeRadixTerm22_eval, straightNativeRadixTerm23_eval,phase] <;> push_cast <;> ring
theorem straightNativeOriginalRadix_row07 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    (expRadixMatrixEval v θ straightNativeOriginalRadix) 7 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 7 j := by
  fin_cases j <;> simp [expRadixMatrixEval,straightNativeOriginalRadix,expRadixSum,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply,
    straightNativeRadixTerm00_eval, straightNativeRadixTerm01_eval, straightNativeRadixTerm02_eval, straightNativeRadixTerm03_eval, straightNativeRadixTerm04_eval, straightNativeRadixTerm05_eval, straightNativeRadixTerm06_eval, straightNativeRadixTerm07_eval, straightNativeRadixTerm08_eval, straightNativeRadixTerm09_eval, straightNativeRadixTerm10_eval, straightNativeRadixTerm11_eval, straightNativeRadixTerm12_eval, straightNativeRadixTerm13_eval, straightNativeRadixTerm14_eval, straightNativeRadixTerm15_eval, straightNativeRadixTerm16_eval, straightNativeRadixTerm17_eval, straightNativeRadixTerm18_eval, straightNativeRadixTerm19_eval, straightNativeRadixTerm20_eval, straightNativeRadixTerm21_eval, straightNativeRadixTerm22_eval, straightNativeRadixTerm23_eval,phase] <;> push_cast <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
theorem straightNativeOriginalRadix_row08 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    (expRadixMatrixEval v θ straightNativeOriginalRadix) 8 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 8 j := by
  fin_cases j <;> simp [expRadixMatrixEval,straightNativeOriginalRadix,expRadixSum,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply,
    straightNativeRadixTerm00_eval, straightNativeRadixTerm01_eval, straightNativeRadixTerm02_eval, straightNativeRadixTerm03_eval, straightNativeRadixTerm04_eval, straightNativeRadixTerm05_eval, straightNativeRadixTerm06_eval, straightNativeRadixTerm07_eval, straightNativeRadixTerm08_eval, straightNativeRadixTerm09_eval, straightNativeRadixTerm10_eval, straightNativeRadixTerm11_eval, straightNativeRadixTerm12_eval, straightNativeRadixTerm13_eval, straightNativeRadixTerm14_eval, straightNativeRadixTerm15_eval, straightNativeRadixTerm16_eval, straightNativeRadixTerm17_eval, straightNativeRadixTerm18_eval, straightNativeRadixTerm19_eval, straightNativeRadixTerm20_eval, straightNativeRadixTerm21_eval, straightNativeRadixTerm22_eval, straightNativeRadixTerm23_eval,phase] <;> push_cast <;> ring
theorem straightNativeOriginalRadix_row09 (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(j:Fin 10):
    (expRadixMatrixEval v θ straightNativeOriginalRadix) 9 j=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ 9 j := by
  fin_cases j <;> simp [expRadixMatrixEval,straightNativeOriginalRadix,expRadixSum,Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix,Matrix.of_apply,
    straightNativeRadixTerm00_eval, straightNativeRadixTerm01_eval, straightNativeRadixTerm02_eval, straightNativeRadixTerm03_eval, straightNativeRadixTerm04_eval, straightNativeRadixTerm05_eval, straightNativeRadixTerm06_eval, straightNativeRadixTerm07_eval, straightNativeRadixTerm08_eval, straightNativeRadixTerm09_eval, straightNativeRadixTerm10_eval, straightNativeRadixTerm11_eval, straightNativeRadixTerm12_eval, straightNativeRadixTerm13_eval, straightNativeRadixTerm14_eval, straightNativeRadixTerm15_eval, straightNativeRadixTerm16_eval, straightNativeRadixTerm17_eval, straightNativeRadixTerm18_eval, straightNativeRadixTerm19_eval, straightNativeRadixTerm20_eval, straightNativeRadixTerm21_eval, straightNativeRadixTerm22_eval, straightNativeRadixTerm23_eval,phase] <;> push_cast <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
theorem straightNativeOriginalRadix_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixMatrixEval v θ straightNativeOriginalRadix=Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact straightNativeOriginalRadix_row00 v θ j
  · exact straightNativeOriginalRadix_row01 v θ j
  · exact straightNativeOriginalRadix_row02 v θ j
  · exact straightNativeOriginalRadix_row03 v θ j
  · exact straightNativeOriginalRadix_row04 v θ j
  · exact straightNativeOriginalRadix_row05 v θ j
  · exact straightNativeOriginalRadix_row06 v θ j
  · exact straightNativeOriginalRadix_row07 v θ j
  · exact straightNativeOriginalRadix_row08 v θ j
  · exact straightNativeOriginalRadix_row09 v θ j
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
theorem straightNativeSector15CofactorPhysical_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    expRadixSum 8 v θ straightNativeSector15CofactorPoly=((Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1.compactMatrix v θ).submatrix ![0,1,2,3,5,7,8,9] ![0,1,2,3,5,7,8,9]).det := by
  rw [straightNativeSector15CofactorRadix_eval]
  have E : expRadixMatrixEval v θ straightNativeSector15CofactorMatrix=(expRadixMatrixEval v θ straightNativeOriginalRadix).submatrix ![0,1,2,3,5,7,8,9] ![0,1,2,3,5,7,8,9] := rfl
  rw [E,straightNativeOriginalRadix_eval]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidFourAdjacent

/-- Kernel-transparent exact sort for the real finite rational budget;
the optimized library well-founded sort is not kernel-computable. -/
def expCostsTransparentCompact (a : ExpCosts) : ExpCosts :=
  expCostsCollapse (starSortFuel (fun p q=>decide (p.1≤q.1)) a.length a)

lemma expCostsTransparentCompact_sound (v : ℕ→ℝ) (a : ExpCosts) :
    expCostsValue v (expCostsTransparentCompact a)=expCostsValue v a := by
  rw [expCostsTransparentCompact,expCostsCollapse_sound]
  exact expCostsValue_perm v (starSortFuel_perm _ _ _)

theorem expCostsBudget_transparent (v : ℕ→ℝ) (pay spare capacity : ExpCosts)
    (hv : ∀ i,0≤v i) (hs : ∀ p∈spare,0≤p.2)
    (h : expCostsTransparentCompact (pay++spare)=capacity) :
    expCostsValue v pay≤expCostsValue v capacity := by
  have H := expCostsTransparentCompact_sound v (pay++spare)
  rw [h,expCostsValue_append] at H
  rw [H]
  exact le_add_of_nonneg_right (expCostsValue_nonneg v spare hv hs)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
abbrev straightNativeSector15PackedTerm := ℕ×ℕ×ℕ
def straightNativeSector15Unpack (r:straightNativeSector15PackedTerm):ExpTerm 17 6 := ⟨fun i=>r.1 / 32^i.val % 32,fun i=>Int.ofNat (r.2.1 / 3^i.val % 3)-1⟩
def straightNativeSector15Lower : List (Fin 17×Fin 17) := [(1,3), (2,3), (5,7), (6,7), (8,10), (9,10), (12,14), (13,14)]
def straightNativeSector15Cap (i:Fin 17):ℚ := if i=3∨i=14 then 1/2 else 1
def straightNativeSector15Unbounded : Fin 17 := 0
def straightNativeSector15PosTable : List (ℕ×straightNativeSector15PackedTerm) := [
  (10,(38959523483674573013000,607,1)),
  (38,(38959523483674573013002,607,4)),
  (40,(38959559512471591976970,607,1)),
  (43,(38959523518858945101834,607,1)),
  (48,(38959523483674606567434,607,1)),
  (56,(38959523483674574061578,607,1)),
  (92,(38959523483674573013004,607,2)),
  (93,(38959559512471591976972,607,3)),
  (95,(38959523518858945101836,607,3)),
  (99,(38959523483674606567436,607,3)),
  (101,(38959559512471625531404,607,1)),
  (104,(38959523518858978656268,607,1)),
  (109,(38959523483674574061580,607,3)),
  (111,(38959559512471593025548,607,1)),
  (114,(38959523518858946150412,607,1)),
  (158,(38959559512471591976974,607,1)),
  (159,(38959523518858945101838,607,1)),
  (160,(38959559512471625531406,607,2)),
  (162,(38959523518858978656270,607,2)),
  (165,(38959559512471593025550,607,2)),
  (167,(38959523518858946150414,607,2)),
  (201,(38959559512471591976972,202,1)),
  (215,(38959559512471625531406,202,1)),
  (217,(38959559512471593025550,202,1)),
  (237,(37778967891754180673546,445,1)),
  (264,(37780120813258787520524,445,1)),
  (268,(37778967891755254415372,445,1)),
  (270,(37778967891754214227980,445,1)),
  (276,(37778967891754181722124,445,1)),
  (310,(37778967891822900150286,445,1)),
  (312,(37780120813258821074958,445,1)),
  (314,(37778967891755287969806,445,1)),
  (316,(37780120813258788569102,445,1)),
  (320,(37778967891755255463950,445,1)),
  (575,(37778967891788540411917,292,1)),
  (593,(37778931862991521447945,373,1)),
  (620,(37778931862991521447947,373,2)),
  (622,(37815825351138940551179,373,1)),
  (624,(37778967891788540411915,373,2)),
  (629,(37778931898175893536779,373,1)),
  (674,(37815825351138940551181,373,2)),
  (675,(37778967891788540411917,373,3)),
  (676,(37815861379935959515149,373,1)),
  (679,(37778931898175893536781,373,1)),
  (680,(37815825386323312640013,373,1)),
  (681,(37778967926972912500749,373,1)),
  (726,(37815861379935959515151,373,1)),
  (727,(37815825386323312640015,373,1)),
  (728,(37778967926972912500751,373,1)),
  (751,(38959523483708932751371,616,1)),
  (770,(38959523483708932751373,616,2)),
  (771,(38959559512505951715341,616,1)),
  (773,(38959523518893304840205,616,1)),
  (797,(38959559512505951715343,616,1)),
  (798,(38959523518893304840207,616,1))
]
def straightNativeSector15PosTerm (i:ℕ):ExpTerm 17 6 := straightNativeSector15Unpack (((straightNativeSector15PosTable.find? fun p=>p.1==i).map Prod.snd).getD (0,0,0))
def straightNativeSector15PosCapacity : ExpCosts := [(10,1), (38,4), (40,1), (43,1), (48,1), (56,1), (92,2), (93,3), (95,3), (99,3), (101,1), (104,1), (109,3), (111,1), (114,1), (158,1), (159,1), (160,2), (162,2), (165,2), (167,2), (201,1), (215,1), (217,1), (237,1), (264,1), (268,1), (270,1), (276,1), (310,1), (312,1), (314,1), (316,1), (320,1), (575,1), (593,1), (620,2), (622,1), (624,2), (629,1), (674,2), (675,3), (676,1), (679,1), (680,1), (681,1), (726,1), (727,1), (728,1), (751,1), (770,2), (771,1), (773,1), (797,1), (798,1)]
def straightNativeSector15NegTable : List (ℕ×straightNativeSector15PackedTerm) := [
  (9,(38959559512505951715341,535,1))
]
def straightNativeSector15NegTerm (i:ℕ):ExpTerm 17 6 := straightNativeSector15Unpack (((straightNativeSector15NegTable.find? fun p=>p.1==i).map Prod.snd).getD (0,0,0))
def straightNativeSector15NegCapacity : ExpCosts := [(9,1)]
def straightNativeSector15Debt009 : ExpDebt := ⟨9,[.two 1 (1) (1) (.amgm 93 160 1 1) (.direct 575 (1/2))]⟩
def straightNativeSector15DebtBook : List ExpDebt := [straightNativeSector15Debt009]
def straightNativeSector15Pay : ExpCosts := [(93,1), (160,1), (575,1)]
def straightNativeSector15Spare : ExpCosts := [(10,1), (38,4), (40,1), (43,1), (48,1), (56,1), (92,2), (93,2), (95,3), (99,3), (101,1), (104,1), (109,3), (111,1), (114,1), (158,1), (159,1), (160,1), (162,2), (165,2), (167,2), (201,1), (215,1), (217,1), (237,1), (264,1), (268,1), (270,1), (276,1), (310,1), (312,1), (314,1), (316,1), (320,1), (593,1), (620,2), (622,1), (624,2), (629,1), (674,2), (675,3), (676,1), (679,1), (680,1), (681,1), (726,1), (727,1), (728,1), (751,1), (770,2), (771,1), (773,1), (797,1), (798,1)]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
def nativeCofactorReducedTerm {n m:ℕ}(a s:Fin n)(t:ExpTerm n m):ExpTerm n m :=
  ⟨fun i=>t.power i-(if i=a then 4 else if i=s then 1 else 0),t.phase⟩
lemma nativeCofactorReducedTerm_scale {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)
    (has:a≠s)(t:ExpTerm n m)(ha:4≤t.power a)(hs:t.power s=1):
    (v a)^4*v s*expTermValue v θ (nativeCofactorReducedTerm a s t)=expTermValue v θ t := by
  have E:(fun i=>((expSingle a 4 i+expSingle s 1 i)+(nativeCofactorReducedTerm a s t).power i))=t.power := by
    funext i
    by_cases h:i=a
    · subst i; simp [expSingle,nativeCofactorReducedTerm,has,Ne.symm has]; omega
    · by_cases j:i=s
      · subst i; simp [expSingle,nativeCofactorReducedTerm,h,hs]
      · simp [expSingle,nativeCofactorReducedTerm,h,j]
  unfold expTermValue
  rw [←E,expMono_add,expMono_add,expMono_single,expMono_single,pow_one]
  exact (mul_assoc ((v a)^4*v s) (expMono v (nativeCofactorReducedTerm a s t).power)
    (rgap (expAngle θ t.phase))).symm
lemma nativeCofactorReducedTerm_fits {n m:ℕ}(a s:Fin n)(t:ExpTerm n m)(h:∀ i,t.power i<32):
    ∀ i,(nativeCofactorReducedTerm a s t).power i<32 := by
  intro i
  exact lt_of_le_of_lt (Nat.sub_le _ _) (h i)
def nativeCofactorPairRadix {n m:ℕ}(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m):ExpRadixPoly :=
  let u:=nativeCofactorReducedTerm a s t
  [⟨expRadixEncode n u.power,expRadixEncode m (fun i=>(8+t.phase i).toNat),⟨sign*coeff,0⟩⟩,
   ⟨expRadixEncode n u.power,expRadixEncode m (fun i=>(8-t.phase i).toNat),⟨sign*coeff,0⟩⟩]
lemma nativeCofactorPairRadix_positive_raw {n m:ℕ}(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m)
    (h:∀ i,t.power i<32)(hq:∀ i,-1≤t.phase i ∧ t.phase i≤1):
    expRadixRaw n m 8 ⟨expRadixEncode n (nativeCofactorReducedTerm a s t).power,
      expRadixEncode m (fun i=>(8+t.phase i).toNat),⟨sign*coeff,0⟩⟩=
      ⟨⟨sign*coeff,0⟩,nativeCofactorReducedTerm a s t⟩ := by
  have P : ∀ i:Fin m,(8+t.phase i).toNat<32 := by
    intro i; have H:=hq i; omega
  change (⟨⟨sign*coeff,0⟩,⟨expRadixDecode n (expRadixEncode n (nativeCofactorReducedTerm a s t).power),
    fun i=>(expRadixDecode m (expRadixEncode m (fun j=>(8+t.phase j).toNat)) i:ℤ)-8⟩⟩:ExpRawTerm n m)=_
  rw [expRadixDecode_encode _ _ (nativeCofactorReducedTerm_fits a s t h),expRadixDecode_encode _ _ P]
  congr 1
  apply ExpTerm.ext
  · intro i; rfl
  · intro i; have H:=hq i; change ((8+t.phase i).toNat:ℤ)-8=t.phase i; omega
lemma nativeCofactorPairRadix_negative_raw {n m:ℕ}(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m)
    (h:∀ i,t.power i<32)(hq:∀ i,-1≤t.phase i ∧ t.phase i≤1):
    expRadixRaw n m 8 ⟨expRadixEncode n (nativeCofactorReducedTerm a s t).power,
      expRadixEncode m (fun i=>(8-t.phase i).toNat),⟨sign*coeff,0⟩⟩=
      ⟨⟨sign*coeff,0⟩,⟨(nativeCofactorReducedTerm a s t).power,fun i=> -t.phase i⟩⟩ := by
  have P : ∀ i:Fin m,(8-t.phase i).toNat<32 := by
    intro i; have H:=hq i; omega
  change (⟨⟨sign*coeff,0⟩,⟨expRadixDecode n (expRadixEncode n (nativeCofactorReducedTerm a s t).power),
    fun i=>(expRadixDecode m (expRadixEncode m (fun j=>(8-t.phase j).toNat)) i:ℤ)-8⟩⟩:ExpRawTerm n m)=_
  rw [expRadixDecode_encode _ _ (nativeCofactorReducedTerm_fits a s t h),expRadixDecode_encode _ _ P]
  congr 1
  apply ExpTerm.ext
  · intro i; rfl
  · intro i; have H:=hq i; change ((8-t.phase i).toNat:ℤ)-8= -t.phase i; omega
lemma nativeCofactorRadixRawGap {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(p:ExpRadixPoly):
    expRadixGap 8 v θ p=expRawGap v θ (p.map (expRadixRaw n m 8)) := by
  unfold expRadixGap expRawGap
  rw [expRadixSum_erase,expRadixSum_erase]
theorem nativeCofactorPairRadix_gap {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m)
    (h:∀ i,t.power i<32)(hq:∀ i,-1≤t.phase i ∧ t.phase i≤1):
    (expRadixGap 8 v θ (nativeCofactorPairRadix a s sign coeff t)).re=
      2*(sign:ℝ)*(coeff:ℝ)*expTermValue v θ (nativeCofactorReducedTerm a s t) := by
  rw [nativeCofactorRadixRawGap]
  simp only [nativeCofactorPairRadix,List.map_cons,List.map_nil,
    nativeCofactorPairRadix_positive_raw a s sign coeff t h hq,nativeCofactorPairRadix_negative_raw a s sign coeff t h hq]
  rw [expRawGap_re_eq _ _ _ (by simp)]
  simp only [expRawGapSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    expRawGapTerm,expTermValue,nativeCofactorReducedTerm,expAngle_neg,rgap_neg,Int.cast_mul]
  ring
def nativeCofactorValidTerm {n m:ℕ}(a s:Fin n)(t:ExpTerm n m):Prop :=
  4≤t.power a ∧ t.power s=1 ∧ (∀ i,t.power i<32) ∧ (∀ i,-1≤t.phase i∧t.phase i≤1)
instance {n m:ℕ}(a s:Fin n)(t:ExpTerm n m):Decidable (nativeCofactorValidTerm a s t) := by
  unfold nativeCofactorValidTerm; infer_instance
lemma nativeCofactorRadixGap_append {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(p q:ExpRadixPoly):
    expRadixGap 8 v θ (p++q)=expRadixGap 8 v θ p+expRadixGap 8 v θ q := by
  simp only [expRadixGap,expRadixSum,List.map_append,List.sum_append]
  ring
lemma nativeCofactorRadixGap_normalize {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(p:ExpRadixPoly):
    expRadixGap 8 v θ (expRadixNormalize p)=expRadixGap 8 v θ p := by
  unfold expRadixGap
  rw [expRadixNormalize_eval,expRadixNormalize_eval]
lemma nativeCofactorPairRadix_flatMap_gap {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)(sign:ℤ)(l:ExpCosts)
    (t:ℕ→ExpTerm n m)(h:∀ p∈l,p.2.den=1∧nativeCofactorValidTerm a s (t p.1)):
    (expRadixGap 8 v θ (l.flatMap fun p=>nativeCofactorPairRadix a s sign p.2.num (t p.1))).re=
      2*(sign:ℝ)*expCostsValue (fun i=>expTermValue v θ (nativeCofactorReducedTerm a s (t i))) l := by
  induction l with
  | nil=>simp [expRadixGap,expRadixSum,expCostsValue]
  | cons p l ih=>
    have H:=h p (by simp)
    have G:=ih (fun q hp=>h q (List.mem_cons_of_mem _ hp))
    have R : (p.2.num:ℝ)=(p.2:ℝ) := by
      rw [Rat.cast_def,H.1,Nat.cast_one,div_one]
    rw [List.flatMap_cons,nativeCofactorRadixGap_append,Complex.add_re,
      nativeCofactorPairRadix_gap v θ a s sign p.2.num _ H.2.2.2.1 H.2.2.2.2,G,
      expCostsValue_cons,R]
    ring
lemma nativeCofactorReducedCosts_scale {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)(has:a≠s)
    (l:ExpCosts)(t:ℕ→ExpTerm n m)(h:∀ p∈l,nativeCofactorValidTerm a s (t p.1)):
    (v a)^4*v s*expCostsValue (fun i=>expTermValue v θ (nativeCofactorReducedTerm a s (t i))) l=
      expCostsValue (fun i=>expTermValue v θ (t i)) l := by
  induction l with
  | nil=>simp [expCostsValue]
  | cons p l ih=>
    have H:=h p (by simp)
    have G:=ih (fun q hp=>h q (List.mem_cons_of_mem _ hp))
    rw [expCostsValue_cons,expCostsValue_cons,mul_add,G]
    have E:=nativeCofactorReducedTerm_scale v θ a s has (t p.1) H.1 H.2.1
    linear_combination (p.2:ℝ)*E
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior

/-- An in-range word is the exact numerical encoding of its decoded digits. -/
lemma expRadixFits_of_lt (n a : ℕ) (h : a<32^n) : expRadixFits n a := by
  induction n generalizing a with
  | zero =>
    simp [expRadixFits,expRadixEncode] at ⊢
    norm_num at h
    omega
  | succ n ih =>
    have H : a/32<32^n := by rw [pow_succ] at h;omega
    have I:=ih (a/32) H
    unfold expRadixFits at I ⊢
    change a%32+32*expRadixEncode n (expRadixDecode n (a/32))=a
    rw [I]
    omega

lemma expRadixDigit_lt (a i : ℕ) : expRadixDigit a i<32 := by
  induction i generalizing a with
  | zero=>exact Nat.mod_lt _ (by decide)
  | succ i ih=>exact ih (a/32)

lemma expRadixEncode_single (n : ℕ) (i : Fin n) (k : ℕ) :
    expRadixEncode n (expSingle i k)=k*32^i.val := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · change k+32*expRadixEncode n (fun j=>expSingle (0:Fin (n+1)) k j.succ)=k*32^0
      have E : (fun j : Fin n=>expSingle (0:Fin (n+1)) k j.succ)=(fun _=>0) := by
        funext j
        simp [expSingle]
      rw [E,expRadixEncode_zero]
      simp
    · change expSingle j.succ k 0+32*expRadixEncode n (fun v=>expSingle j.succ k v.succ)=k*32^(j.val+1)
      have E : (fun v : Fin n=>expSingle j.succ k v.succ)=expSingle j k := by
        funext v
        simp [expSingle]
      rw [E,ih]
      have nz : (0:Fin (n+1))≠j.succ := by
        intro h
        have hh:=congrArg Fin.val h
        change (0:ℕ)=j.val+1 at hh
        omega
      simp [expSingle,nz,pow_succ] <;> ring

/-- Radix subtraction of two distinct present exponents followed by
two bounded replacements. No vector encoding occurs in the numeric
algorithm. Outside the tested range the original monomial is kept. -/
def expRadixFastPSDStep (a b s p : ℕ) (r : ExpRadixTerm) : ExpRadixPoly :=
  if r.powerCode<32^18 ∧ 0<expRadixDigit r.powerCode a ∧ 0<expRadixDigit r.powerCode b ∧
      expRadixDigit r.powerCode s+2<32 ∧ expRadixDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.coeff⟩,⟨x+2*32^s,r.angleCode,r.coeff⟩]
  else [r]

theorem expRadixFastPSDStep_eval {m : ℕ} (d : ℕ) (v : Fin 18→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin 18) (hab : a≠b) (hsa : s≠a) (hsb : s≠b)
    (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixTerm) :
    expRadixSum d v θ (expRadixFastPSDStep a.val b.val s.val p.val r)=expRadixEval d v θ r := by
  let k := expRadixDecode 18 r.powerCode
  let base := expPSDBase k a b
  let u := fun i=>base i+expSingle p 1 i
  let w := fun i=>base i+expSingle s 2 i
  by_cases H : r.powerCode<32^18 ∧ 0<k a ∧ 0<k b ∧ k s+2<32 ∧ k p+1<32
  · have K:=expRadixFits_of_lt 18 _ H.1
    have X:=congrArg (expRadixEncode 18) (expPSDBase_eq k a b hab H.2.1 H.2.2.1)
    rw [expRadixEncode_add,expRadixEncode_add,expRadixEncode_single,expRadixEncode_single] at X
    change expRadixEncode 18 k=expRadixEncode 18 base+1*32^a.val+1*32^b.val at X
    have K' : expRadixEncode 18 k=r.powerCode := K
    rw [K'] at X
    have B : expRadixEncode 18 base=r.powerCode-32^a.val-32^b.val := by omega
    have U : expRadixEncode 18 u=expRadixEncode 18 base+32^p.val := by
      unfold u
      rw [expRadixEncode_add,expRadixEncode_single,one_mul]
    have W : expRadixEncode 18 w=expRadixEncode 18 base+2*32^s.val := by
      unfold w
      rw [expRadixEncode_add,expRadixEncode_single]
    have hu : ∀ i,u i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hp : i=p
      · subst i; simpa [u,base,expPSDBase,expSingle,hpa,hpb] using H.2.2.2.2
      · simp only [u,base,expPSDBase,expSingle,if_neg hp,add_zero]
        split <;> split <;> omega
    have hw : ∀ i,w i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hs : i=s
      · subst i; simpa [w,base,expPSDBase,expSingle,hsa,hsb] using H.2.2.2.1
      · simp only [w,base,expPSDBase,expSingle,if_neg hs,add_zero]
        split <;> split <;> omega
    have E : (expRadixFastPSDStep a.val b.val s.val p.val r).map (expRadixRaw 18 m d)=
        expPSDStep a b s p (expRadixRaw 18 m d r) := by
      unfold expRadixFastPSDStep
      have HH : r.powerCode<32^18 ∧ 0<expRadixDigit r.powerCode a.val ∧
          0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
          expRadixDigit r.powerCode p.val+1<32 := H
      rw [if_pos HH]
      rw [←B]
      dsimp only
      rw [←U,←W]
      simp only [List.map_cons,List.map_nil,expRadixRaw,expRadixDecode_encode 18 u hu,expRadixDecode_encode 18 w hw]
      change _=(if 0<k a ∧ 0<k b then _ else _)
      rw [if_pos ⟨H.2.1,H.2.2.1⟩]
    rw [expRadixSum_erase,E,expPSDStep_eval v θ a b s p hab h]
    rfl
  · have E : ¬(r.powerCode<32^18 ∧ 0<expRadixDigit r.powerCode a.val ∧
      0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
      expRadixDigit r.powerCode p.val+1<32) := H
    unfold expRadixFastPSDStep
    rw [if_neg E]
    simp [expRadixSum]

def expRadixFastPSDPolyStep (a b s p : ℕ) (r : ExpRadixPoly) : ExpRadixPoly :=
  r.flatMap (expRadixFastPSDStep a b s p)

theorem expRadixFastPSDPolyStep_eval {m : ℕ} (d : ℕ) (v : Fin 18→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin 18) (hab : a≠b) (hsa : s≠a) (hsb : s≠b) (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixPoly) :
    expRadixSum d v θ (expRadixFastPSDPolyStep a.val b.val s.val p.val r)=expRadixSum d v θ r := by
  induction r with
  | nil=>rfl
  | cons t r ih=>
    change expRadixSum d v θ (expRadixFastPSDStep a.val b.val s.val p.val t++expRadixFastPSDPolyStep a.val b.val s.val p.val r)=_
    rw [expRadixSum_append,expRadixFastPSDStep_eval d v θ a b s p hab hsa hsb hpa hpb h,ih]
    rfl

def forkARadixFastPSDNormalize (r : ExpRadixPoly) : ExpRadixPoly :=
  expRadixNormalize (expRadixFastPSDPolyStep 12 13 14 17
    (expRadixFastPSDPolyStep 5 6 7 16 (expRadixFastPSDPolyStep 1 2 3 15 r)))

theorem forkARadixFastPSDNormalize_eval (d : ℕ) (v : Fin 18→ℝ) {m : ℕ} (θ : Fin m→ℝ) (r : ExpRadixPoly)
    (h0 : v 1*v 2=v 15+(v 3)^2)
    (h2 : v 5*v 6=v 16+(v 7)^2)
    (h6 : v 12*v 13=v 17+(v 14)^2) :
    expRadixSum d v θ (forkARadixFastPSDNormalize r)=expRadixSum d v θ r := by
  rw [forkARadixFastPSDNormalize,expRadixNormalize_eval]
  exact (expRadixFastPSDPolyStep_eval d v θ 12 13 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) h6
      (expRadixFastPSDPolyStep 5 6 7 16 (expRadixFastPSDPolyStep 1 2 3 15 r))).trans
    ((expRadixFastPSDPolyStep_eval d v θ 5 6 7 16 (by decide) (by decide) (by decide) (by decide) (by decide) h2
      (expRadixFastPSDPolyStep 1 2 3 15 r)).trans
      (expRadixFastPSDPolyStep_eval d v θ 1 2 3 15 (by decide) (by decide) (by decide) (by decide) (by decide) h0 r))
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior
def sepRadixFastPSDStepN (n a b s p : ℕ) (r : ExpRadixTerm) : ExpRadixPoly :=
  if r.powerCode<32^n ∧ 0<expRadixDigit r.powerCode a ∧ 0<expRadixDigit r.powerCode b ∧
      expRadixDigit r.powerCode s+2<32 ∧ expRadixDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.coeff⟩,⟨x+2*32^s,r.angleCode,r.coeff⟩]
  else [r]

theorem sepRadixFastPSDStepN_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (hsa : s≠a) (hsb : s≠b)
    (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixTerm) :
    expRadixSum d v θ (sepRadixFastPSDStepN n a.val b.val s.val p.val r)=expRadixEval d v θ r := by
  let k := expRadixDecode n r.powerCode
  let base := expPSDBase k a b
  let u := fun i=>base i+expSingle p 1 i
  let w := fun i=>base i+expSingle s 2 i
  by_cases H : r.powerCode<32^n ∧ 0<k a ∧ 0<k b ∧ k s+2<32 ∧ k p+1<32
  · have K:=expRadixFits_of_lt n _ H.1
    have X:=congrArg (expRadixEncode n) (expPSDBase_eq k a b hab H.2.1 H.2.2.1)
    rw [expRadixEncode_add,expRadixEncode_add,expRadixEncode_single,expRadixEncode_single] at X
    change expRadixEncode n k=expRadixEncode n base+1*32^a.val+1*32^b.val at X
    have K' : expRadixEncode n k=r.powerCode := K
    rw [K'] at X
    have B : expRadixEncode n base=r.powerCode-32^a.val-32^b.val := by omega
    have U : expRadixEncode n u=expRadixEncode n base+32^p.val := by
      unfold u
      rw [expRadixEncode_add,expRadixEncode_single,one_mul]
    have W : expRadixEncode n w=expRadixEncode n base+2*32^s.val := by
      unfold w
      rw [expRadixEncode_add,expRadixEncode_single]
    have hu : ∀ i,u i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hp : i=p
      · subst i; simpa [u,base,expPSDBase,expSingle,hpa,hpb] using H.2.2.2.2
      · simp only [u,base,expPSDBase,expSingle,if_neg hp,add_zero]
        split <;> split <;> omega
    have hw : ∀ i,w i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hs : i=s
      · subst i; simpa [w,base,expPSDBase,expSingle,hsa,hsb] using H.2.2.2.1
      · simp only [w,base,expPSDBase,expSingle,if_neg hs,add_zero]
        split <;> split <;> omega
    have E : (sepRadixFastPSDStepN n a.val b.val s.val p.val r).map (expRadixRaw n m d)=
        expPSDStep a b s p (expRadixRaw n m d r) := by
      unfold sepRadixFastPSDStepN
      have HH : r.powerCode<32^n ∧ 0<expRadixDigit r.powerCode a.val ∧
          0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
          expRadixDigit r.powerCode p.val+1<32 := H
      rw [if_pos HH]
      rw [←B]
      dsimp only
      rw [←U,←W]
      simp only [List.map_cons,List.map_nil,expRadixRaw,expRadixDecode_encode n u hu,expRadixDecode_encode n w hw]
      change _=(if 0<k a ∧ 0<k b then _ else _)
      rw [if_pos ⟨H.2.1,H.2.2.1⟩]
    rw [expRadixSum_erase,E,expPSDStep_eval v θ a b s p hab h]
    rfl
  · have E : ¬(r.powerCode<32^n ∧ 0<expRadixDigit r.powerCode a.val ∧
      0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
      expRadixDigit r.powerCode p.val+1<32) := H
    unfold sepRadixFastPSDStepN
    rw [if_neg E]
    simp [expRadixSum]

def sepRadixFastPSDPolyStepN (n a b s p : ℕ) (r : ExpRadixPoly) : ExpRadixPoly :=
  r.flatMap (sepRadixFastPSDStepN n a b s p)

theorem sepRadixFastPSDPolyStepN_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (hsa : s≠a) (hsb : s≠b) (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixPoly) :
    expRadixSum d v θ (sepRadixFastPSDPolyStepN n a.val b.val s.val p.val r)=expRadixSum d v θ r := by
  induction r with
  | nil=>rfl
  | cons t r ih=>
    change expRadixSum d v θ (sepRadixFastPSDStepN n a.val b.val s.val p.val t++sepRadixFastPSDPolyStepN n a.val b.val s.val p.val r)=_
    rw [expRadixSum_append,sepRadixFastPSDStepN_eval d v θ a b s p hab hsa hsb hpa hpb h,ih]
    rfl

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

def pureRadixWordEncode : (n : ℕ)→(Fin n→ℕ)→ℕ
  | 0,_=>0
  | n+1,f=>f 0+32*pureRadixWordEncode n (fun j=>f j.succ)

def pureRadixWordDigit : ℕ→ℕ→ℕ
  | a,0=>a%32
  | a,i+1=>pureRadixWordDigit (a/32) i

def pureRadixWordDecode (n a : ℕ) : Fin n→ℕ := fun i=>pureRadixWordDigit a i.val

def pureRadixTargetAdmissible (m d q : ℕ) : Prop :=
  pureRadixWordEncode m (pureRadixWordDecode m q)=q ∧
    ∀ i,pureRadixWordDecode m q i≤2*d

instance (m d q : ℕ) : Decidable (pureRadixTargetAdmissible m d q) := by
  unfold pureRadixTargetAdmissible
  infer_instance

def pureRadixTargetExpand {k : ℕ} (q : ℕ) (A : PureRadixMatrix (k+1))
    (i : Fin (k+1)) (C : Fin (k+1)→ℕ→PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize ((List.ofFn fun j : Fin (k+1)=>
    (A i j).flatMap (fun a=>if a.angleCode≤q then
      ((C j (q-a.angleCode)).map (fun b=>pureRadixScale ((-1:ℤ)^(i.val+j.val)) (pureRadixMul b a)))
      else [])).flatten)

def pureRadixSparseDetAtPruned (m : ℕ) : (k : ℕ)→ℕ→PureRadixMatrix k→PureRadixPoly
  | 0,q,_=>if q=0 then [pureRadixOne] else []
  | k+1,q,A=>
    if pureRadixTargetAdmissible m (k+1) q then
      let i:=pureRadixPickRow A
      pureRadixTargetExpand q A i (fun j r=>pureRadixSparseDetAtPruned m k r (fun u v=>A (i.succAbove u) (j.succAbove v)))
    else []

def purePhaseCollect : List ℕ→List ℕ
  | []=>[]
  | a::r=>match purePhaseCollect r with
    | []=>[a]
    | b::q=>if a=b then b::q else a::b::q

def purePhaseNormalize (p : List ℕ) : List ℕ :=
  purePhaseCollect (pureRadixSortFuel (fun a b=>decide (a≤b)) p.length p)

def pureRadixPhaseExpand {k : ℕ} (A : PureRadixMatrix (k+1)) (i : Fin (k+1)) (C : Fin (k+1)→List ℕ) : List ℕ :=
  purePhaseNormalize ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then [] else (C j).flatMap (fun q=>(A i j).map (fun a=>q+a.angleCode))).flatten)

def pureRadixPhaseCandidates : (k : ℕ)→PureRadixMatrix k→List ℕ
  | 0,_=>[0]
  | k+1,A=>
    let i:=pureRadixPickRow A
    pureRadixPhaseExpand A i (fun j=>if A i j=[] then [] else
      pureRadixPhaseCandidates k (fun u v=>A (i.succAbove u) (j.succAbove v)))

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def sepPureFastPSDStepN (n a b s p : ℕ) (r : PureRadixTerm) : PureRadixPoly :=
  if r.powerCode<32^n ∧ 0<pureRadixWordDigit r.powerCode a ∧ 0<pureRadixWordDigit r.powerCode b ∧
      pureRadixWordDigit r.powerCode s+2<32 ∧ pureRadixWordDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.re,r.im⟩,⟨x+2*32^s,r.angleCode,r.re,r.im⟩]
  else [r]
def sepPureFastPSDPolyStepN (n a b s p : ℕ) (r : PureRadixPoly) : PureRadixPoly :=
  r.flatMap (sepPureFastPSDStepN n a b s p)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pureRadixFastPSDStep (a b s p : ℕ) (r : PureRadixTerm) : PureRadixPoly :=
  if r.powerCode<32^18 ∧ 0<pureRadixWordDigit r.powerCode a ∧ 0<pureRadixWordDigit r.powerCode b ∧
      pureRadixWordDigit r.powerCode s+2<32 ∧ pureRadixWordDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.re,r.im⟩,⟨x+2*32^s,r.angleCode,r.re,r.im⟩]
  else [r]
def pureRadixFastPSDPolyStep (a b s p : ℕ) (r : PureRadixPoly) : PureRadixPoly :=
  r.flatMap (pureRadixFastPSDStep a b s p)
def pureForkARadixFastPSDNormalize (r : PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize (pureRadixFastPSDPolyStep 12 13 14 17
    (pureRadixFastPSDPolyStep 5 6 7 16 (pureRadixFastPSDPolyStep 1 2 3 15 r)))
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
lemma pureRadixFastPSDDigit_eq (a i : ℕ) : pureRadixWordDigit a i=expRadixDigit a i := by
  induction i generalizing a with
  | zero=>rfl
  | succ i ih=>exact ih (a/32)
lemma expRadixFastPSDStep_map (a b s p : ℕ) (r : ExpRadixTerm) :
    (expRadixFastPSDStep a b s p r).map expRadixToPure=
      pureRadixFastPSDStep a b s p (expRadixToPure r) := by
  unfold expRadixFastPSDStep pureRadixFastPSDStep
  simp only [expRadixToPure,pureRadixFastPSDDigit_eq]
  split <;> rfl
lemma expRadixFastPSDPolyStep_map (a b s p : ℕ) (r : ExpRadixPoly) :
    (expRadixFastPSDPolyStep a b s p r).map expRadixToPure=
      pureRadixFastPSDPolyStep a b s p (r.map expRadixToPure) := by
  unfold expRadixFastPSDPolyStep pureRadixFastPSDPolyStep
  rw [List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro t ht
  exact expRadixFastPSDStep_map a b s p t
theorem forkARadixFastPSDNormalize_map (r : ExpRadixPoly) :
    (forkARadixFastPSDNormalize r).map expRadixToPure=
      pureForkARadixFastPSDNormalize (r.map expRadixToPure) := by
  simp only [forkARadixFastPSDNormalize,pureForkARadixFastPSDNormalize,
    expRadixNormalize_map,expRadixFastPSDPolyStep_map]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
lemma sepRadixFastPSDStepN_map (n a b s p : ℕ) (r : ExpRadixTerm) :
    (sepRadixFastPSDStepN n a b s p r).map expRadixToPure=
      sepPureFastPSDStepN n a b s p (expRadixToPure r) := by
  unfold sepRadixFastPSDStepN sepPureFastPSDStepN
  simp only [expRadixToPure,pureRadixFastPSDDigit_eq]
  split <;> rfl
lemma sepRadixFastPSDPolyStepN_map (n a b s p : ℕ) (r : ExpRadixPoly) :
    (sepRadixFastPSDPolyStepN n a b s p r).map expRadixToPure=
      sepPureFastPSDPolyStepN n a b s p (r.map expRadixToPure) := by
  unfold sepRadixFastPSDPolyStepN sepPureFastPSDPolyStepN
  rw [List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro t ht
  exact sepRadixFastPSDStepN_map n a b s p t
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def straightNativeSector15CofactorFullNormPhases : ExpRadixPoly := expRadixNonconstant 6 8 (expRadixNormalize (sepRadixFastPSDPolyStepN 17 12 13 14 16 straightNativeSector15CofactorPoly))
def straightNativeSector15CofactorFullSelectedRadix : ExpRadixPoly :=
  (straightNativeSector15PosCapacity.flatMap fun p=>nativeCofactorPairRadix 0 15 1 p.2.num (straightNativeSector15PosTerm p.1))++
  (straightNativeSector15NegCapacity.flatMap fun p=>nativeCofactorPairRadix 0 15 (-1) p.2.num (straightNativeSector15NegTerm p.1))
theorem straightNativeSector15CofactorFullPos_valid : ∀ p∈straightNativeSector15PosCapacity,p.2.den=1∧nativeCofactorValidTerm (0:Fin 17) 15 (straightNativeSector15PosTerm p.1) := by
  decide +kernel
theorem straightNativeSector15CofactorFullNeg_valid : ∀ p∈straightNativeSector15NegCapacity,p.2.den=1∧nativeCofactorValidTerm (0:Fin 17) 15 (straightNativeSector15NegTerm p.1) := by
  decide +kernel
theorem straightNativeSector15CofactorFullSelected_exact : expRadixNormalize straightNativeSector15CofactorFullSelectedRadix=expRadixNormalize straightNativeSector15CofactorFullNormPhases := by
  apply expRadixToPure_list_injective
  simp only [expRadixNormalize_map]
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem straightNativeSector15Debt009_valid : ∀ a∈straightNativeSector15Debt009.charges, expChargeValid straightNativeSector15PosTerm straightNativeSector15Lower straightNativeSector15Cap straightNativeSector15Unbounded (straightNativeSector15NegTerm 9) a := by
  decide +kernel
theorem straightNativeSector15DebtBook_valid : ∀ e∈straightNativeSector15DebtBook,∀ a∈e.charges,
    expChargeValid straightNativeSector15PosTerm straightNativeSector15Lower straightNativeSector15Cap straightNativeSector15Unbounded (straightNativeSector15NegTerm e.index) a := by
  intro e he
  simp only [straightNativeSector15DebtBook,List.mem_cons,List.not_mem_nil,or_false] at he
  subst e
  exact straightNativeSector15Debt009_valid
theorem straightNativeSector15DebtBook_debt : straightNativeSector15DebtBook.map (fun e=>(e.index,expDebtAmount e))=straightNativeSector15NegCapacity := by
  decide +kernel
theorem straightNativeSector15DebtBook_pay : expCostsTransparentCompact (straightNativeSector15DebtBook.flatMap expDebtCosts)=straightNativeSector15Pay := by
  decide +kernel
theorem straightNativeSector15DebtBook_budget : expCostsTransparentCompact (straightNativeSector15Pay++straightNativeSector15Spare)=straightNativeSector15PosCapacity := by
  decide +kernel
theorem straightNativeSector15Spare_nonneg : ∀ p∈straightNativeSector15Spare,0≤p.2 := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem straightNativeSector15_angular_budget (v:Fin 17→ℝ)(θ:Fin 6→ℝ)
    (hn:∀ i,0≤v i)
    (hl:∀ p∈straightNativeSector15Lower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠straightNativeSector15Unbounded→v i≤(straightNativeSector15Cap i:ℝ)) :
    expCostsValue (fun i=>expTermValue v θ (straightNativeSector15NegTerm i)) straightNativeSector15NegCapacity≤
      expCostsValue (fun i=>expTermValue v θ (straightNativeSector15PosTerm i)) straightNativeSector15PosCapacity := by
  let d : ExpCone 17:=⟨v,straightNativeSector15Lower,straightNativeSector15Cap,straightNativeSector15Unbounded,hn,hl,hc⟩
  have H := expDebtBook_sound d θ straightNativeSector15PosTerm straightNativeSector15NegTerm
    straightNativeSector15DebtBook straightNativeSector15DebtBook_valid
  change expCostsValue (fun i=>expTermValue v θ (straightNativeSector15NegTerm i))
      (straightNativeSector15DebtBook.map (fun e=>(e.index,expDebtAmount e)))≤
    expCostsValue (fun i=>expTermValue v θ (straightNativeSector15PosTerm i))
      (straightNativeSector15DebtBook.flatMap expDebtCosts) at H
  rw [straightNativeSector15DebtBook_debt] at H
  have G := expCostsTransparentCompact_sound (fun i=>expTermValue v θ (straightNativeSector15PosTerm i))
    (straightNativeSector15DebtBook.flatMap expDebtCosts)
  rw [straightNativeSector15DebtBook_pay] at G
  rw [←G] at H
  exact H.trans (expCostsBudget_transparent _ _ _ _
    (fun i=>expTermValue_nonneg v θ hn _) straightNativeSector15Spare_nonneg straightNativeSector15DebtBook_budget)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem straightNativeSector15CofactorFullSelected_gap (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    (expRadixGap 8 v θ straightNativeSector15CofactorFullNormPhases).re=
      2*expCostsValue (fun i=>expTermValue v θ (nativeCofactorReducedTerm 0 15 (straightNativeSector15PosTerm i))) straightNativeSector15PosCapacity-
      2*expCostsValue (fun i=>expTermValue v θ (nativeCofactorReducedTerm 0 15 (straightNativeSector15NegTerm i))) straightNativeSector15NegCapacity := by
  rw [←nativeCofactorRadixGap_normalize v θ straightNativeSector15CofactorFullNormPhases,←straightNativeSector15CofactorFullSelected_exact,nativeCofactorRadixGap_normalize]
  rw [straightNativeSector15CofactorFullSelectedRadix,nativeCofactorRadixGap_append,Complex.add_re,
    nativeCofactorPairRadix_flatMap_gap _ _ _ _ _ _ _ straightNativeSector15CofactorFullPos_valid,
    nativeCofactorPairRadix_flatMap_gap _ _ _ _ _ _ _ straightNativeSector15CofactorFullNeg_valid]
  push_cast
  ring
theorem straightNativeSector15CofactorFullGroundBudget (v:Fin 17→ℝ)(θ:Fin 6→ℝ)
    (hn:∀ i,0≤v i)
    (hl:∀ p∈straightNativeSector15Lower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠straightNativeSector15Unbounded→v i≤(straightNativeSector15Cap i:ℝ)):
    0≤(v 0)^4*v 15*(expRadixGap 8 v θ straightNativeSector15CofactorFullNormPhases).re := by
  rw [straightNativeSector15CofactorFullSelected_gap,mul_sub]
  have P:=nativeCofactorReducedCosts_scale v θ 0 15 (by decide)
    straightNativeSector15PosCapacity straightNativeSector15PosTerm (fun p hp=>(straightNativeSector15CofactorFullPos_valid p hp).2)
  have N:=nativeCofactorReducedCosts_scale v θ 0 15 (by decide)
    straightNativeSector15NegCapacity straightNativeSector15NegTerm (fun p hp=>(straightNativeSector15CofactorFullNeg_valid p hp).2)
  have H := straightNativeSector15_angular_budget v θ hn hl hc
  linarith [P,N]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open MvPolynomial
/-- The actual relation variety is parametrized by arbitrary real
assignments with the two slack coordinates overwritten. -/
noncomputable def subValues (v:Fin 17→ℝ) (i:Fin 17):ℝ :=
  if i=15 then v 1*v 2-(v 3)^2 else if i=16 then v 12*v 13-(v 14)^2 else v i
lemma eval_psdSpecialize (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ) :
    MvPolynomial.eval v (psdSpecialize P)=MvPolynomial.eval (subValues v) P := by
  rw [psdSpecialize,MvPolynomial.map_eval₂Hom]
  have C0 : (MvPolynomial.eval v).comp (C : ℝ→+* MvPolynomial (Fin 17) ℝ)=RingHom.id ℝ := by
    ext x
    simp
  rw [C0]
  change MvPolynomial.eval (fun i=>MvPolynomial.eval v (psdSub i)) P=_
  have E : (fun i=>MvPolynomial.eval v (psdSub i))=subValues v := by
    funext i
    by_cases h15:i=15
    · simp [psdSub,subValues,h15]
    by_cases h16:i=16
    · simp [psdSub,subValues,h15,h16]
    · simp [psdSub,subValues,h15,h16]
  rw [E]
lemma subValues_eq0 (v:Fin 17→ℝ) :
    subValues v 1*subValues v 2=subValues v 15+(subValues v 3)^2 := by
  simp [subValues] <;> ring
lemma subValues_eq2 (v:Fin 17→ℝ) :
    subValues v 12*subValues v 13=subValues v 16+(subValues v 14)^2 := by
  simp [subValues] <;> ring
/-- Equality on the entire actual two-PSD relation variety suffices
for equality of the normalized linear evaluation on arbitrary magnitudes.
The normalized functional necessarily annihilates the relation ideal. -/
theorem normLinear_eq_of_psd_eval_eq (v:Fin 17→ℝ) (P Q:MvPolynomial (Fin 17) ℝ)
    (h:∀ w:Fin 17→ℝ,
      w 1*w 2=w 15+(w 3)^2→w 12*w 13=w 16+(w 14)^2→
      MvPolynomial.eval w P=MvPolynomial.eval w Q) :
    normLinear v P=normLinear v Q := by
  have E : psdSpecialize P=psdSpecialize Q := by
    apply MvPolynomial.funext
    intro w
    rw [eval_psdSpecialize,eval_psdSpecialize]
    exact h (subValues w) (subValues_eq0 w) (subValues_eq2 w)
  rw [← normLinear_psdSpecialize v P,← normLinear_psdSpecialize v Q,E]
end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15Minor
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped BigOperators
lemma normalizedGap_on_psd (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(h:v 12*v 13=v 16+(v 14)^2):
    expRadixGap 8 v θ straightNativeSector15CofactorFullNormPhases=expRadixGap 8 v θ straightNativeSector15CofactorPoly := by
  rw [straightNativeSector15CofactorFullNormPhases,expRadixNonconstant_gap _ _ _ _ (by decide)]
  unfold expRadixGap
  rw [expRadixNormalize_eval,expRadixNormalize_eval]
  have E (ψ:Fin 6→ℝ): expRadixSum 8 v ψ (sepRadixFastPSDPolyStepN 17 12 13 14 16 straightNativeSector15CofactorPoly) =
      expRadixSum 8 v ψ straightNativeSector15CofactorPoly := by
    exact sepRadixFastPSDPolyStepN_eval 8 v ψ (12:Fin 17) (13:Fin 17) (14:Fin 17) (16:Fin 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) h straightNativeSector15CofactorPoly
  rw [E,E]
noncomputable def expectedReducedPoly (θ:Fin 6→ℝ):MvPolynomial (Fin 17) ℝ :=
  2*(straightNativeSector15PosCapacity.map (fun p=>expectedTerm θ p.2 (nativeCofactorReducedTerm 0 15 (straightNativeSector15PosTerm p.1)))).sum-
  2*(straightNativeSector15NegCapacity.map (fun p=>expectedTerm θ p.2 (nativeCofactorReducedTerm 0 15 (straightNativeSector15NegTerm p.1)))).sum
lemma expectedReducedPoly_eval (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    MvPolynomial.eval v (expectedReducedPoly θ)=(expRadixGap 8 v θ straightNativeSector15CofactorFullNormPhases).re := by
  rw [straightNativeSector15CofactorFullSelected_gap]
  unfold expectedReducedPoly expCostsValue
  simp only [map_sub,map_mul,map_ofNat,map_list_sum,List.map_map]
  have E (l:ExpCosts)(T:ℕ→ExpTerm 17 6):
      (l.map ((MvPolynomial.eval v) ∘ fun p=>expectedTerm θ p.2 (nativeCofactorReducedTerm 0 15 (T p.1)))).sum =
      (l.map (fun p=> (p.2:ℝ)*expTermValue v θ (nativeCofactorReducedTerm 0 15 (T p.1)))).sum := by
    congr 1
    apply List.map_congr_left
    intro p hp
    change MvPolynomial.eval v (expectedTerm θ p.2 (nativeCofactorReducedTerm 0 15 (T p.1)))=_
    exact expectedTerm_eval v θ p.2 _
  rw [E straightNativeSector15PosCapacity straightNativeSector15PosTerm,
    E straightNativeSector15NegCapacity straightNativeSector15NegTerm]
lemma posClean : ∀ p∈straightNativeSector15PosCapacity,cleanTerm (nativeCofactorReducedTerm (0:Fin 17) 15 (straightNativeSector15PosTerm p.1)) := by
  decide +kernel
lemma negClean : ∀ p∈straightNativeSector15NegCapacity,cleanTerm (nativeCofactorReducedTerm (0:Fin 17) 15 (straightNativeSector15NegTerm p.1)) := by
  decide +kernel
lemma expectedReducedPoly_norm (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    normLinear v (expectedReducedPoly θ)=MvPolynomial.eval v (expectedReducedPoly θ) := by
  have Eclean (l:ExpCosts)(T:ℕ→ExpTerm 17 6)(h:∀ p∈l,cleanTerm (nativeCofactorReducedTerm 0 15 (T p.1))):
    normLinear v (l.map (fun p=>expectedTerm θ p.2 (nativeCofactorReducedTerm 0 15 (T p.1)))).sum=
      MvPolynomial.eval v (l.map (fun p=>expectedTerm θ p.2 (nativeCofactorReducedTerm 0 15 (T p.1)))).sum := by
    simp only [map_list_sum,List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    change normLinear v (expectedTerm θ p.2 (nativeCofactorReducedTerm 0 15 (T p.1))) =
      MvPolynomial.eval v (expectedTerm θ p.2 (nativeCofactorReducedTerm 0 15 (T p.1)))
    rw [normLinear_expectedTerm_of_clean v θ _ _ (h p hp),expectedTerm_eval]
  unfold expectedReducedPoly
  rw [map_sub,map_sub]
  have P:=Eclean straightNativeSector15PosCapacity straightNativeSector15PosTerm posClean
  have N:=Eclean straightNativeSector15NegCapacity straightNativeSector15NegTerm negClean
  rw [show (2:MvPolynomial (Fin 17) ℝ)=C (2:ℝ) from (MvPolynomial.C_eq_coe_nat (σ:=Fin 17) (R:=ℝ) 2).symm,
    ←smul_eq_C_mul,←smul_eq_C_mul,map_smul,map_smul,P,N]
  simp
noncomputable def minor (θ:Fin 6→ℝ):Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 17) ℂ) :=
  (polyMatrix θ).submatrix ![0,1,2,3,5,7,8,9] ![0,1,2,3,5,7,8,9]
lemma minor_eval_on_psd (v:Fin 17→ℝ)(θ:Fin 6→ℝ)(h0:v 1*v 2=v 15+(v 3)^2)(h1:v 12*v 13=v 16+(v 14)^2):
    MvPolynomial.eval v (polyRealPart ((minor 0).det-(minor θ).det))=MvPolynomial.eval v (expectedReducedPoly θ) := by
  rw [eval_polyRealPart,map_sub,RingHom.map_det,RingHom.map_det]
  have E (φ:Fin 6→ℝ):((minor φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det=expRadixSum 8 v φ straightNativeSector15CofactorPoly := by
    change (((polyMatrix φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).submatrix ![0,1,2,3,5,7,8,9] ![0,1,2,3,5,7,8,9]).det=_
    rw [polyMatrix_eval,straightNativeSector15CofactorPhysical_eval]
  change (((minor 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((minor θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  rw [E,E,←expRadixGap,←normalizedGap_on_psd v θ h1,expectedReducedPoly_eval]
theorem normalized_minor_ground (v:Fin 17→ℝ)(θ:Fin 6→ℝ):
    normLinear v (polyRealPart ((minor 0).det-(minor θ).det))=
      (expRadixGap 8 v θ straightNativeSector15CofactorFullNormPhases).re := by
  rw [normLinear_eq_of_psd_eval_eq v _ _ (fun z hz0 hz1=>minor_eval_on_psd z θ hz0 hz1),
    expectedReducedPoly_norm,expectedReducedPoly_eval]
end Astra2.FourStraightNormalizedPolynomialV1.Sector15Minor
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1.Sector15Minor
open Matrix MvPolynomial Astra2.FourStraightNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped Matrix BigOperators
lemma normalized_cofactor_pos_sum (v:Fin 17→ℝ)(p:MvPolynomial (Fin 17) ℂ):
    normLinear v (polyRealPart p)=∑ e∈p.support,(p.coeff e).re*normWeight v e := by
  rw [polyRealPart,map_sum]
  simp only [normLinear_monomial]
theorem actual_historical_cofactor_nonneg : Astra2.OriginalStraightSector15CofactorFacts.H2 := by
  intro v φ hn hu ha hb hc hd he hf hg hh hi hj
  have hlv : ∀ p∈straightNativeSector15Lower,(v p.2)^2≤v p.1 := by
    intro p hp
    simp only [straightNativeSector15Lower,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hc
    · exact hd
    · exact he
    · exact hf
    · exact hg
    · exact hh
    · exact hi
    · exact hj
  have hcv : ∀ i,i≠straightNativeSector15Unbounded→v i≤(straightNativeSector15Cap i:ℝ) := by
    intro i hi
    by_cases h:i=3
    · subst i; simpa [straightNativeSector15Cap] using ha
    by_cases h':i=14
    · subst i; simpa [straightNativeSector15Cap] using hb
    simpa [straightNativeSector15Cap,h,h'] using hu i hi
  let w (i:Fin 17):ℝ := if i=16 then 0 else v i
  have hn' : ∀ i,0≤w i := by
    intro i; by_cases h:i=16 <;> simp [w,h,hn]
  have hl' : ∀ p∈straightNativeSector15Lower,(w p.2)^2≤w p.1 := by
    intro p hp
    simp only [straightNativeSector15Lower,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa [w] using hc
    · simpa [w] using hd
    · simpa [w] using he
    · simpa [w] using hf
    · simpa [w] using hg
    · simpa [w] using hh
    · simpa [w] using hi
    · simpa [w] using hj
  have hc' : ∀ i,i≠straightNativeSector15Unbounded→w i≤(straightNativeSector15Cap i:ℝ) := by
    intro i hi
    by_cases h:i=16
    · subst i; norm_num [w,straightNativeSector15Cap,show (16:Fin 17)≠3 by decide,show (16:Fin 17)≠14 by decide]
    · simpa [w,h] using hcv i hi
  have T:=straightNativeSector15CofactorFullGroundBudget w φ hn' hl' hc'
  have E:=normalized_minor_ground w φ
  rw [normalized_cofactor_pos_sum] at E
  rw [←E] at T
  have U : 0≤(∑ e∈((minor 0).det-(minor φ).det).support,
      (((minor 0).det-(minor φ).det).coeff e).re*normWeight w e)*(w 0)^4*w 15 := by
    simpa only [mul_comm,mul_left_comm,mul_assoc] using T
  exact U
end Astra2.FourStraightNormalizedPolynomialV1.Sector15Minor
end

section
namespace Astra2.OriginalStraightSector15CofactorJoin
theorem complete_original : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 :=
  Astra2.OriginalStraightSector15CofactorFacts.main
    Astra2.FourStraightNormalizedPolynomialV1.Sector15.actual_historical_cofactor_identity
    Astra2.FourStraightNormalizedPolynomialV1.Sector15Minor.actual_historical_cofactor_nonneg
end Astra2.OriginalStraightSector15CofactorJoin
end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := Astra2.OriginalStraightSector15CofactorJoin.complete_original
