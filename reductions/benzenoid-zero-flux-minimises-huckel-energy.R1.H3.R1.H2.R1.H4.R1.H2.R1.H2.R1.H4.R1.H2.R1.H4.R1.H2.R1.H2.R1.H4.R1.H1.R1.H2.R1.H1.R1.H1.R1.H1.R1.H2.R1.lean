import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Universal weighted formal Fourier coefficient projection, exact original matrix specialization, and genuine original formal scalar inequality. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
open Matrix MvPolynomial
open scoped BigOperators
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
def H1 : Prop :=
  ∀ (P:MvPolynomial (Fin 17) (AddMonoidAlgebra ℂ (Fin 6→ℤ)))(W:(Fin 17→₀ℕ)→ℝ)(φ:Fin 6→ℝ)
    (E:(Fin 6→ℝ)→(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ),
    (∀ θ p,E θ p=∑ a∈p.coeff.support,p.coeff a*Complex.exp ((((∑ j,(a j:ℝ)*θ j):ℝ):ℂ)*Complex.I)) →
    let q:=MvPolynomial.map (E 0) P-MvPolynomial.map (E φ) P
    (∑ e∈q.support,(q.coeff e).re*W e)=
      ∑ e∈P.support,W e*(∑ a∈(P.coeff e).coeff.support,
        (((P.coeff e).coeff a).re*(1-Real.cos (∑ j,(a j:ℝ)*φ j))+
         ((P.coeff e).coeff a).im*Real.sin (∑ j,(a j:ℝ)*φ j)))

def H2 : Prop :=
  ∀ (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ),
    E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I →
    (∀ (j:Fin 6)(s:ℤ),E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=
      Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I)) →
    let Q:Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) (AddMonoidAlgebra ℂ (Fin 6→ℤ))):=(let I:=C (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I);let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e (j:Fin 6) (s:ℤ):=C (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
    let P:Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ):=(let I:=C Complex.I;let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e j (s:ℤ):=C (Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
    Q.map (MvPolynomial.map E)=P

def H3 : Prop :=
  ∀ (v:Fin 17 → ℝ) (φ:Fin 6 → ℝ),(∀ i,0≤ v i) → (∀ i,i≠0 → v i≤1) → (v 3≤1/2) → (v 14≤1/2) → ((v 3)^2≤ v 1) → ((v 3)^2≤ v 2) → ((v 7)^2≤ v 5) → ((v 7)^2≤ v 6) → ((v 10)^2≤ v 8) → ((v 10)^2≤ v 9) → ((v 14)^2≤ v 12) → ((v 14)^2≤ v 13) → 
  ∀ (Q:Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) (AddMonoidAlgebra ℂ (Fin 6→ℤ))))(W:(Fin 17→₀ℕ)→ℝ),
  Q=(let I:=C (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I);let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e (j:Fin 6) (s:ℤ):=C (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13]) →
  (let w (i:Fin 17):ℝ:=if i=15∨i=16 then 0 else v i
  let k (e:Fin 17→₀ ℕ)(i:Fin 17):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=12∨i=13 then min (e 12) (e 13) else 0
  (∀ e, W e=((∏ i,w i^(e i-k e i))*(w 15+(w 3)^2)^(min (e 1) (e 2))*(w 16+(w 14)^2)^(min (e 12) (e 13))))) →
  0 ≤ ∑ e∈Q.det.support,W e*(∑ a∈(Q.det.coeff e).coeff.support, (((Q.det.coeff e).coeff a).re*(1-Real.cos (∑ j,(a j:ℝ)*φ j))+((Q.det.coeff e).coeff a).im*Real.sin (∑ j,(a j:ℝ)*φ j)))

theorem main : H1 → H2 → H3 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 v φ hn hu ha hb hc hd he hf hg hh hi hj
  let f (θ:Fin 6→ℝ)(a:Fin 6→ℤ):ℝ:=∑ j,(a j:ℝ)*θ j
  let c (θ:Fin 6→ℝ) : Multiplicative (Fin 6→ℤ) →* ℂ := {
    toFun := fun a=>Complex.exp ((f θ a.toAdd:ℂ)*Complex.I)
    map_one' := by
      change Complex.exp ((f θ (0:Fin 6→ℤ):ℂ)*Complex.I)=1
      simp [f]
    map_mul' := by
      intro a b
      change Complex.exp ((f θ (a.toAdd+b.toAdd):ℂ)*Complex.I)=_
      have A : f θ (a.toAdd+b.toAdd)=f θ a.toAdd+f θ b.toAdd := by
        simp only [f,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]
      rw [A,Complex.ofReal_add,add_mul,Complex.exp_add] <;> rfl }
  let E (θ:Fin 6→ℝ):(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ:=(AddMonoidAlgebra.lift ℂ ℂ (Fin 6→ℤ) (c θ)).toRingHom
  have hE (θ:Fin 6→ℝ)(p:AddMonoidAlgebra ℂ (Fin 6→ℤ)):E θ p=∑ a∈p.coeff.support,p.coeff a*Complex.exp ((((∑ j,(a j:ℝ)*θ j):ℝ):ℂ)*Complex.I) := by
    change AddMonoidAlgebra.lift ℂ ℂ (Fin 6→ℤ) (c θ) p=_
    rw [AddMonoidAlgebra.lift_apply'] <;> rfl
  have hI (θ:Fin 6→ℝ):E θ (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I := by
    change AddMonoidAlgebra.lift ℂ ℂ (Fin 6→ℤ) (c θ) (AddMonoidAlgebra.single 0 Complex.I)=_
    rw [AddMonoidAlgebra.lift_single]
    simp [c,f,Algebra.smul_def]
  have hPhase (θ:Fin 6→ℝ)(j:Fin 6)(s:ℤ): E θ (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=
      Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I) := by
    change AddMonoidAlgebra.lift ℂ ℂ (Fin 6→ℤ) (c θ) (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) 1)=_
    rw [AddMonoidAlgebra.lift_single]
    have A : f θ (fun k=>if k=j then s else 0)= (s:ℝ)*θ j := by
      classical
      unfold f
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ h
        simp [h]
      · simp
    simp [c,A,Algebra.smul_def]
  let Q:Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) (AddMonoidAlgebra ℂ (Fin 6→ℤ))):=(let I:=C (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I);let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e (j:Fin 6) (s:ℤ):=C (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
  let P (θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ):=(let I:=C Complex.I;let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e j (s:ℤ):=C (Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
  let w (i:Fin 17):ℝ:=if i=15∨i=16 then 0 else v i
  let k (e:Fin 17→₀ ℕ)(i:Fin 17):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=12∨i=13 then min (e 12) (e 13) else 0
  let W (e:Fin 17→₀ ℕ):ℝ:=((∏ i,w i^(e i-k e i))*(w 15+(w 3)^2)^(min (e 1) (e 2))*(w 16+(w 14)^2)^(min (e 12) (e 13)))
  have A (θ:Fin 6→ℝ) : Q.map (MvPolynomial.map (E θ))=P θ := h2 θ (E θ) (hI θ) (hPhase θ)
  have D (θ:Fin 6→ℝ): MvPolynomial.map (E θ) Q.det=(P θ).det := by
    rw [RingHom.map_det]
    change (Q.map (MvPolynomial.map (E θ))).det=(P θ).det
    rw [A θ]
  let q:=MvPolynomial.map (E 0) Q.det-MvPolynomial.map (E φ) Q.det
  have V:=h1 Q.det W φ E hE
  change (∑ e∈q.support,(q.coeff e).re*W e)=∑ e∈Q.det.support,W e*(∑ a∈(Q.det.coeff e).coeff.support, (((Q.det.coeff e).coeff a).re*(1-Real.cos (∑ j,(a j:ℝ)*φ j))+((Q.det.coeff e).coeff a).im*Real.sin (∑ j,(a j:ℝ)*φ j))) at V
  have B:=h3 v φ hn hu ha hb hc hd he hf hg hh hi hj Q W rfl (fun e => rfl)
  rw [←V] at B
  have EGap:q=(P 0).det-(P φ).det := by
    unfold q
    rw [D 0,D φ]
  rw [EGap] at B
  exact B
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
