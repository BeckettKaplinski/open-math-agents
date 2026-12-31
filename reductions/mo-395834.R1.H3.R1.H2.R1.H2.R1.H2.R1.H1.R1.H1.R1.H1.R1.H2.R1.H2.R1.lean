import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduce pure nearby spatial disk images to finite geometric vertex certificates

The first child asks only for finite conforming geometric triangle
certificates on a centered square, with small source mesh and close
readouts at finitely many original vertices. In particular no new
continuous injective approximant occurs in that child's conclusion.
The second is the intrinsic finite vertex certificate assembly theorem:
source and target conformity and exact two-way vertex correspondence
imply an actual globally faithful continuous drawing and a pure
finite conforming geometric image. No global faithful approximation
is assumed by this reduction's assembly claim.

Credit: @damred.
-/
namespace OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open OMA.S_mo_395834 Set Metric Topology
noncomputable section

def H1 : Prop :=
 let D:=closedBall (0:ℝ×ℝ) 1
 ∀F:C(D,Space),Function.Injective F→∀ε η:ℝ,0<ε→0<η→
 ∃(n:ℕ)(B:Fin n→AffineBasis (Fin 3) ℝ (ℝ×ℝ))(A:Fin n→(ℝ×ℝ)→ᵃ[ℝ]Space),
   D=⋃i,convexHull ℝ (range (B i)) ∧
   (∀i,Function.Injective (A i)) ∧
   (∀i j,convexHull ℝ (range (B i))∩convexHull ℝ (range (B j))=
        convexHull ℝ (range (B i)∩range (B j))) ∧
   (∀i j,convexHull ℝ (range (fun a:Fin 3=>A i (B i a)))∩
        convexHull ℝ (range (fun a:Fin 3=>A j (B j a)))=
        convexHull ℝ (range (fun a:Fin 3=>A i (B i a))∩range (fun a:Fin 3=>A j (B j a)))) ∧
   (∀i j (a b:Fin 3),A i (B i a)=A j (B j b) ↔ B i a=B j b) ∧
   (∀i (a b:Fin 3),dist (B i a) (B i b)<η) ∧
   (∀i (a:Fin 3)(p:B i a∈D),dist (A i (B i a)) (F ⟨B i a,p⟩)<ε)

def H2 : Prop :=
 let D:=closedBall (0:ℝ×ℝ) 1
 ∀(n:ℕ)(B:Fin n→AffineBasis (Fin 3) ℝ (ℝ×ℝ))(A:Fin n→(ℝ×ℝ)→ᵃ[ℝ]Space),
   D=⋃i,convexHull ℝ (range (B i)) →
   (∀i,Function.Injective (A i)) →
   (∀i j,convexHull ℝ (range (B i))∩convexHull ℝ (range (B j))=
        convexHull ℝ (range (B i)∩range (B j))) →
   (∀i j,convexHull ℝ (range (fun a:Fin 3=>A i (B i a)))∩
        convexHull ℝ (range (fun a:Fin 3=>A j (B j a)))=
        convexHull ℝ (range (fun a:Fin 3=>A i (B i a))∩range (fun a:Fin 3=>A j (B j a)))) →
   (∀i j (a b:Fin 3),A i (B i a)=A j (B j b) ↔ B i a=B j b) →
   ∃G:C(D,Space),Function.Injective G ∧
      (∀i,∀x:D,x.val∈convexHull ℝ (range (B i))→
        G x∈convexHull ℝ (range (fun a:Fin 3=>A i (B i a)))) ∧
      ∃C:Geometry.SimplicialComplex ℝ Space,C.faces.Finite∧
        (∀s∈C.faces,∃t∈C.faces,t.card=3 ∧ s⊆t)∧C.space=range G

theorem main : H1 → H2 → OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
 intro certificates assemble
 dsimp only [H1] at certificates
 dsimp only [H2] at assemble
 dsimp only [OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2]
 intro P g gi δ dp
 let D:=closedBall (0:ℝ×ℝ) 1
 obtain ⟨u⟩:=OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.private_centeredSquareHomeomorph
 obtain ⟨v⟩:=P.disk
 let ψ:D≃ₜP.region:=u.trans v.symm
 let F:C(D,Space):=g.comp ⟨ψ,ψ.continuous⟩
 have fi:Function.Injective F:=gi.comp ψ.injective
 letI : CompactSpace (↥D):=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
 obtain ⟨η,ηp,control⟩:=Metric.uniformContinuous_iff.mp
   (CompactSpace.uniformContinuous_of_continuous F.continuous) (δ/2) (by linarith)
 obtain ⟨n,B,A,cov,ai,src,tgt,vertex,mesh,close⟩:=
   certificates F fi (δ/2) η (by linarith) ηp
 obtain ⟨G,inj,read,C,cf,pure,eq⟩:=assemble n B A cov ai src tgt vertex
 have qsub (i:Fin n):convexHull ℝ (range (B i))⊆D:=
   fun z zm=>cov.symm.le (mem_iUnion.mpr ⟨i,zm⟩)
 have bv (i:Fin n)(a:Fin 3):B i a∈D:=
   qsub i (subset_convexHull ℝ _ (mem_range_self a))
 have near (x:D):dist (G x) (F x)<δ:=by
   obtain ⟨i,im⟩:=mem_iUnion.mp (cov.le x.property)
   have allv:range (fun a:Fin 3=>A i (B i a))⊆ball (F x) δ:=by
     rintro z ⟨a,rfl⟩
     have diam:range (B i)⊆ball (B i a) η:=by
       rintro z ⟨b,rfl⟩
       exact mesh i b a
     have xb:x.val∈ball (B i a) η:=convexHull_min diam (convex_ball _ _) im
     let y:D:=⟨B i a,bv i a⟩
     have fy:dist (F y) (F x)<δ/2:=by
       rw [dist_comm]; exact control (show dist x y < η from xb)
     have cz:dist (A i (B i a)) (F y)<δ/2:=close i a (bv i a)
     exact (dist_triangle (A i (B i a)) (F y) (F x)).trans_lt (by linarith)
   exact convexHull_min allv (convex_ball _ _) (read i x im)
 let h:C(P.region,Space):=G.comp ⟨ψ.symm,ψ.symm.continuous⟩
 have rr:range h=range G:=by
   change range (G ∘ ψ.symm)=range G
   rw [Set.range_comp,ψ.symm.surjective.range_eq,image_univ]
 refine ⟨h,inj.comp ψ.symm.injective,?_,C,cf,pure,eq.trans rr.symm⟩
 intro x
 have q:=near (ψ.symm x)
 change dist (h x) (g (ψ (ψ.symm x)))<δ at q
 rwa [ψ.apply_symm_apply] at q

end
end OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

