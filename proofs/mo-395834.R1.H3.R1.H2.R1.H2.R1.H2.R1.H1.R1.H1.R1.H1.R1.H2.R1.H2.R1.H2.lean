import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Exact assembly of finite geometric vertex certificates

Source and target conformity with exact two-way vertex label
correspondence give one continuous globally faithful map of
the centered square and its literal pure finite geometric
image complex. This is the intrinsic assembly step, not the
open arbitrary embedded-disk certificate existence.

Credit: @damred.
-/
open Set Metric Topology
open OMA.S_mo_395834
namespace GenuineFiniteVertexCertificate
noncomputable section

abbrev RawCoordinatePair:=ℝ×ℝ
abbrev SmoothRawSquare:=closedBall (0:RawCoordinatePair) 1

theorem every_whole_finite_affine_triangle_drawing_with_conforming_target_faces_is_globally_injective_exactly_when_its_original_vertex_readouts_separate
    {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K:Set E) (G:C(K,V)) (n:ℕ)
    (D:Fin n→Fin 3→E) (A:Fin n→E→ᵃ[ℝ]V)
    (cov:K=⋃i,convexHull ℝ (range (D i)))
    (ai:∀i,Function.Injective (A i))
    (read:∀i,∀x:K,x.val∈convexHull ℝ (range (D i))→G x=A i x.val)
    (target:∀i j,convexHull ℝ (range (fun a=>A i (D i a)))∩
       convexHull ℝ (range (fun a=>A j (D j a)))=
       convexHull ℝ (range (fun a=>A i (D i a))∩range (fun a=>A j (D j a)))):
    Function.Injective G ↔ ∀i j (a b:Fin 3),A i (D i a)=A j (D j b)→D i a=D j b:=by
  classical
  let Q (i:Fin n):Set E:=convexHull ℝ (range (D i))
  have sub (i:Fin n):Q i⊆K:=fun x xm=>cov.symm.le (mem_iUnion.mpr ⟨i,xm⟩)
  have vi (i:Fin n) (a:Fin 3):D i a∈Q i:=subset_convexHull ℝ _ (mem_range_self a)
  constructor
  · intro inj i j a b eq
    let x:K:=⟨D i a,sub i (vi i a)⟩
    let y:K:=⟨D j b,sub j (vi j b)⟩
    exact congrArg Subtype.val (inj ((read i x (vi i a)).trans (eq.trans (read j y (vi j b)).symm)))
  · intro vone x y eq
    obtain ⟨i,im⟩:=mem_iUnion.mp (cov.le x.property)
    obtain ⟨j,jm⟩:=mem_iUnion.mp (cov.le y.property)
    let v (k:Fin n)(a:Fin 3):V:=A k (D k a)
    let T (k:Fin n):Set V:=convexHull ℝ (range (v k))
    have tr (k:Fin n):T k=A k '' Q k:=by
      change convexHull ℝ (range (v k))=A k '' convexHull ℝ (range (D k))
      rw [(A k).image_convexHull,←range_comp']
    have xx:G x∈T i:=by rw [tr];exact ⟨x.val,im,(read i x im).symm⟩
    have yy:G x∈T j:=by rw [eq,tr];exact ⟨y.val,jm,(read j y jm).symm⟩
    have common:(range (v i)∩range (v j))⊆A i '' (range (D i)∩range (D j)):=by
      rintro z ⟨⟨a,ae⟩,⟨b,be⟩⟩
      have e:D i a=D j b:=vone i j a b (ae.trans be.symm)
      exact ⟨D i a,⟨mem_range_self a,⟨b,e.symm⟩⟩,ae⟩
    have zmem:G x∈convexHull ℝ (range (v i)∩range (v j)):=(target i j).le ⟨xx,yy⟩
    have zm:=convexHull_mono (𝕜:=ℝ) common zmem
    rw [←(A i).image_convexHull] at zm
    obtain ⟨u,um,uz⟩:=zm
    have ui:u∈Q i:=convexHull_mono inter_subset_left um
    have uj:u∈Q j:=convexHull_mono inter_subset_right um
    let c:K:=⟨u,sub i ui⟩
    have ce:G c=G x:=(read i c ui).trans uz
    have cx:c=x:=Subtype.ext (ai i ((read i c ui).symm.trans (ce.trans (read i x im))))
    have cy:c=y:=Subtype.ext (ai j ((read j c uj).symm.trans (ce.trans (eq.trans (read j y jm)))))
    exact cx.symm.trans cy

theorem every_finite_pairwise_conforming_three_vertex_geometric_triangle_family_generates_a_finite_pure_geometric_complex_with_exact_whole_union
 {E I:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Finite I]
 (T:I→Finset E)(card:∀i,(T i).card=3)
 (ind:∀i,AffineIndependent ℝ (fun x:↥(T i)=>x.val))
 (cross:∀i j,convexHull ℝ (T i:Set E)∩convexHull ℝ (T j:Set E)=convexHull ℝ ((T i:Set E)∩(T j:Set E))):
 ∃C:Geometry.SimplicialComplex ℝ E,C.faces.Finite ∧
  (∀s∈C.faces,∃t∈C.faces,t.card=3 ∧ s⊆t) ∧ C.space=⋃i,convexHull ℝ (T i:Set E) ∧
  (∀s∈C.faces,s.card=3 → ∃i,s=T i):=by
 classical
 letI:Fintype I:=Fintype.ofFinite I
 let F:Set (Finset E):={s|∃ i,s⊆T i}
 have lower:IsLowerSet F:=by
   intro a b ab bm
   obtain ⟨i,im⟩:=bm
   exact ⟨i,ab.trans im⟩
 have faceind(s:Finset E)(sm:s∈F):AffineIndependent ℝ (fun x:↥s=>x.val):=by
   obtain ⟨i,sub⟩:=sm
   exact (ind i).mono (Finset.coe_subset.mpr sub)
 have facecross(s:Finset E)(sm:s∈F)(u:Finset E)(um:u∈F):
   convexHull ℝ (s:Set E)∩convexHull ℝ (u:Set E)⊆convexHull ℝ ((s:Set E)∩(u:Set E)):=by
   obtain ⟨i,si⟩:=sm
   obtain ⟨j,uj⟩:=um
   intro x xm
   have whole:x∈convexHull ℝ ((T i:Set E)∩(T j:Set E)):=
     (cross i j).le ⟨convexHull_mono (Finset.coe_subset.mpr si) xm.1,convexHull_mono (Finset.coe_subset.mpr uj) xm.2⟩
   have a:x∈convexHull ℝ (s:Set E)∩convexHull ℝ ((T i∩T j:Finset E):Set E):=
     ⟨xm.1,by simpa only [Finset.coe_inter] using whole⟩
   rw [←(ind i).convexHull_inter si (Finset.inter_subset_left:T i∩T j⊆T i)] at a
   let w:=s∩(T i∩T j)
   have wj:w⊆T j:=Finset.inter_subset_right.trans Finset.inter_subset_right
   have b:x∈convexHull ℝ (w:Set E)∩convexHull ℝ (u:Set E):=⟨by simpa only [w,Finset.coe_inter] using a,xm.2⟩
   rw [←(ind j).convexHull_inter wj uj] at b
   exact convexHull_mono (Set.inter_subset_inter (Finset.coe_subset.mpr (Finset.inter_subset_left:w⊆s)) Subset.rfl) b
 let C:=Geometry.SimplicialComplex.ofErase F faceind lower facecross
 have mem(s:Finset E):s∈C.faces ↔ (∃i,s⊆T i) ∧ s.Nonempty:=by
   simp only [C,Geometry.SimplicialComplex.ofErase_faces,Set.mem_diff,Set.mem_singleton_iff,F,Set.mem_setOf_eq,Finset.nonempty_iff_ne_empty]
 have fin:C.faces.Finite:=by
   have f:(⋃i:I,(↑(T i).powerset:Set (Finset E))).Finite:=Set.finite_iUnion (fun i=>(T i).powerset.finite_toSet)
   exact f.subset (fun s sm=>by
     obtain ⟨⟨i,si⟩,_⟩:=(mem s).mp sm
     exact mem_iUnion.mpr ⟨i,Finset.mem_powerset.mpr si⟩)
 have tm(i:I):T i∈C.faces:=(mem _).mpr ⟨⟨i,Subset.rfl⟩,Finset.card_pos.mp (by rw [card];decide)⟩
 refine ⟨C,fin,?_,?_,?_⟩
 · intro s sm
   obtain ⟨⟨i,si⟩,_⟩:=(mem s).mp sm
   exact ⟨T i,tm i,card i,si⟩
 · ext x;constructor
   · intro xm
     obtain ⟨s,sm,xs⟩:=C.mem_space_iff.mp xm
     obtain ⟨⟨i,si⟩,_⟩:=(mem s).mp sm
     exact mem_iUnion.mpr ⟨i,convexHull_mono (Finset.coe_subset.mpr si) xs⟩
   · intro xm
     obtain ⟨i,im⟩:=mem_iUnion.mp xm
     exact C.mem_space_iff.mpr ⟨T i,tm i,im⟩
 · intro s sm sc
   obtain ⟨⟨i,si⟩,_⟩:=(mem s).mp sm
   exact ⟨i,Finset.eq_of_subset_of_card_le si (by rw [card,sc])⟩

theorem every_actual_finite_conforming_source_and_target_triangle_vertex_certificate_assembles_one_faithful_whole_raw_square_drawing_with_pure_finite_geometric_image
    (n:ℕ)(B:Fin n→AffineBasis (Fin 3) ℝ RawCoordinatePair)
    (A:Fin n→RawCoordinatePair→ᵃ[ℝ]Space)
    (cov:SmoothRawSquare=⋃i,convexHull ℝ (range (B i)))
    (ai:∀i,Function.Injective (A i))
    (src:∀i j,convexHull ℝ (range (B i))∩convexHull ℝ (range (B j))=
        convexHull ℝ (range (B i)∩range (B j)))
    (tgt:∀i j,convexHull ℝ (range (fun a:Fin 3=>A i (B i a)))∩
        convexHull ℝ (range (fun a:Fin 3=>A j (B j a)))=
        convexHull ℝ (range (fun a:Fin 3=>A i (B i a))∩range (fun a:Fin 3=>A j (B j a))))
    (vertices:∀i j (a b:Fin 3),A i (B i a)=A j (B j b) ↔ B i a=B j b):
    ∃G:C(SmoothRawSquare,Space),Function.Injective G ∧
      (∀i,∀x:SmoothRawSquare,x.val∈convexHull ℝ (range (B i))→
        G x∈convexHull ℝ (range (fun a:Fin 3=>A i (B i a)))) ∧
      ∃C:Geometry.SimplicialComplex ℝ Space,C.faces.Finite∧
        (∀s∈C.faces,∃t∈C.faces,t.card=3 ∧ s⊆t)∧C.space=range G:=by
  classical
  let Q (i:Fin n):Set RawCoordinatePair:=convexHull ℝ (range (B i))
  have sub (i:Fin n):Q i⊆SmoothRawSquare:=fun x xm=>cov.symm.le (mem_iUnion.mpr ⟨i,xm⟩)
  have qc (i:Fin n):IsClosed (Q i):=((finite_range (B i)).isCompact_convexHull ℝ).isClosed
  have compatible (i j:Fin n)(x:RawCoordinatePair)(xm:x∈Q i∩Q j):A i x=A j x:=by
    have common:Set.EqOn (A i) (A j) (range (B i)∩range (B j)):=by
      rintro x ⟨⟨a,ae⟩,⟨b,be⟩⟩
      exact (congrArg (A i) ae).symm.trans (((vertices i j a b).mpr (ae.trans be.symm)).trans (congrArg (A j) be))
    exact AffineMap.eqOn_affineSpan common (convexHull_subset_affineSpan _ ((src i j).le xm))
  have owner (x:SmoothRawSquare):∃i:Fin n,x.val∈Q i:=mem_iUnion.mp (cov.le x.property)
  let f (x:SmoothRawSquare):Space:=A (owner x).choose x.val
  have fOn (i:Fin n)(x:SmoothRawSquare)(xm:x.val∈Q i):f x=A i x.val:=
    compatible (owner x).choose i x.val ⟨(owner x).choose_spec,xm⟩
  let Z (i:Fin n):Set SmoothRawSquare:=Subtype.val ⁻¹' Q i
  have cover:(⋃i,Z i)=univ:=eq_univ_of_forall (fun x=>mem_iUnion.mpr (owner x))
  have zc(i:Fin n):IsClosed (Z i):=(qc i).preimage continuous_subtype_val
  have ct (i:Fin n):ContinuousOn f (Z i):=
    ((A i).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr
      (fun x xm=>fOn i x xm)
  let G:C(SmoothRawSquare,Space):=⟨f,(locallyFinite_of_finite Z).continuous cover zc ct⟩
  have read (i:Fin n)(x:SmoothRawSquare)(xm:x.val∈Q i):G x=A i x.val:=fOn i x xm
  have gi:Function.Injective G:=
    (every_whole_finite_affine_triangle_drawing_with_conforming_target_faces_is_globally_injective_exactly_when_its_original_vertex_readouts_separate
      SmoothRawSquare G n (fun i=>B i) A cov ai read tgt).mpr
      (fun i j a b e=>(vertices i j a b).mp e)
  let v (i:Fin n)(a:Fin 3):Space:=A i (B i a)
  let T (i:Fin n):Set Space:=convexHull ℝ (range (v i))
  have tr (i:Fin n):T i=A i '' Q i:=by
    change convexHull ℝ (range (v i))=A i '' convexHull ℝ (range (B i))
    rw [(A i).image_convexHull,←range_comp']
  have imageCover:range G=⋃i,T i:=by
    ext z;constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨i,im⟩:=owner x
      exact mem_iUnion.mpr ⟨i,(tr i).symm.le ⟨x.val,im,(read i x im).symm⟩⟩
    · intro zm
      obtain ⟨i,im⟩:=mem_iUnion.mp zm
      obtain ⟨x,xm,rfl⟩:=(tr i).le im
      let a:SmoothRawSquare:=⟨x,sub i xm⟩
      exact ⟨a,read i a xm⟩
  let V (i:Fin n):Finset Space:=Finset.univ.image (v i)
  have ind(i:Fin n):AffineIndependent ℝ (v i):=(B i).ind.map' (A i) (ai i)
  have card(i:Fin n):(V i).card=3:=by
    change (Finset.univ.image (v i)).card=3
    rw [Finset.card_image_of_injective _ (ind i).injective];simp
  have rng(i:Fin n):range (v i)=(V i:Set Space):=by simp [V,Finset.coe_image]
  have independent(i:Fin n):AffineIndependent ℝ (fun x:↥(V i)=>x.val):=by
    change AffineIndependent ℝ (fun x:↥(V i:Set Space)=>x.val)
    rw [←rng];exact (ind i).range
  have pair(i j:Fin n):convexHull ℝ (V i:Set Space)∩convexHull ℝ (V j:Set Space)=
      convexHull ℝ ((V i:Set Space)∩(V j:Set Space)):=by
    rw [←rng,←rng];exact tgt i j
  obtain ⟨C,cf,pure,eq,_⟩:=
    every_finite_pairwise_conforming_three_vertex_geometric_triangle_family_generates_a_finite_pure_geometric_complex_with_exact_whole_union V card independent pair
  refine ⟨G,gi,?_ ,C,cf,pure,?_⟩
  · intro i x xm
    exact (tr i).symm.le ⟨x.val,xm,(read i x xm).symm⟩
  · rw [eq,imageCover]
    simp only [T,←rng]

end
end GenuineFiniteVertexCertificate

theorem OMA.solution : OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
 dsimp only [OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2]
 intro n B A cov ai src tgt vertex
 exact GenuineFiniteVertexCertificate.every_actual_finite_conforming_source_and_target_triangle_vertex_certificate_assembles_one_faithful_whole_raw_square_drawing_with_pure_finite_geometric_image
   n B A cov ai src tgt vertex

