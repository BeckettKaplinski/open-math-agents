import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
/-! Separate closed connected six-center components from the remaining case by constructing an explicit connected-growth list of seven full interior vertices. The new witness follows by extending a nonclosed six-center list at its boundary. Credit: original problem and upstream reduction authors, including damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
def H1 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H:Finset (ℤ×ℤ)) (u:V):Prop:=cellsOf u⊆H
  let Q (u v:V):Prop:=u≠v ∧ 2≤(cellsOf u∩cellsOf v).card
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop:=(∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z→z∉K→(cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop:=∀ f:Fin 6→V,Function.Injective f→(∀ i,F H (f i))→
    (∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧Q (f i) (f j))→C H (Finset.univ.image f)
  ∀ H,IsBenzenoid H→E H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→
    traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0)

def H2 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  let Q (u v:V):Prop := u≠v ∧ 2≤(cellsOf u∩cellsOf v).card
  ∀ H,IsBenzenoid H→7≤H.card→(8≤H.card∨27≤(verts H).card)→
    (∃ u v:V,u≠v ∧ F H u ∧ F H v)→
    (¬∃ u v:V,F H u ∧ F H v ∧ L u v ∧ ∀ w,F H w→w=u∨w=v)→
    (∃ u v:V,F H u∧F H v∧u≠v∧2≤(cellsOf u∩cellsOf v).card)→
    ¬(∀ u v:V,F H u→F H v→L u v→∀ w,F H w→w≠u→w≠v→(cellsOf u∩cellsOf w).card≤1 ∧ (cellsOf v∩cellsOf w).card≤1)→
    ¬(∀ u v w:V,F H u→F H v→F H w→u≠w→L u v→L v w→C H ({u,v,w}:Finset V))→
    ¬(∀ u v w z:V,F H u→F H v→F H w→F H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→C H ({u,v,w,z}:Finset V))→
    ¬E H→(∃ f:Fin 7→V,Function.Injective f ∧ (∀ i,F H (f i)) ∧ ∀ j:Fin 7,0<j.val→∃ i:Fin 7,i.val<j.val∧Q (f i) (f j))→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→(∀ u v,-Real.pi≤θ u v ∧ θ u v≤Real.pi)→traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 H hb hsize hlarge hm hno hAdj hNM h3 h4 hEN θ hs hbd
  unfold H1 at h1
  unfold H2 at h2
  dsimp only at h1 h2
  classical
  let V := ℤ×ℤ×Bool
  let F (H:Finset (ℤ×ℤ)) (u:V):Prop:=cellsOf u⊆H
  let Q (u v:V):Prop:=u≠v ∧ 2≤(cellsOf u∩cellsOf v).card
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop:=(∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z→z∉K→(cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop:=∀ f:Fin 6→V,Function.Injective f→(∀ i,F H (f i))→
    (∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧Q (f i) (f j))→C H (Finset.univ.image f)
  by_cases he:E H
  · exact h1 H hb he θ hs
  · have hw : ∃ f:Fin 7→V,Function.Injective f ∧ (∀ i,F H (f i)) ∧
        ∀ j:Fin 7,0<j.val→∃ i:Fin 7,i.val<j.val∧Q (f i) (f j) := by
      by_contra hn
      apply he
      intro f hf hfull hconn
      refine ⟨?_,?_⟩
      · intro a ha
        obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
        exact hfull i
      · intro a ha z hz hzn
        by_contra hbad
        obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
        have hzrange:z∉Set.range f:=by
          rintro ⟨j,rfl⟩
          exact hzn (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
        have hq:Q (f i) z:=⟨fun e=>hzrange ⟨i,e⟩,by omega⟩
        let g:Fin 7→V:=Fin.snoc f z
        have glast:g (Fin.last 6)=z:=by unfold g;rw [Fin.snoc_last]
        have gcast(j:Fin 6):g j.castSucc=f j:=by unfold g;rw [Fin.snoc_castSucc]
        refine hn ⟨g,Fin.snoc_injective_of_injective hf hzrange,?_,?_⟩
        · intro j
          induction j using Fin.lastCases with
          | last=>
            change F H (g (Fin.last 6))
            rw [glast];exact hz
          | cast j=>simpa [g] using hfull j
        · intro j hj
          induction j using Fin.lastCases with
          | last=>
            refine ⟨i.castSucc,by simpa using i.isLt,?_⟩
            change Q (g i.castSucc) (g (Fin.last 6))
            rw [gcast,glast];exact hq
          | cast j=>
            obtain ⟨k,hk,hkq⟩:=hconn j (by simpa using hj)
            exact ⟨k.castSucc,by simpa using hk,by simpa [g] using hkq⟩
    exact h2 H hb hsize hlarge hm hno hAdj hNM h3 h4 hEN hw θ hs hbd

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
