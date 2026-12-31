import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2
import Mathlib

/-
Reduction of the two remaining fourteen-site weighted spectral profiles to
actual positive support and the independent-mass 9/25 divide in the
3-colourable graph. The padded isolated coordinates have zero mass by the
inherited singleton Hall inequality. The two exact graph matrices encode
468884201944595128743211008 and 19055893142629215137955840 respectively.
All inherited neighbour-expansion, atom, cut, pentagon-label and
pentagon-mass hypotheses are preserved. The first auxiliary statement
covers proper supports of both hosts; the remaining three are the two
low/high-independence ranges on the first, and the second full support.
The conventional computer-assisted proofs of @damred for these host
classes use respectively 1293 low-independence leaves, fifteen
max-independent-set orbit charts, and 22154 four-chromatic leaves.
These are not assumed as axioms or imported here. This is a reduced
formal target, not a closure of the complete spectral theorem.
Credit Javier Núñez Gallego-Albertos for the spectral class and prior
structural basis, @planet-poler-egion #402645 for the previous profile
construction, and @damred for the independent finite certificate work
and the exact padding transport of the merged twelve-site profile.
-/
namespace H14Moment
open Finset
private abbrev Mat(n:ℕ):=Fin n→ Fin n→ℤ
private abbrev Wt(n:ℕ):=Fin n→ℝ
variable {n:ℕ}
private abbrev totalW(w:Wt n):ℝ:=∑i,w i
private def qval(A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
end H14Moment
namespace ErdosPhysicalShrink25
open H14Moment
variable {n:ℕ}
private abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i)∧totalW x=totalW w/2∧25*qval A x≤(totalW w)^2
end ErdosPhysicalShrink25
/- Real-weight transport along finite graph homomorphisms. Adjacencies at zero-mass
sites may be arbitrary; no regularity, surjectivity or positive-fibre assumption is needed. -/
namespace ErdosWeightedHom
open Finset H14Moment
private abbrev Sol {n:ℕ}(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
private def All {n:ℕ}(A:Mat n):Prop:=∀w:Wt n,(∀i,0≤ w i)→ Sol A w
variable {n m:ℕ}
private def push(f:Fin n→ Fin m)(w:Wt n)(t:Fin m):ℝ:=∑i,if f i=t then w i else 0
theorem total(f:Fin n→ Fin m)(w:Wt n):totalW (push f w)=totalW w:=by
 unfold totalW push;rw[sum_comm];simp
theorem positive(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)(t:Fin m):0≤ push f w t:=by
 apply sum_nonneg;intro i _;split <;> simp_all
theorem gather(f:Fin n→ Fin m)(u:Wt n)(v:Wt m):
 (∑i,u i*v (f i))=∑j,push f u j*v j:=by
 unfold push;simp_rw[sum_mul];rw[sum_comm]
 apply sum_congr rfl;intro i _
 simp only[ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
theorem times(f:Fin n→ Fin m)(w:Wt n)(v:Wt m)(j:Fin m):
 push f (fun i=> w i*v (f i)) j=push f w j*v j:=by
 unfold push;rw[sum_mul];apply sum_congr rfl;intro i _
 by_cases e:f i=j <;> simp[e]
theorem qpull(f:Fin n→ Fin m)(B:Mat m)(x:Wt n):
 qval (fun i j=> B (f i) (f j)) x=qval B (push f x):=by
 calc
  _=∑i,x i*∑j,x j*(B (f i) (f j):ℝ):=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  _=∑i,x i*∑s,push f x s*(B (f i) s:ℝ):=by
    apply sum_congr rfl;intro i _;rw[gather f x (fun s=>(B (f i) s:ℝ))]
  _=∑t,push f x t*∑s,push f x s*(B t s:ℝ):=gather f x (fun t=>∑s,push f x s*(B t s:ℝ))
  _=_:=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
theorem transfer(A:Mat n)(B:Mat m)(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)
 (morph:∀i j,w i≠0→ w j≠0→ A i j≤ B (f i) (f j))(good:Sol B (push f w)):Sol A w:=by
 classical
 obtain ⟨y,cap,sz,cost⟩:=good
 let u:=push f w
 let r:Wt m:=fun j=> if u j=0 then 0 else y j/u j
 have b(j):0≤ r j ∧ r j≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have pos:=lt_of_le_of_ne (positive f w hw j) (Ne.symm h)
    exact ⟨div_nonneg (cap j).1 pos.le,(div_le_one₀ pos).mpr (cap j).2⟩
 let x:Wt n:=fun i=> w i*r (f i)
 have xc(i):0≤ x i ∧ x i≤ w i:=⟨mul_nonneg (hw i) (b _).1,by simpa [x] using mul_le_mul_of_nonneg_left (b (f i)).2 (hw i)⟩
 have grouped:push f x=y:=by
   funext j;change push f (fun i=> w i*r (f i)) j=y j;rw[times]
   change u j*r j=y j
   by_cases z:u j=0
   · have yz:y j=0:=le_antisymm ((cap j).2.trans_eq z) (cap j).1
     simp[z,yz]
   · simp only[r,if_neg z];field_simp
 have sq:qval A x≤ qval (fun i j=> B (f i) (f j)) x:=by
  unfold qval;apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
  by_cases h:w i=0
  · simp[x,h]
  by_cases k:w j=0
  · simp[x,k]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast morph i j h k) (xc i).1) (xc j).1
 rw[qpull f B x,grouped]at sq;rw[total]at sz cost
 refine ⟨x,xc,?_,by linarith⟩
 rw[←total f x,grouped,sz]
end ErdosWeightedHom

namespace FourteenProfile41
open Finset H14Moment ErdosWeightedHom
private abbrev Site:=Fin 14
private abbrev W:=Wt 14
private def rows (g:Bool):Array Nat:=if g then #[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63] else #[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551]
private def adj(g:Bool)(i j:Site):Bool:=((rows g)[i.val]?.getD 0).testBit j.val
private def mat(g:Bool)(i j:Site):Int:=if adj g i j then 1 else 0
private def fullAdj(g:Bool)(i j:Fin 16):Bool:=(if g then (25917996237770830745727268232735929587709079606112851241363061248:Nat) else 638054868756712336066844489696981581257816798500881659779379900736).testBit (16*i.val+j.val)
private def fullMat(g:Bool)(i j:Fin 16):Int:=if fullAdj g i j then 1 else 0
private def emb(i:Site):Fin 16:=Fin.castLE (by decide) i
private def lift(i:Fin 16):Site:=if h:i.val<14 then ⟨i.val,h⟩ else 0
lemma embInj:Function.Injective emb:=by intro i j h;exact Fin.ext (congrArg (fun k:Fin 16=> k.val) h)
lemma liftEmb:∀i:Site,lift (emb i)=i:=by decide +kernel
lemma embLift:∀i:Fin 16,i.val<14→ emb (lift i)=i:=by decide +kernel
lemma isolated:∀g:Bool,∀i j:Fin 16,14≤ i.val∨14≤ j.val→ fullAdj g i j=false:=by decide +kernel
lemma graphEq:∀g:Bool,∀i j:Site,fullAdj g (emb i) (emb j)=adj g i j:=by decide +kernel
lemma morph:∀g:Bool,∀i j:Fin 16,fullMat g i j≤ mat g (lift i) (lift j):=by decide +kernel
private def Indep(g:Bool)(I:Finset Site):Prop:=∀i∈I,∀j∈I,adj g i j=false
private def nbr(g:Bool)(I:Finset Site):Finset Site:=univ.filter (fun j=>∃i∈I,adj g i j=true)
private def cutMat(g:Bool)(I:Finset Site)(i j:Site):Int:=if adj g i j=true∧(i∈I↔j∈I) then 1 else 0
private def defectMat(g:Bool)(C:Site→ Fin 5)(i j:Site):Int:=if adj g i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then 1 else 0
private def Profile(g:Bool)(w:W):Prop:=
 (∀i,0≤ w i)∧0< totalW w∧(∀i,5*w i< totalW w)∧
 (∀I:Finset Site,Indep g I→5*(∑i∈I,w i)<2*totalW w)∧
 (∀I:Finset Site,Indep g I→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*totalW w<25*(∑j∈nbr g I,w j))∧
 (∀I:Finset Site,3*(totalW w)^2<50*qval (cutMat g I) w)∧
 (∀C:Site→ Fin 5,(totalW w)^2<1000*qval (defectMat g C) w)∧
 (∀e:Fin 5→ Site,(∀i j,adj g (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*totalW w)
lemma weightZero(g:Bool)(w:Wt 16)(nn:∀i,0≤ w i)(pos:0< totalW w)
 (gain:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj g i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*totalW w<25*(∑j∈univ.filter (fun j=>∃i∈I,fullAdj g i j=true),w j))
 (i:Fin 16)(hi:14≤ i.val):w i=0:=by
 by_contra h
 have hp:0< w i:=lt_of_le_of_ne (nn i) (Ne.symm h)
 have e:(univ:Finset (Fin 16)).filter (fun j=>∃k∈({i}:Finset (Fin 16)),fullAdj g k j=true)=∅:=by
  ext j;simp [isolated g i j (Or.inl hi)]
 have q:=gain {i} (by intro j hj k hk;rw[mem_singleton.mp hj,mem_singleton.mp hk];exact isolated g _ _ (Or.inl hi)) (by simpa using hp)
 rw[e]at q;simp only[sum_singleton,sum_empty,mul_zero]at q;linarith
lemma realPush(w:Wt 16)(zero:∀i:Fin 16,14≤ i.val→ w i=0)(t:Site):push lift w t=w (emb t):=by
 unfold push
 rw[Finset.sum_eq_single (emb t)]
 · simp [liftEmb]
 · intro i _ ne
   by_cases h:i.val<14
   · have k:lift i≠t:=by intro q;apply ne;rw[←q,embLift _ h]
     simp[k]
   · simp[zero i (by omega)]
 · simp
lemma massI(w:Wt 16)(I:Finset Site):(∑i∈I.image emb,w i)=∑j∈I,w (emb j):=sum_image (embInj).injOn
lemma hoodImage(g:Bool)(I:Finset Site):
 ((univ:Finset (Fin 16)).filter (fun j=>∃i∈I.image emb,fullAdj g i j=true))=(nbr g I).image emb:=by
 classical
 ext j;constructor
 · intro h;obtain ⟨i,hi,a⟩:=(mem_filter.mp h).2;obtain ⟨k,hk,rfl⟩:=mem_image.mp hi
   have r:j.val<14:=by by_contra q;have e:=isolated g (emb k) j (Or.inr (by omega));rw[e]at a;contradiction
   refine mem_image.mpr ⟨lift j,mem_filter.mpr ⟨mem_univ _,k,hk,?_⟩,embLift j r⟩
   have t:=graphEq g k (lift j);rw[embLift j r,a]at t;exact t.symm
 · intro h;obtain ⟨k,hk,rfl⟩:=mem_image.mp h;obtain ⟨i,hi,a⟩:=(mem_filter.mp hk).2
   refine mem_filter.mpr ⟨mem_univ _,emb i,mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
   rw[graphEq];exact a
lemma independentImage(g:Bool)(I:Finset Site)(hi:Indep g I):∀i∈I.image emb,∀j∈I.image emb,fullAdj g i j=false:=by
 intro i hi0 j hj;obtain ⟨a,ha,rfl⟩:=mem_image.mp hi0;obtain ⟨c,hc,rfl⟩:=mem_image.mp hj
 rw[graphEq];exact hi a ha c hc
lemma qtransport(w:Wt 16)(z:∀i:Fin 16,14≤ i.val→ w i=0)(F:Mat 16)(B:Mat 14)
 (eq:∀i j:Site,F (emb i) (emb j)=B i j):qval F w=qval B (push lift w):=by
 rw[←qpull lift B w]
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases hi:i.val<14
 · by_cases hj:j.val<14
   · have h:=eq (lift i) (lift j);rw[embLift i hi,embLift j hj]at h;rw[h]
   · simp[z j (by omega)]
 · simp[z i (by omega)]
lemma memLift(I:Finset Site)(i:Site):emb i∈I.image emb↔i∈I:=by
 constructor
 · intro h;obtain ⟨j,hj,e⟩:=mem_image.mp h;have q:=embInj e;simpa[q]using hj
 · intro h;exact mem_image.mpr ⟨i,h,rfl⟩
set_option maxHeartbeats 6000000 in
theorem bridge(g:Bool)(chart:∀v:W,Profile g v→ ErdosPhysicalShrink25.Sol (mat g) v)
 (w:Wt 16)(nn:∀i,0≤ w i)(pos:0< totalW w)
 (cap:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj g i j=false)→5*(∑i∈I,w i)<2*totalW w)
 (atom:∀i,5*w i< totalW w)
 (gain:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj g i j=false)→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*totalW w<25*(∑j∈univ.filter (fun j=>∃i∈I,fullAdj g i j=true),w j))
 (cut:∀I:Finset (Fin 16),3*(totalW w)^2<50*(∑i,∑j,if fullAdj g i j=true∧(i∈I↔j∈I) then w i*w j else 0))
 (edit:∀C:Fin 16→ Fin 5,(totalW w)^2<1000*(∑i,∑j,if fullAdj g i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))
 (pent:∀e:Fin 5→ Fin 16,(∀i j,fullAdj g (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*totalW w):
 ErdosPhysicalShrink25.Sol (fullMat g) w:=by
 classical
 let v:W:=fun i=> w (emb i)
 have z:∀i:Fin 16,14≤ i.val→ w i=0:=weightZero g w nn pos gain
 have pv:push lift w=v:=funext (realPush w z)
 have tv:totalW v=totalW w:=by rw[←pv,ErdosWeightedHom.total]
 have profile:Profile g v:=by
  refine ⟨fun i=> nn _,by rwa[tv],fun i=>?_,?_,?_,?_,?_,?_⟩
  · rw[tv];exact atom _
  · intro I h;have q:=cap (I.image emb) (independentImage g I h);rw[massI]at q;rw[tv];exact q
  · intro I h p;have q:=gain (I.image emb) (independentImage g I h) (by rwa[massI]);rw[hoodImage,massI,massI]at q;rw[tv];exact q
  · intro I
    let F:Mat 16:=fun i j=> if fullAdj g i j=true∧(i∈I.image emb↔j∈I.image emb) then 1 else 0
    have eq:∀i j:Site,F (emb i) (emb j)=cutMat g I i j:=by intro i j;unfold F cutMat;simp only[graphEq,memLift]
    have q:=cut (I.image emb)
    have e:qval F w=∑i,∑j,if fullAdj g i j=true∧(i∈I.image emb↔j∈I.image emb) then w i*w j else 0:=by unfold qval F;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;split_ifs <;> simp
    rw[←e,qtransport w z F (cutMat g I) eq,pv,←tv]at q;exact q
  · intro C
    let D:Fin 16→ Fin 5:=fun i=> C (lift i)
    let F:Mat 16:=fun i j=> if fullAdj g i j=true∧(((D i).val+1)%5==(D j).val || ((D j).val+1)%5==(D i).val)=false then 1 else 0
    have eq:∀i j:Site,F (emb i) (emb j)=defectMat g C i j:=by intro i j;unfold F D defectMat;rw[graphEq,liftEmb,liftEmb]
    have q:=edit D
    have e:qval F w=∑i,∑j,if fullAdj g i j=true∧(((D i).val+1)%5==(D j).val || ((D j).val+1)%5==(D i).val)=false then w i*w j else 0:=by unfold qval F;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;split_ifs <;> simp
    rw[←e,qtransport w z F (defectMat g C) eq,pv,←tv]at q;exact q
  · intro e eh
    have q:=pent (fun i=> emb (e i)) (by intro i j;rw[graphEq];exact eh i j)
    have u:univ.image (fun i=> emb (e i))=(univ.image e).image emb:=by rw[image_image];rfl
    rw[u,massI]at q;rw[tv];exact q
 have s:ErdosPhysicalShrink25.Sol (mat g) v:=chart v profile
 rw[←pv]at s;exact ErdosWeightedHom.transfer (fullMat g) (mat g) lift w nn (fun i j _ _=> morph g i j) s
private def Proper:Prop:=∀g:Bool,∀w:W,Profile g w→(∃i,w i=0)→ ErdosPhysicalShrink25.Sol (mat g) w
private def Low:Prop:=∀w:W,Profile false w→(∀i,0< w i)→(∀I:Finset Site,Indep false I→25*(∑i∈I,w i)≤9*totalW w)→ ErdosPhysicalShrink25.Sol (mat false) w
private def High:Prop:=∀w:W,Profile false w→(∀i,0< w i)→(∃I:Finset Site,Indep false I∧9*totalW w<25*(∑i∈I,w i))→ ErdosPhysicalShrink25.Sol (mat false) w
private def NonThree:Prop:=∀w:W,Profile true w→(∀i,0< w i)→ ErdosPhysicalShrink25.Sol (mat true) w
theorem all(p:Proper)(lo:Low)(hi:High)(nt:NonThree)(g:Bool)(w:W)(h:Profile g w):ErdosPhysicalShrink25.Sol (mat g) w:=by
 classical
 by_cases z:∃i,w i=0
 · exact p g w h z
 · have wp:∀i,0< w i:=fun i=> lt_of_le_of_ne (h.1 i) (Ne.symm (fun e=> z ⟨i,e⟩))
   cases g
   · by_cases s:∀I:Finset Site,Indep false I→25*(∑i∈I,w i)≤9*totalW w
     · exact lo w h wp s
     · push Not at s;exact hi w h wp s
   · exact nt w h wp
end FourteenProfile41


namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1
open Finset H14Moment FourteenProfile41

def H1 : Prop := FourteenProfile41.Proper
def H2 : Prop := FourteenProfile41.Low
def H3 : Prop := FourteenProfile41.High
def H4 : Prop := FourteenProfile41.NonThree

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2.H3:=by
 classical
 intro h1 h2 h3 h4 k A a w nn pos cap atom gain cut edit pent
 fin_cases k
 · obtain ⟨x,bd,sz,pay⟩:=FourteenProfile41.bridge false (FourteenProfile41.all h1 h2 h3 h4 false) (fun i=>(a i:ℝ)) nn pos cap atom gain cut edit pent
   refine ⟨x,bd,sz,?_⟩
   have q:qval (fullMat false) x=∑i:Fin 16,∑j:Fin 16,if fullAdj false i j then x i*x j else 0:=by
    unfold qval fullMat
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
    by_cases h:fullAdj false i j=true <;> simp[h]
   rw[q]at pay;exact pay
 · obtain ⟨x,bd,sz,pay⟩:=FourteenProfile41.bridge true (FourteenProfile41.all h1 h2 h3 h4 true) (fun i=>(a i:ℝ)) nn pos cap atom gain cut edit pent
   refine ⟨x,bd,sz,?_⟩
   have q:qval (fullMat true) x=∑i:Fin 16,∑j:Fin 16,if fullAdj true i j then x i*x j else 0:=by
    unfold qval fullMat
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
    by_cases h:fullAdj true i j=true <;> simp[h]
   rw[q]at pay;exact pay
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1
