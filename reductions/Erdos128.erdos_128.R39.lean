import FormalConjectures.ErdosProblems.«128»
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
/-!
# Complementary stable shores and the tripartite m/6 bound

For any finite simple graph, partition the vertices into two independent
sets A,B and an arbitrary remainder D. Let M count the edges meeting D,
counting an internal edge once. Some actual floor-half S has 4e(S) ≤ M.
Unless a shore already contains a floor-half, the strengthened conclusion
is 4|D|² e(S) ≤ (|D|² − (|A|−|B|)²) M. The fractional result is proved for
arbitrary nonnegative real or rational capacities, not only uniform weights.
Fill A with fraction p of D and B with fraction q of D, p+q=1. Averaging
with weights q,p costs pq M. Lossless fixed-size rounding gives S for both
parities without assuming triangle-freeness.

In particular every properly three-colourable graph has a floor-half
spanning at most m/6 of its m edges: omit each stable colour in turn and
add the three incidence bounds (each edge counted twice). Thus m ≤ 3n²/25
suffices for the stated sparse half. More generally M ≤ 2n²/25 suffices
without any chromatic hypothesis. H1 is the remaining dense tripartite
case without low-incidence shores; H2 is the higher-chromatic residual.

Credit Christian Reiher, K4-free graphs have sparse halves (arXiv:2108.07297,
Lemma 3.1), for the complementary independent-shore averaging argument.
Credit @damred for this Lean implementation, the variable-edge-count and
unbalanced weighted formulations, and the reductions. Rounding adapts
earlier merged @bigdegenenergy and @damred work (#260573). Compare the
differently constrained three-colour reduction #321468 and its main
ancestor #299722. No priority claim or unrestricted proof is asserted.
-/

namespace OMA.R_Erdos128_erdos_128_R39

/- # Complementary fillings for two independent shores
An exact deterministic weighted statement, valid for *any* simple graph
and arbitrary nonnegative capacities. The two opposite policies are
averaged with the other's fill fraction. -/
namespace ComplementaryShore32
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V F : Type} [Fintype V] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
private abbrev W (V F:Type):=V→ F
private def total (x:W V F):F:=∑i,x i
private def part (w:W V F)(S:Finset V)(i:V):F:=if i∈S then w i else 0
private def form (G:SimpleGraph V)(x y:W V F):F:=∑i,∑j,if G.Adj i j then x i*y j else 0
private def E (G:SimpleGraph V)(x:W V F):F:=form G x x/2
private def mass (w:W V F)(S:Finset V):F:=∑i∈S,w i
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem partMass (w:W V F)(S:Finset V):total (part w S)=mass w S:=by
  classical
  unfold total part mass;rw[←Finset.sum_filter];simp
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem plus (G:SimpleGraph V)(x y z:W V F):
    form G (fun i=>x i+y i) z=form G x z+form G y z:=by
  unfold form;rw[←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _
  rw[←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro j _
  by_cases a:G.Adj i j <;> simp[a,add_mul]
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem scale (G:SimpleGraph V)(p:F)(x y:W V F):
    form G (fun i=>p*x i) y=p*form G x y:=by
  unfold form;rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
  by_cases a:G.Adj i j <;> simp[a,mul_assoc]
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem flip (G:SimpleGraph V)(x y:W V F):form G x y=form G y x:=by
  unfold form;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  by_cases a:G.Adj i j
  · simp [a,a.symm,mul_comm]
  · have ne:¬G.Adj j i:=fun h=>a h.symm
    simp[a,ne]
theorem nonneg (G:SimpleGraph V){x y:W V F}(hx:∀i,0≤ x i)(hy:∀i,0≤ y i):
    0≤ form G x y:=by
  unfold form;exact sum_nonneg (fun i _=>sum_nonneg (fun j _=>by split_ifs;exact mul_nonneg (hx i) (hy j);rfl))
omit [Fintype V] [IsStrictOrderedRing F] in
theorem partNN (w:W V F)(wn:∀i,0≤ w i)(S:Finset V)(i:V):0≤ part w S i:=by
  classical
  by_cases h:i∈S <;> simp[part,h,wn]
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem stableForm (G:SimpleGraph V)(w:W V F)(S:Finset V)
    (st:∀i∈S,∀j∈S,¬G.Adj i j):form G (part w S) (part w S)=0:=by
  classical
  unfold form;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
  by_cases a:G.Adj i j
  · by_cases hi:i∈S
    · have hj:j∉S:=fun hj=>st i hi j hj a;simp[part,a,hj]
    · simp[part,a,hi]
  · simp[a]
private def take (w:W V F)(S D:Finset V)(p:F)(i:V):F:=part w S i+p*part w D i
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem takeTotal (w:W V F)(S D:Finset V)(p:F):
    total (take w S D p)=mass w S+p*mass w D:=by
  unfold total take;rw[sum_add_distrib,←mul_sum]
  exact congrArg₂ (·+·) (partMass w S) (congrArg (p*·) (partMass w D))
omit [Fintype V] in
theorem takeBox (w:W V F)(wn:∀i,0≤ w i)(S D:Finset V)(sd:Disjoint S D)(p:F)
    (pp:0≤ p)(pq:p≤1)(i:V):0≤ take w S D p i ∧ take w S D p i≤ w i:=by
  classical
  by_cases si:i∈S
  · have di:i∉D:=Finset.disjoint_left.mp sd si;simp[take,part,si,di,wn]
  · by_cases di:i∈D
    · simpa only[take,part,if_neg si,if_pos di,zero_add] using
        And.intro (mul_nonneg pp (wn i)) (mul_le_of_le_one_left (wn i) pq)
    · simp[take,part,si,di,wn]
theorem takeE (G:SimpleGraph V)(w:W V F)(S D:Finset V)(p:F)
    (st:∀i∈S,∀j∈S,¬G.Adj i j):
    E G (take w S D p)=p*form G (part w S) (part w D)+p^2*E G (part w D):=by
  let x:=part w S
  let y:=part w D
  have xx:form G x x=0:=stableForm G w S st
  change form G (fun i=>x i+p*y i) (fun i=>x i+p*y i)/2=_
  rw[plus,flip G x,plus,scale,flip G y x,xx,zero_add,scale,flip G y,plus,scale]
  change _=p*form G x y+p^2*(form G y y/2)
  ring
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem massPartition (w:W V F)(A B D:Finset V)(ab:Disjoint A B)(ad:Disjoint A D)
    (bd:Disjoint B D)(cover:A∪B∪D=univ):
    mass w A+mass w B+mass w D=total w:=by
  classical
  unfold mass total;rw[←sum_union ab,←sum_union (Finset.disjoint_union_left.mpr ⟨ad,bd⟩),cover]
end
end ComplementaryShore32

/- # Exact two-shore certificate at arbitrary capacity
Write a,b,d for the two independent shore masses and the outside mass,
and M for the weight of all edges incident to the outside, counting
inside edges once. The two complementary trials have a winner with
energy ≤ (T/2-a)(T/2-b) M/d² ≤ M/4. The stronger expression detects
unequal shores. The upper bound does not require the graph triangle-free. -/
namespace ComplementaryShore32
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V F:Type} [Fintype V] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
private def incident (G:SimpleGraph V)(w:W V F)(A B D:Finset V):F:=
  form G (part w A) (part w D)+form G (part w B) (part w D)+E G (part w D)
theorem incidentNN (G:SimpleGraph V)(w:W V F)(nn:∀i,0≤ w i)(A B D:Finset V):
    0≤ incident G w A B D:=by
  unfold incident E
  have nA:=partNN w nn A
  have nB:=partNN w nn B
  have nD:=partNN w nn D
  exact add_nonneg (add_nonneg (nonneg G nA nD) (nonneg G nB nD)) (div_nonneg (nonneg G nD nD) (by norm_num))
theorem prob {a b d T:F}(total:a+b+d=T)(leA:a≤ T/2)(leB:b≤ T/2)(pos:0< d):
    let p:=(T/2-a)/d
    let q:=(T/2-b)/d
    0≤ p ∧ p≤1 ∧ 0≤ q ∧ q≤1 ∧ p+q=1 ∧ a+p*d=T/2 ∧ b+q*d=T/2 ∧
       d^2*(4*p*q)=d^2-(a-b)^2:=by
  dsimp only
  have one: (T/2-a)/d+(T/2-b)/d=1:=by rw[←add_div,div_eq_one_iff_eq pos.ne'];linarith
  have pl:=div_nonneg (sub_nonneg.mpr leA) pos.le
  have ql:=div_nonneg (sub_nonneg.mpr leB) pos.le
  refine ⟨pl,by linarith,ql,by linarith,one,?_,?_,?_⟩
  · rw[div_mul_cancel₀ _ pos.ne'];ring
  · rw[div_mul_cancel₀ _ pos.ne'];ring
  · field_simp [pos.ne'];rw[←total];ring
theorem curve (G:SimpleGraph V)(w:W V F)(nn:∀i,0≤ w i)(A B D:Finset V)
    (ab:Disjoint A B)(ad:Disjoint A D)(bd:Disjoint B D)(cover:A∪B∪D=univ)
    (stA:∀i∈A,∀j∈A,¬G.Adj i j)(stB:∀i∈B,∀j∈B,¬G.Adj i j)
    (leA:mass w A≤ total w/2)(leB:mass w B≤ total w/2)(pos:0< mass w D):
    ∃f:W V F,(∀i,0≤ f i∧f i≤ w i) ∧ total f=total w/2 ∧
      4*E G f≤ incident G w A B D ∧
      4*(mass w D)^2*E G f≤((mass w D)^2-(mass w A-mass w B)^2)*incident G w A B D:=by
  classical
  let a:=mass w A;let b:=mass w B;let d:=mass w D;let T:=total w
  let p:=(T/2-a)/d;let q:=(T/2-b)/d
  let X:=form G (part w A) (part w D);let Y:=form G (part w B) (part w D)
  let Z:=E G (part w D);let M:=incident G w A B D
  have mg:M=X+Y+Z:=rfl
  have mp:0≤ M:=incidentNN G w nn A B D
  obtain ⟨pl,pu,ql,qu,one,sa,sb,shape⟩:=prob (massPartition w A B D ab ad bd cover) leA leB pos
  change p+q=1 at one
  change a+p*d=T/2 at sa
  change b+q*d=T/2 at sb
  change d^2*(4*p*q)=d^2-(a-b)^2 at shape
  let A':=take w A D p;let B':=take w B D q
  have ea:E G A'=p*X+p^2*Z:=takeE G w A D p stA
  have eb:E G B'=q*Y+q^2*Z:=takeE G w B D q stB
  have balance:q*E G A'+p*E G B'=p*q*M:=by
    rw[ea,eb,mg]
    have o: q*p^2*Z+p*q^2*Z = p*q*Z:=by calc
      _ = p*q*Z*(p+q):=by ring
      _ = _:=by rw[one,mul_one]
    nlinarith only[o]
  have pq:4*(p*q)≤1:=by nlinarith only[sq_nonneg (p-q),congrArg (fun x:F=>x^2) one]
  have finish (x:F)(h:x≤ p*q*M):4*x≤ M ∧ 4*d^2*x≤(d^2-(a-b)^2)*M:=by
    have u:=mul_le_mul_of_nonneg_right pq mp
    have v:=mul_le_mul_of_nonneg_left h (sq_nonneg d)
    refine ⟨by linarith,?_⟩
    rw[←shape];nlinarith only[v]
  by_cases h:E G A'≤ E G B'
  · have h':E G A'≤ p*q*M:=by
      have l:=mul_le_mul_of_nonneg_left h pl
      have eq:(p+q)*E G A'=E G A':=by rw[one,one_mul]
      nlinarith only[l,eq,balance]
    exact ⟨A',takeBox w nn A D ad p pl pu,by rw[takeTotal];exact sa,finish _ h'⟩
  · have h':E G B'≤ p*q*M:=by
      have l:=mul_le_mul_of_nonneg_left (le_of_not_ge h) ql
      have eq:(p+q)*E G B'=E G B':=by rw[one,one_mul]
      nlinarith only[l,eq,balance]
    exact ⟨B',takeBox w nn B D bd q ql qu,by rw[takeTotal];exact sb,finish _ h'⟩
end
end ComplementaryShore32

/- # Finite weighted mass and ordered adjacency forms for a bipartite core. -/
namespace ShoreForm31
open Finset
open scoped Classical
noncomputable section
variable {V:Type}
private abbrev W (V:Type):=V→ℚ
private def mass(w:W V)(S:Finset V):ℚ:=∑x∈S,w x
private def on(w:W V)(S:Finset V)(x:V):ℚ:=if x∈S then w x else 0
private def N(R:V→ V→ Prop)(S:Finset V)(v:V):Finset V:=S.filter (R v)
private def d(w:W V)(R:V→ V→ Prop)(S:Finset V)(v:V):ℚ:=mass w (N R S v)
private def cross(w:W V)(R:V→ V→ Prop)(S T:Finset V):ℚ:=∑x∈S,w x*d w R T x
private def massU [Fintype V](w:W V):ℚ:=∑x,w x
private def F [Fintype V](R:V→ V→ Prop)(f g:W V):ℚ:=∑x,∑y,if R x y then f x*g y else 0
lemma nn (w:W V)(s:Finset V)(wn:∀i,0≤ w i):0≤ mass w s:=Finset.sum_nonneg fun i _=>wn i
lemma mono (w:W V)(wn:∀i,0≤ w i){s t:Finset V}(h:s⊆t):mass w s≤ mass w t:=Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _=>wn i)
lemma partition (w:W V){s t:Finset V}(h:s⊆t):mass w s+mass w (t\s)=mass w t:=by
  unfold mass;rw[add_comm,Finset.sum_sdiff h]
lemma split (w:W V)(s t:Finset V):mass w (s∩t)+mass w (s\t)=mass w s:=by
  have h:=partition w (Finset.inter_subset_left : s∩t⊆s)
  have q:s\(s∩t)=s\t:=by ext x;simp only[mem_sdiff,mem_inter];tauto
  rwa[q] at h
lemma massUnion (w:W V){s t:Finset V}(h:Disjoint s t):mass w (s∪t)=mass w s+mass w t:=Finset.sum_union h
lemma meanOn [Fintype V](w:W V)(s:Finset V):massU (on w s)=mass w s:=by
  unfold massU on mass;rw[←Finset.sum_filter];simp
lemma dnon (w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i)(s:Finset V)(v:V):0≤ d w R s v:=nn _ _ wn
lemma dbound (w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i)(s:Finset V)(v:V):d w R s v≤ mass w s:=mono _ wn (Finset.filter_subset _ _)
lemma dsub(w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i){s t:Finset V}(h:s⊆t)(v:V):d w R s v≤ d w R t v:=mono _ wn (fun _ hi=>mem_filter.mpr ⟨h (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
lemma cum (w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i){a b s t:Finset V}(ab:a⊆b)(st:s⊆t):cross w R a s≤ cross w R b t:=by
  unfold cross
  calc
   _≤∑x∈a,w x*d w R t x:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (dsub _ _ wn st i) (wn i)
   _≤_:=Finset.sum_le_sum_of_subset_of_nonneg ab (fun i _ _=>mul_nonneg (wn i) (dnon _ _ wn _ _))
lemma non (w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i)(s t:Finset V):0≤ cross w R s t:=Finset.sum_nonneg fun i _=>mul_nonneg (wn i) (dnon _ _ wn _ _)
lemma emptyCross (w:W V)(R:V→ V→ Prop)(s t:Finset V)(e:∀x∈s,∀y∈t,¬R x y):cross w R s t=0:=by
  apply Finset.sum_eq_zero;intro x hx
  have h : N R t x=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun z hz=>e x hx z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
  simp[d,h,mass]
lemma complement (w:W V)(R:V→ V→ Prop)(s t:Finset V):cross w R s t+cross w (fun x y=>¬R x y) s t=mass w s*mass w t:=by
  unfold cross mass;rw[←Finset.sum_add_distrib,Finset.sum_mul];apply Finset.sum_congr rfl;intro x _
  rw[←mul_add];congr 1
  have di:Disjoint (N R t x) (N (fun u v=>¬R u v) t x):=by
    apply Finset.disjoint_left.mpr;intro z a b;simp only[N,mem_filter] at a b;exact b.2 a.2
  have co: N R t x∪N (fun u v=>¬R u v) t x=t:=by ext z;simp only[N,mem_union,mem_filter];by_cases e:R x z <;> simp[e]
  have hh:=massUnion w di;rw[co]at hh;exact hh.symm
lemma missing (w:W V)(R:V→ V→ Prop)(wn:∀i,0≤ w i){s t a b:Finset V}(sa:s⊆a)(tb:t⊆b)(e:∀x∈s,∀y∈t,¬R x y):
 mass w s*mass w t≤ mass w a*mass w b-cross w R a b:=by
  have h:=cum w (fun x y=>¬R x y) wn sa tb
  have k:=complement w R s t;have l:=complement w R a b;have z:=emptyCross w R s t e;linarith
lemma double [Fintype V](w:W V)(R:V→ V→ Prop)(s t:Finset V):F R (on w s) (on w t)=cross w R s t:=by
  have filter (S:Finset V)(f:W V) : (∑i,if i∈S then f i else 0)=∑i∈S,f i:=by rw[←Finset.sum_filter];simp
  unfold cross;rw[←filter];unfold F
  apply Finset.sum_congr rfl;intro x _
  by_cases xs:x∈s
  · rw[if_pos xs];unfold d mass;rw[←filter (N R t x) w,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro y _;by_cases yt:y∈t <;> by_cases e:R x y <;> simp [on,xs,yt,e,N]
  · simp [on,xs]
lemma flip [Fintype V](R:V→ V→ Prop)(sy:∀x y,R x y↔R y x)(f g:W V):F R f g=F R g f:=by
  unfold F;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro y _;apply Finset.sum_congr rfl;intro x _
  by_cases e:R x y
  · simp [e,(sy _ _).mp e,mul_comm]
  · simp [e,mt (sy _ _).mpr e]
lemma crossFlip [Fintype V](w:W V)(R:V→ V→ Prop)(sy:∀x y,R x y↔R y x)(s t:Finset V):cross w R s t=cross w R t s:=by
  simpa only[double] using flip R sy (on w s) (on w t)
lemma leftAdd [Fintype V](R:V→ V→ Prop)(f g k:W V):F R (fun x=>f x+g x) k=F R f k+F R g k:=by
  unfold F;rw[←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro x _;rw[←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro y _;by_cases e:R x y <;> simp[e,add_mul]
lemma leftScale [Fintype V](R:V→ V→ Prop)(t:ℚ)(f k:W V):F R (fun x=>t*f x) k=t*F R f k:=by
  unfold F;rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro x _;rw[Finset.mul_sum]
  apply Finset.sum_congr rfl;intro y _;by_cases e:R x y <;> simp[e,mul_assoc]
lemma rightAdd [Fintype V](R:V→ V→ Prop)(sy:∀x y,R x y↔R y x)(f g k:W V):F R f (fun x=>g x+k x)=F R f g+F R f k:=by
  rw[flip R sy f _,leftAdd,flip R sy g f,flip R sy k f]
lemma rightScale [Fintype V](R:V→ V→ Prop)(sy:∀x y,R x y↔R y x)(t:ℚ)(f k:W V):F R f (fun x=>t*k x)=t*F R f k:=by
  rw[flip R sy f _,leftScale,flip R sy k f]
lemma formMon [Fintype V](R:V→ V→ Prop){f g h k:W V}(fn:∀i,0≤ f i)(hn:∀i,0≤ h i)(fg:∀i,f i≤ g i)(hk:∀i,h i≤ k i):F R f h≤ F R g k:=by
  apply Finset.sum_le_sum;intro x _;apply Finset.sum_le_sum;intro y _;by_cases e:R x y
  · simp only[e,if_true];exact mul_le_mul (fg x) (hk y) (hn y) ((fn x).trans (fg x))
  · simp[e]
lemma crossRow (w:W V)(R:V→ V→ Prop)(s t:Finset V){k:ℚ}(wn:∀i,0≤ w i)(le:∀x∈s,d w R t x≤ k):cross w R s t≤ k*mass w s:=by
  unfold cross mass;rw[Finset.mul_sum];apply Finset.sum_le_sum;intro x hx;rw[mul_comm k];exact mul_le_mul_of_nonneg_left (le _ hx) (wn _)
lemma crossUnionL (w:W V)(R:V→ V→ Prop){a b:Finset V}(t:Finset V)(h:Disjoint a b):cross w R (a∪b) t=cross w R a t+cross w R b t:=Finset.sum_union h
lemma crossPartL (w:W V)(R:V→ V→ Prop){s t:Finset V}(B:Finset V)(h:s⊆t):cross w R s B+cross w R (t\s) B=cross w R t B:=by unfold cross;rw[add_comm,Finset.sum_sdiff h]
lemma crossUnionR [Fintype V](w:W V)(R:V→ V→ Prop)(sy:∀x y,R x y↔R y x)(s:Finset V){a b:Finset V}(h:Disjoint a b):cross w R s (a∪b)=cross w R s a+cross w R s b:=by rw[crossFlip w R sy s _,crossUnionL _ _ _ h,crossFlip w R sy a s,crossFlip w R sy b s]
end
end ShoreForm31

/- Lossless fixed-size pipage rounding, extracted from the merged
@bigdegenenergy and @damred sparse-seed / pentagon-edit rounding argument.
We expose its exact requested-cardinality statement on an induced shore, so
the output avoids a marked separator even when the ambient order is odd. -/
namespace SeparatorRound32
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
omit [Fintype V] [DecidableEq V] in
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem exactK {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩


end SeparatorRound32

/- # Edge counting for biclique cores with one-sided attachments
A marked set may have arbitrary internal triangle-free edges.
Finite graph Mantel uses the standard Mathlib Turán theorem. -/
namespace PairedCoreCount32
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private def cnt (A B : Finset V) : ℕ := ∑ x ∈ A, #(B.filter (G.Adj x))
omit [DecidableEq V] in
theorem cnt_comm (A B : Finset V) : cnt G A B = cnt G B A := by
  classical
  unfold cnt
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : G.Adj a b
  · simp [hab,hab.symm]
  · have hba : ¬ G.Adj b a := fun h => hab h.symm
    simp [hab,hba]
theorem cnt_union {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    cnt G (A∪B) C = cnt G A C + cnt G B C := by
  classical
  unfold cnt
  rw [Finset.sum_union h]
theorem cnt_square {A B : Finset V} (h : Disjoint A B) :
    cnt G (A∪B) (A∪B) = cnt G A A + 2 * cnt G B A + cnt G B B := by
  rw [cnt_union G h, cnt_comm G A (A ∪ B), cnt_comm G B (A ∪ B), cnt_union G h,
    cnt_union G h, cnt_comm G A B]
  omega
omit [DecidableEq V] in
theorem cnt_self (A:Finset V):cnt G A A=2*(G.induce (A:Set V)).edgeSet.ncard:=
  (SeparatorRound32.two_mul_induce G A).symm
omit [DecidableEq V] in
theorem cnt_zero {A B:Finset V} (h:∀x∈A,∀y∈B,¬G.Adj x y):cnt G A B=0:=by
  classical
  unfold cnt
  apply Finset.sum_eq_zero
  intro x hx
  have hc : B.filter (G.Adj x)=∅ := Finset.filter_eq_empty_iff.mpr (h x hx)
  rw[hc,Finset.card_empty]
theorem cnt_biUnion {K:Type} [Fintype K] (F:K→ Finset V)
    (df:∀i j,i≠j→ Disjoint (F i) (F j)) (X:Finset V):
    cnt G X (univ.biUnion F)=∑i,cnt G X (F i):=by
  classical
  rw[cnt_comm]
  unfold cnt
  rw[Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    exact cnt_comm G (F i) X
  · intro i _ j _ ne
    exact df i j ne
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mantel (G:SimpleGraph V) (tri:G.CliqueFree 3) (T:Finset V):4*(G.induce (T:Set V)).edgeSet.ncard≤ T.card^2:=by
 classical
 let H:=G.induce (T:Set V)
 have cl:H.CliqueFree (2+1):=SimpleGraph.CliqueFree.comap ⟨SimpleGraph.Copy.induce G _⟩ tri
 have e:=cl.card_edgeFinset_le
 let n:=Fintype.card (T:Set V)
 have mode:n%2<2:=Nat.mod_lt _ (by decide)
 change H.edgeFinset.card≤(n^2-(n%2)^2)*(2-1)/(2*2)+(n%2).choose 2 at e
 rw[Nat.choose_eq_zero_of_lt mode]at e
 simp only[Nat.reduceSub,mul_one,Nat.reduceMul,add_zero]at e
 change 4*H.edgeSet.ncard≤ T.card^2
 rw[←H.coe_edgeFinset,Set.ncard_coe_finset]
 have nEq:n=T.card:=Fintype.card_coe _
 have k:=Nat.div_mul_le_self (n^2-(n%2)^2) 4;rw[←nEq];omega
end PairedCoreCount32

/- # Integral graph transfer for complementary independent shores -/
namespace ComplementaryShore32
open Finset SimpleGraph PairedCoreCount32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
private abbrev unit (V:Type):W V ℚ:=fun _=>1
omit [Fintype V] [DecidableEq V] in
@[simp] theorem unitMass(S:Finset V):mass (unit V) S=(S.card:ℚ):=by simp[mass,unit]
omit [DecidableEq V] in
@[simp] theorem unitTotal:total (unit V)=(Fintype.card V:ℚ):=by simp[total,unit]
theorem unitForm(G:SimpleGraph V)[DecidableRel G.Adj](A B:Finset V):
    form G (part (unit V) A) (part (unit V) B)=(cnt G A B:ℚ):=by
  classical
  have row(i:V): (∑j,if G.Adj i j then part (unit V) A i*part (unit V) B j else 0)=
      if i∈A then ((B.filter (G.Adj i)).card:ℚ) else 0:=by
    by_cases h:i∈A
    · rw[if_pos h]
      have ent(j:V): (if G.Adj i j then part (unit V) A i*part (unit V) B j else 0)=
          if j∈B ∧ G.Adj i j then (1:ℚ) else 0:=by
        by_cases a:G.Adj i j <;> by_cases b:j∈B <;> simp[part,unit,h,a,b]
      simp_rw[ent];rw[←Finset.sum_filter];simp
      congr 1;ext j;simp
    · simp [part,h]
  unfold form cnt;push_cast
  calc _ = ∑i, if i∈A then ((B.filter (G.Adj i)).card:ℚ) else 0 := by
             apply Finset.sum_congr rfl;intro i _
             apply Eq.trans _ (row i)
             apply Finset.sum_congr rfl;intro j _
             by_cases h:G.Adj i j <;> simp[h]
       _ = _ := by rw[←Finset.sum_filter];simp
theorem unitIncident(G:SimpleGraph V)[DecidableRel G.Adj](A B D:Finset V):
    incident G (unit V) A B D=
      ((cnt G A D+cnt G B D+(G.induce (D:Set V)).edgeSet.ncard:ℕ):ℚ):=by
  unfold incident E
  rw[unitForm,unitForm,unitForm,cnt_self];push_cast;ring
theorem roundAtMost (G:SimpleGraph V)[DecidableRel G.Adj](f:W V ℚ)
    (box:∀i,0≤ f i ∧ f i≤1)(k:ℕ)(enough:(k:ℚ)≤ total f):
    ∃S:Finset V,S.card=k ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ E G f:=by
  classical
  have nn:0≤ total f:=sum_nonneg (fun i _=>(box i).1)
  let p:ℚ:=k/total f
  have pl:0≤ p:=div_nonneg (Nat.cast_nonneg _) nn
  have pu:p≤1:=by
    by_cases eq:total f=0
    · simp[p,eq]
    exact (div_le_one₀ (lt_of_le_of_ne nn (Ne.symm eq))).mpr enough
  have sz:p*total f=(k:ℚ):=by
    by_cases eq:total f=0
    · have kk:(k:ℚ)=0:=le_antisymm (eq ▸ enough) (by positivity)
      simp[p,eq,kk]
    exact div_mul_cancel₀ _ eq
  let x:W V ℚ:=fun i=>p*f i
  have xbox(i:V):0≤ x i ∧ x i≤1:=⟨mul_nonneg pl (box i).1,by
    change p*f i≤1
    exact (mul_le_of_le_one_left (box i).1 pu).trans (box i).2⟩
  have size:∑i,x i=(k:ℚ):=by change ∑i,p*f i=_;rw[←Finset.mul_sum];exact sz
  obtain ⟨S,cs,r⟩:=SeparatorRound32.exactK G k (Fintype.card V) x (Finset.card_filter_le ..) xbox size
  have cntEq:((∑u∈S,(S.filter (G.Adj u)).card:ℕ):ℚ)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
    exact_mod_cast (SeparatorRound32.two_mul_induce G S).symm
  rw[cntEq]at r
  have rc : 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ form G x x:=by
    apply r.trans_eq;unfold form
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
    by_cases h:G.Adj i j <;> simp[h]
  have ef:0≤ form G f f:=nonneg G (fun i=>(box i).1) (fun i=>(box i).1)
  have ss:p^2≤1:=by nlinarith only[mul_le_mul pu pu pl (by decide : (0:ℚ)≤1)]
  have en:=mul_le_mul_of_nonneg_right ss ef
  have eq:form G x x=p^2*form G f f:=by change form G (fun i=>p*f i) (fun i=>p*f i)=_;rw[scale,flip G f,scale];ring
  rw[eq]at rc
  exact ⟨S,cs,by unfold E;linarith only[rc,en]⟩
end
end ComplementaryShore32

/- # Incidence stability around any induced bipartite graph
Let M count edges incident to the deleted set, internal edges only once.
There is an actual floor-half spanning at most M/4 edges; an unequal
bipartition gives the stronger exact rational curve. No hypothesis on
triangle-freeness or on the number of deleted *vertices* is necessary. -/
namespace ComplementaryShore32
open Finset SimpleGraph PairedCoreCount32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def incNat (G:SimpleGraph V)(A B D:Finset V):ℕ:=
   cnt G A D+cnt G B D+(G.induce (D:Set V)).edgeSet.ncard
theorem largeShore (G:SimpleGraph V)(A:Finset V)
    (sta:∀i∈A,∀j∈A,¬G.Adj i j)(large:Fintype.card V/2≤ A.card):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ (G.induce (S:Set V)).edgeSet.ncard=0:=by
  obtain ⟨S,sub,card⟩:=Finset.exists_subset_card_eq large
  have z:=cnt_zero G (fun x (hx:x∈S) y (hy:y∈S)=>sta x (sub hx) y (sub hy))
  rw[cnt_self]at z
  exact ⟨S,card,by omega⟩
theorem exactCurve (G:SimpleGraph V)(A B D:Finset V)
    (ab:Disjoint A B)(ad:Disjoint A D)(bd:Disjoint B D)(cover:A∪B∪D=univ)
    (sta:∀i∈A,∀j∈A,¬G.Adj i j)(stb:∀i∈B,∀j∈B,¬G.Adj i j)
    (sa:A.card< Fintype.card V/2)(sb:B.card< Fintype.card V/2):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧
       4*(G.induce (S:Set V)).edgeSet.ncard≤ incNat G A B D ∧
       4*(D.card:ℚ)^2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤
         ((D.card:ℚ)^2-((A.card:ℚ)-B.card)^2)*(incNat G A B D:ℚ):=by
  classical
  have n:=congrArg Finset.card cover
  rw[Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ad,bd⟩),
     Finset.card_union_of_disjoint ab,Finset.card_univ]at n
  have sa':2*A.card≤ Fintype.card V:=by omega
  have sb':2*B.card≤ Fintype.card V:=by omega
  have pos:0< D.card:=by omega
  have aq:(A.card:ℚ)≤(Fintype.card V:ℚ)/2:=by exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (show A.card*2≤ Fintype.card V by omega))
  have bq:(B.card:ℚ)≤(Fintype.card V:ℚ)/2:=by exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (show B.card*2≤ Fintype.card V by omega))
  obtain ⟨f,box,sz,first,deep⟩:=curve G (unit V) (fun _=>by norm_num[unit]) A B D ab ad bd cover sta stb
    (by simpa using aq) (by simpa using bq) (by simpa using (show (0:ℚ)< D.card by exact_mod_cast pos))
  rw[unitTotal]at sz
  have need:((Fintype.card V/2:ℕ):ℚ)≤ total f:=by rw[sz];apply (le_div_iff₀ (by norm_num)).mpr;exact_mod_cast (Nat.div_mul_le_self (Fintype.card V) 2)
  obtain ⟨S,cs,ce⟩:=roundAtMost G f box _ need
  rw[unitIncident]at first deep
  simpa only[unitMass] using (show ∃S:Finset V,S.card=Fintype.card V/2 ∧ 4*(G.induce (S:Set V)).edgeSet.ncard≤ incNat G A B D ∧
       4*(mass (unit V) D)^2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤
       ((mass (unit V) D)^2-(mass (unit V) A-mass (unit V) B)^2)*(incNat G A B D:ℚ) from
    ⟨S,cs,by exact_mod_cast (show 4*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(incNat G A B D:ℚ) by
           change _≤((cnt G A D+cnt G B D+(G.induce (D:Set V)).edgeSet.ncard:ℕ):ℚ);linarith only[first,ce]),
     le_trans (mul_le_mul_of_nonneg_left ce (by positivity)) deep⟩)
theorem fourth (G:SimpleGraph V)(A B D:Finset V)
    (ab:Disjoint A B)(ad:Disjoint A D)(bd:Disjoint B D)(cover:A∪B∪D=univ)
    (sta:∀i∈A,∀j∈A,¬G.Adj i j)(stb:∀i∈B,∀j∈B,¬G.Adj i j):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 4*(G.induce (S:Set V)).edgeSet.ncard≤ incNat G A B D:=by
  by_cases a:Fintype.card V/2≤ A.card
  · obtain ⟨S,cs,e⟩:=largeShore G A sta a
    exact ⟨S,cs,by rw[e];simp⟩
  by_cases b:Fintype.card V/2≤ B.card
  · obtain ⟨S,cs,e⟩:=largeShore G B stb b
    exact ⟨S,cs,by rw[e];simp⟩
  obtain ⟨S,cs,e,_⟩:=exactCurve G A B D ab ad bd cover sta stb (lt_of_not_ge a) (lt_of_not_ge b)
  exact ⟨S,cs,e⟩
end
end ComplementaryShore32

/- # The tripartite m/6 bound, including unbalanced colourings
Christian Reiher, *K4-free graphs have sparse halves*, Lemma 3.1,
arXiv:2108.07297, uses the complementary-shore averaging argument for
the n²/18 threshold. We apply that argument at a variable edge scale,
with exact floor rounding. The m/6 coefficient is attained by balanced
complete tripartite graphs of order divisible by six. -/
namespace ComplementaryShore32
open Finset SimpleGraph PairedCoreCount32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem crossSum (G:SimpleGraph V)(A B C:Finset V)(ab:Disjoint A B)(ac:Disjoint A C)(bc:Disjoint B C)
    (cover:A∪B∪C=univ)(sa:∀i∈A,∀j∈A,¬G.Adj i j)
    (sb:∀i∈B,∀j∈B,¬G.Adj i j)(sc:∀i∈C,∀j∈C,¬G.Adj i j):
    cnt G A B+cnt G A C+cnt G B C=G.edgeSet.ncard:=by
  classical
  have p:=cnt_square G ab
  have q:=cnt_square G (Finset.disjoint_union_left.mpr ⟨ac,bc⟩)
  rw[cnt_zero G sa,cnt_zero G sb,cnt_comm G B A]at p
  rw[cover,cnt_zero G sc,cnt_comm G C (A∪B),cnt_union G ab C]at q
  have full:cnt G univ univ=2*G.edgeSet.ncard:=by
    have eq (i:V):univ.filter (G.Adj i)=G.neighborFinset i:=by ext v;simp
    unfold cnt;simp_rw[eq,SimpleGraph.card_neighborFinset_eq_degree]
    have z:=G.sum_degrees_eq_twice_card_edges
    have same:G.edgeSet.ncard=G.edgeFinset.card:=by rw[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
    omega
  omega
theorem sixth (G:SimpleGraph V)(A B C:Finset V)(ab:Disjoint A B)(ac:Disjoint A C)(bc:Disjoint B C)
    (cover:A∪B∪C=univ)(sa:∀i∈A,∀j∈A,¬G.Adj i j)
    (sb:∀i∈B,∀j∈B,¬G.Adj i j)(sc:∀i∈C,∀j∈C,¬G.Adj i j):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 6*(G.induce (S:Set V)).edgeSet.ncard≤ G.edgeSet.ncard:=by
  classical
  have cb:B∪C∪A=univ:=by simpa only[Finset.union_assoc,Finset.union_left_comm,Finset.union_comm] using cover
  have cc:C∪A∪B=univ:=by simpa only[Finset.union_assoc,Finset.union_left_comm,Finset.union_comm] using cover
  obtain ⟨X,hx,ex⟩:=fourth G A B C ab ac bc cover sa sb
  obtain ⟨Y,hy,ey⟩:=fourth G B C A bc ab.symm ac.symm cb sb sc
  obtain ⟨Z,hz,ez⟩:=fourth G C A B ac.symm bc.symm ab cc sc sa
  have eA: (G.induce (A:Set V)).edgeSet.ncard=0:=by have z:=cnt_zero G sa;rw[cnt_self]at z;omega
  have eB: (G.induce (B:Set V)).edgeSet.ncard=0:=by have z:=cnt_zero G sb;rw[cnt_self]at z;omega
  have eC: (G.induce (C:Set V)).edgeSet.ncard=0:=by have z:=cnt_zero G sc;rw[cnt_self]at z;omega
  unfold incNat at ex ey ez
  rw[eC]at ex
  rw[eA,cnt_comm G B A,cnt_comm G C A]at ey
  rw[eB,cnt_comm G C B]at ez
  have tot:=crossSum G A B C ab ac bc cover sa sb sc
  by_contra! h
  have x:=h X hx;have y:=h Y hy;have z:=h Z hz
  omega
theorem three (G:SimpleGraph V)(col:G.Colorable 3):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 6*(G.induce (S:Set V)).edgeSet.ncard≤ G.edgeSet.ncard:=by
  classical
  obtain ⟨c⟩:=col
  let B (i:Fin 3):Finset V:=univ.filter (fun v=>c v=i)
  have mem {i:Fin 3}{v:V}:v∈B i ↔ c v=i:=by simp[B]
  have sep {i j:Fin 3}(ne:i≠j):Disjoint (B i) (B j):=by
    apply Finset.disjoint_left.mpr;intro v iv jv;exact ne ((mem.mp iv).symm.trans (mem.mp jv))
  have cov:B 0∪B 1∪B 2=univ:=by
    ext v;simp only[mem_union,mem,mem_univ,iff_true]
    exact (by decide : ∀j:Fin 3,j=0∨j=1∨j=2) (c v) |>.elim (fun h=>Or.inl (Or.inl h)) (fun h=>h.elim (fun t=>Or.inl (Or.inr t)) Or.inr)
  have st (i:Fin 3):∀x∈B i,∀y∈B i,¬G.Adj x y:=by
    intro x xx y yy a;exact c.valid a ((mem.mp xx).trans (mem.mp yy).symm)
  exact sixth G _ _ _ (sep (by decide)) (sep (by decide)) (sep (by decide)) cov (st 0) (st 1) (st 2)
theorem threeSparse (G:SimpleGraph V)(col:G.Colorable 3)(cap:25*G.edgeSet.ncard≤ 3*(Fintype.card V)^2):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  obtain ⟨S,hs,es⟩:=three G col;exact ⟨S,hs,by omega⟩
end
end ComplementaryShore32

/- Reduction using two stable shores and the unconditional tripartite m/6 bound. -/
open Finset SimpleGraph
open scoped Classical
private def Sparse {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=∃S:Set V,
 2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
private def LowIncident {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=
 ∃A B D:Finset V,Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧ A∪B∪D=univ ∧
 (∀x∈A,∀y∈A,¬G.Adj x y) ∧ (∀x∈B,∀y∈B,¬G.Adj x y) ∧
 25*ComplementaryShore32.incNat G A B D≤2*(Fintype.card V)^2
private theorem finish {V:Type}[Fintype V](G:SimpleGraph V)(S:Finset V)
 (card:S.card=Fintype.card V/2)(e:50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2):Sparse G:=by
  refine ⟨S,?_,e⟩;rw[Set.ncard_coe_finset,card];omega
private theorem ifLow {V:Type}[Fintype V](G:SimpleGraph V)(hc:LowIncident G):Sparse G:=by
  obtain ⟨A,B,D,ab,ad,bd,cover,sa,sb,h⟩:=hc
  obtain ⟨S,card,e⟩:=ComplementaryShore32.fourth G A B D ab ad bd cover sa sb
  exact finish G S card (by omega)
/-- The three-colour residual has more than 3n²/25 edges and no pair of
disjoint independent shores whose complement meets at most 2n²/25 edges. -/
def H1 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 → G.Colorable 3 →
 3*(Fintype.card V)^2<25*G.edgeSet.ncard → ¬LowIncident G → Sparse G
/-- The remaining higher-chromatic residual also has no low-incidence complement
of two disjoint stable shores. -/
def H2 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 → ¬G.Colorable 3 →
 ¬LowIncident G → Sparse G
theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
  intro three higher V inst G bad tri
  classical
  suffices s:Sparse G by obtain ⟨S,c,e⟩:=s;exact (not_lt_of_ge e) (bad S c)
  by_cases low:LowIncident G
  · exact ifLow G low
  by_cases col:G.Colorable 3
  · by_cases cap:25*G.edgeSet.ncard≤3*(Fintype.card V)^2
    · obtain ⟨S,c,e⟩:=ComplementaryShore32.threeSparse G col cap;exact finish G S c e
    · exact three V G tri col (lt_of_not_ge cap) low
  · exact higher V G tri col low

end OMA.R_Erdos128_erdos_128_R39
