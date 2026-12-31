import FormalConjectures.ErdosProblems.«128»
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fin.Tuple.Sort
/-!
# An actual sparse half in every four-colourable graph with m ≤ n²/9

Every finite four-colourable simple graph has a floor-half spanning at
most 9m/50 of its m edges. More generally, if some spanning subgraph
becomes four-colourable after removing b edges, the original graph has a
floor-half satisfying 50 e(S) ≤ 9m+41b. No balance, regularity, or
triangle-freeness is needed for either inequality.

After sorting four colour capacities, two elementary cones cover the
nontrivial case. 412 binary cone splits and 414 terminal mixtures are
certified in the kernel. A policy takes full colour classes and a
fraction of one other class to reach half. Choosing a trial proportionally
to its multiplicity times its pivot-class mass yields six *linear* edge
constraints on each cone. Verification on its four integer rays extends
to arbitrary rational capacities, including boundary and zero weights.
Each actual edge has inclusion-product mean at most 9/50, regardless of
which inter-class edges are absent. One trial works, and rational
pipage rounding handles odd orders and gives the exact floor-half.

Credit: @damred for the four-colour certificate, cone proof and Lean
formalization. The fixed-size sparse-half rounding and graph edit transfer
adapt earlier merged @bigdegenenergy and @damred methods (#260573). Compare
Christian Reiher's independent-shore averaging for the tripartite setting
(arXiv:2108.07297, Lemma 3.1) and the edge-neighbourhood argument of
Krivelevich and Razborov (More about sparse halves, Proposition 1.1).
No pending project PR, external numerical solver or unverified graph
catalogue is imported. The two remaining hypotheses are dense
four-colourable graphs and higher-chromatic graphs not close enough to
a four-colourable model. Not a complete solution or optimality claim.
-/

namespace OMA.R_Erdos128_erdos_128_R40

/- # Exact four-colour cone certificate
Integer row checks only. The companion real/rational interpretation proves
that the finite checks give feasible half policies and an edge bound.
No external solver is imported or trusted. -/
namespace FourShore32
private structure Quad (α:Type) where
  a:α
  b:α
  c:α
  d:α
  deriving Repr, DecidableEq, Inhabited
namespace Quad
variable {α β γ : Type}
private def at4 (v:Quad α)(i:Fin 4):α:=match i.val with
  | 0=>v.a | 1=>v.b | 2=>v.c | _=>v.d
private def mk4 (f:Fin 4→α):Quad α:=⟨f 0,f 1,f 2,f 3⟩
private def map (f:α→β)(v:Quad α):Quad β:=⟨f v.a,f v.b,f v.c,f v.d⟩
private def both (f:α→β→γ)(v:Quad α)(w:Quad β):Quad γ:=⟨f v.a w.a,f v.b w.b,f v.c w.c,f v.d w.d⟩
end Quad
private abbrev Z4:=Quad Int
private abbrev Dom:=Quad Z4
private structure Trial where
  mask:Nat
  k:Fin 4
  copies:Nat
  deriving Repr, DecidableEq
private def hit (t:Trial)(i:Fin 4):Bool:=t.mask.testBit i.val
private def ones:Z4:=⟨1,1,1,1⟩
private def zeros:Z4:=⟨0,0,0,0⟩
private def add (u v:Z4):Z4:=u.both (·+·) v
private def sub (u v:Z4):Z4:=u.both (·-·) v
private def smul (p:Int)(u:Z4):Z4:=u.map (p*·)
private def dotZ (u v:Z4):Int:=u.a*v.a+u.b*v.b+u.c*v.c+u.d*v.d
private def basis (k:Fin 4):Z4:=Quad.mk4 (fun i=>if i=k then 1 else 0)
private def full (t:Trial):Z4:=Quad.mk4 (fun i=>if hit t i then 1 else 0)
private def lo (t:Trial):Z4:=sub ones (smul 2 (full t))
private def hi (t:Trial):Z4:=sub (smul 2 (basis t.k)) (lo t)
private def numer (t:Trial)(i j:Fin 4):Z4:=
  if hit t i && hit t j then smul 2 (basis t.k)
  else if (t.k==i && hit t j)||(t.k==j && hit t i) then lo t else zeros
private def collect (g:Trial→ Z4):List Trial→ Z4
  | []=>zeros
  | t::ts=>add (smul (t.copies:Int) (g t)) (collect g ts)
private def denom (ts:List Trial):Z4:=collect (fun t=>basis t.k) ts
private def pair (ts:List Trial)(i j:Fin 4):Z4:=sub (smul 18 (denom ts)) (smul 50 (collect (fun t=>numer t i j) ts))
private def indices:List (Fin 4):=[0,1,2,3]
private def directions (ts:List Trial):List Z4:=
  sub (denom ts) ones::(ts.flatMap (fun t=>[lo t,hi t]) ++
    indices.flatMap (fun i=>(indices.filter (fun j=>decide (i< j))).map (fun j=>pair ts i j)))
private def okShape (t:Trial):Bool:=!hit t t.k && decide (0< t.copies)
private def onDom (d:Dom)(r:Z4):Bool:=
  decide (0≤ dotZ r d.a) && decide (0≤ dotZ r d.b) && decide (0≤ dotZ r d.c) && decide (0≤ dotZ r d.d)
private def check (d:Dom)(ts:List Trial):Bool:=ts.all okShape && (directions ts).all (onDom d)
private def sw01 (d:Dom):Dom:=⟨d.b,d.a,d.c,d.d⟩
private def sw12 (d:Dom):Dom:=⟨d.a,d.c,d.b,d.d⟩
private def sw23 (d:Dom):Dom:=⟨d.a,d.b,d.d,d.c⟩
private def left (d:Dom):Dom:=⟨add d.a d.b,smul 2 d.b,smul 2 d.c,smul 2 d.d⟩
private def right (d:Dom):Dom:=⟨smul 2 d.a,add d.a d.b,smul 2 d.c,smul 2 d.d⟩
private inductive Covers:Dom→ Prop
  | leaf (d:Dom)(ts:List Trial)(ok:check d ts=true):Covers d
  | split (d:Dom)(hl:Covers (left d))(hr:Covers (right d)):Covers d
  | s01 (d:Dom)(h:Covers (sw01 d)):Covers d
  | s12 (d:Dom)(h:Covers (sw12 d)):Covers d
  | s23 (d:Dom)(h:Covers (sw23 d)):Covers d
private def minus:Dom:=⟨⟨3,3,3,3⟩,⟨4,4,4,0⟩,⟨6,3,3,0⟩,⟨6,6,0,0⟩⟩
private def plus:Dom:=⟨⟨3,3,3,3⟩,⟨6,2,2,2⟩,⟨6,3,3,0⟩,⟨6,6,0,0⟩⟩
end FourShore32

/- # Exact cone coverage of arbitrary rational sorted class capacities -/
namespace FourShore32
private abbrev Q4:=Quad ℚ
private def ev (r:Z4)(x:Q4):ℚ:=(r.a:ℚ)*x.a+(r.b:ℚ)*x.b+(r.c:ℚ)*x.c+(r.d:ℚ)*x.d
private def InCone (r:Dom)(x:Q4):Prop:=∃a b c d:ℚ,0≤ a ∧ 0≤ b ∧ 0≤ c ∧ 0≤ d ∧
  ∀v:Z4,ev v x=a*(dotZ v r.a:ℚ)+b*(dotZ v r.b:ℚ)+c*(dotZ v r.c:ℚ)+d*(dotZ v r.d:ℚ)
private def PhysicalRows (x:Q4)(ts:List Trial):Prop:=(∀t∈ts,okShape t=true) ∧ ∀v∈directions ts,0≤ ev v x
theorem dotAdd (r u v:Z4):dotZ r (add u v)=dotZ r u+dotZ r v:=by
  dsimp[dotZ,add,Quad.both];ring
theorem dotMul (r:Z4)(k:Int)(u:Z4):dotZ r (smul k u)=k*dotZ r u:=by
  dsimp[dotZ,smul,Quad.map];ring
theorem cone01 {r x}(h:InCone r x):InCone (sw01 r) x:=by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,h⟩:=h
  exact ⟨b,a,c,d,hb,ha,hc,hd,fun v=>by rw[h v];dsimp only[sw01];ring⟩
theorem cone12 {r x}(h:InCone r x):InCone (sw12 r) x:=by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,h⟩:=h
  exact ⟨a,c,b,d,ha,hc,hb,hd,fun v=>by rw[h v];dsimp only[sw12];ring⟩
theorem cone23 {r x}(h:InCone r x):InCone (sw23 r) x:=by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,h⟩:=h
  exact ⟨a,b,d,c,ha,hb,hd,hc,fun v=>by rw[h v];dsimp only[sw23];ring⟩
theorem coneSplit {r x}(h:InCone r x):InCone (left r) x ∨ InCone (right r) x:=by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,h⟩:=h
  by_cases ab:a≤ b
  · left;refine ⟨a,(b-a)/2,c/2,d/2,ha,by linarith,by linarith,by linarith,?_⟩
    intro v;rw[h v];dsimp only[left];rw[dotAdd,dotMul,dotMul,dotMul];push_cast;ring
  · right;refine ⟨(a-b)/2,b,c/2,d/2,by linarith,hb,by linarith,by linarith,?_⟩
    intro v;rw[h v];dsimp only[right];rw[dotAdd,dotMul,dotMul,dotMul];push_cast;ring
theorem checkSound {r ts x}(h:check r ts=true)(hc:InCone r x):PhysicalRows x ts:=by
  unfold check at h;rw[Bool.and_eq_true]at h
  refine ⟨List.all_eq_true.mp h.1,?_⟩
  intro v hv
  have hh:=List.all_eq_true.mp h.2 v hv
  unfold onDom at hh;simp only[Bool.and_eq_true,decide_eq_true_eq]at hh
  obtain ⟨a,b,c,d,ha,hb,hc,hd,eq⟩:=hc
  rw[eq v]
  exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg ha (by exact_mod_cast hh.1.1.1)) (mul_nonneg hb (by exact_mod_cast hh.1.1.2)))
      (mul_nonneg hc (by exact_mod_cast hh.1.2))) (mul_nonneg hd (by exact_mod_cast hh.2))
theorem coversSound {r:Dom}(t:Covers r){x:Q4}(cx:InCone r x):∃ts,PhysicalRows x ts:=by
  induction t with
  | leaf d ts ok=>exact ⟨ts,checkSound ok cx⟩
  | s01 d h ih=>exact ih (cone01 cx)
  | s12 d h ih=>exact ih (cone12 cx)
  | s23 d h ih=>exact ih (cone23 cx)
  | split d l r il ir=>exact (coneSplit cx).elim il ir
theorem sortedCone (x:Q4)(d:0≤ x.d)(c:x.d≤ x.c)(b:x.c≤ x.b)(a:x.b≤ x.a)
    (half:2*x.a≤ x.a+x.b+x.c+x.d):InCone minus x ∨ InCone plus x:=by
  by_cases h:x.a-x.b≤ x.c-x.d
  · left;refine ⟨x.d/3,((x.c-x.d)-(x.a-x.b))/4,(x.a-x.b)/3,(x.b-x.c)/6,
       by linarith,by linarith,by linarith,by linarith,?_⟩
    intro v;dsimp [ev,dotZ,minus];push_cast;ring
  · right;refine ⟨(x.d-((x.a-x.b)-(x.c-x.d))/2)/3,((x.a-x.b)-(x.c-x.d))/4,
       (x.c-x.d)/3,(x.b-x.c)/6,by linarith,by linarith,by linarith,by linarith,?_⟩
    intro v;dsimp [ev,dotZ,plus];push_cast;ring
end FourShore32

/- # Exact linear rows are physically feasible pivot policies -/
namespace FourShore32
open Finset
private def size (x:Q4):ℚ:=x.a+x.b+x.c+x.d
private def res (x:Q4)(t:Trial):ℚ:=size x-2*ev (full t) x
private def pivot (x:Q4)(t:Trial):ℚ:=res x t/(2*x.at4 t.k)
private def occ (x:Q4)(t:Trial)(i:Fin 4):ℚ:=if hit t i then 1 else if i=t.k then pivot x t else 0
private def weight (x:Q4)(t:Trial):ℚ:=(t.copies:ℚ)*x.at4 t.k
private def Safe (x:Q4)(t:Trial):Prop:=hit t t.k=false ∧ 0≤ res x t ∧ res x t≤2*x.at4 t.k
theorem mkGet {α}(f:Fin 4→α)(i:Fin 4):(Quad.mk4 f).at4 i=f i:=by fin_cases i <;> rfl
theorem evEq (r:Z4)(x:Q4):ev r x=∑i:Fin 4,(r.at4 i:ℚ)*x.at4 i:=by rw[Fin.sum_univ_four];rfl
@[simp] theorem evAdd(r s:Z4)(x:Q4):ev (add r s) x=ev r x+ev s x:=by dsimp[add,Quad.both,ev];push_cast;ring
@[simp] theorem evSub(r s:Z4)(x:Q4):ev (sub r s) x=ev r x-ev s x:=by dsimp[sub,Quad.both,ev];push_cast;ring
@[simp] theorem evMul(k:Int)(r:Z4)(x:Q4):ev (smul k r) x=(k:ℚ)*ev r x:=by dsimp[smul,Quad.map,ev];push_cast;ring
@[simp] theorem evZero(x:Q4):ev zeros x=0:=by simp[ev,zeros]
@[simp] theorem evOnes(x:Q4):ev ones x=size x:=by simp[ev,ones,size]
@[simp] theorem evBasis (k:Fin 4)(x:Q4):ev (basis k) x=x.at4 k:=by
  rw[evEq];simp[basis,mkGet,ite_mul]
theorem evFull (t:Trial)(x:Q4):ev (full t) x=∑i:Fin 4,if hit t i then x.at4 i else 0:=by
  rw[evEq];apply Finset.sum_congr rfl;intro i _;by_cases h:hit t i <;> simp[full,mkGet,h]
@[simp] theorem evLo (t:Trial)(x:Q4):ev (lo t) x=res x t:=by simp[lo,res]
@[simp] theorem evHi (t:Trial)(x:Q4):ev (hi t) x=2*x.at4 t.k-res x t:=by simp[hi]
theorem safe (x:Q4)(ts:List Trial)(pr:PhysicalRows x ts){t:Trial}(ht:t∈ts):Safe x t:=by
  have shape:=pr.1 t ht
  have s (r:Z4)(mem:r∈[lo t,hi t]):r∈directions ts:=List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,ht,mem⟩))
  have hl:=pr.2 _ (s _ (by simp : lo t ∈ [lo t,hi t]));have hu:=pr.2 _ (s _ (by simp : hi t ∈ [lo t,hi t]))
  simp only[evLo]at hl;simp only[evHi]at hu
  simp only[okShape,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]at shape
  exact ⟨shape.1,hl,by linarith⟩
theorem piv (x:Q4)(t:Trial)(s:Safe x t):(0≤ pivot x t ∧ pivot x t≤1) ∧ 2*x.at4 t.k*pivot x t=res x t:=by
  have l:=s.2.1;have u:=s.2.2
  by_cases z:2*x.at4 t.k=0
  · have eq:res x t=0:=by linarith
    simp[pivot,eq,z]
  · have p:0<2*x.at4 t.k:=lt_of_le_of_ne (l.trans u) (Ne.symm z)
    exact ⟨⟨div_nonneg l p.le,(div_le_iff₀ p).mpr (by simpa using u)⟩,by unfold pivot;rw[mul_comm (2*x.at4 t.k),div_mul_cancel₀ _ z]⟩
theorem occBox (x:Q4)(t:Trial)(s:Safe x t)(i:Fin 4):0≤ occ x t i ∧ occ x t i≤1:=by
  unfold occ;split_ifs <;> first|exact (piv x t s).1|norm_num
theorem occHalf (x:Q4)(t:Trial)(s:Safe x t):∑i:Fin 4,x.at4 i*occ x t i=size x/2:=by
  have h (i:Fin 4):x.at4 i*occ x t i=(if hit t i then x.at4 i else 0)+(if i=t.k then x.at4 i*pivot x t else 0):=by
    by_cases e:i=t.k
    · subst i;simp[occ,s.1]
    · by_cases f:hit t i <;> simp[occ,e,f]
  simp_rw[h];rw[Finset.sum_add_distrib,←evFull];simp
  have q:2*x.at4 t.k*pivot x t=size x-2*ev (full t) x:=(piv x t s).2
  linarith
theorem evNumer (x:Q4)(t:Trial)(s:Safe x t){i j:Fin 4}(ij:i≠j):
    ev (numer t i j) x=2*x.at4 t.k*occ x t i*occ x t j:=by
  have z:2*x.at4 t.k*pivot x t=res x t:=(piv x t s).2
  by_cases ei:i=t.k
  · subst i
    by_cases fj:hit t j
    · simpa [numer,occ,s.1,fj,Ne.symm ij,ij] using z.symm
    · simp [numer,occ,s.1,fj,Ne.symm ij]
  · by_cases ej:j=t.k
    · subst j
      by_cases fi:hit t i
      · simpa [numer,occ,s.1,fi,Ne.symm ij,ij] using z.symm
      · simp [numer,occ,s.1,fi,ij]
    · by_cases fi:hit t i <;> by_cases fj:hit t j <;> simp [numer,occ,fi,fj,ei,ej,Ne.symm ei,Ne.symm ej]
private def fold (ts:List Trial)(f:Trial→ℚ):ℚ:=(ts.map f).sum
theorem foldEq (ts:List Trial)(f:Trial→ℚ):fold ts f=∑i:Fin ts.length,f (ts.get i):=by
  unfold fold;conv_lhs=>rw[←List.ofFn_get ts,List.map_ofFn,List.sum_ofFn]
  rfl
theorem evCollect(g:Trial→ Z4)(ts:List Trial)(x:Q4):
    ev (collect g ts) x=fold ts (fun t=>(t.copies:ℚ)*ev (g t) x):=by
  induction ts with
  | nil=>simp[collect,fold]
  | cons t ts ih=>simp[collect,fold,ih]
theorem evDen (ts:List Trial)(x:Q4):ev (denom ts) x=∑i:Fin ts.length,weight x (ts.get i):=by
  simp[denom,evCollect,foldEq,weight]
end FourShore32

namespace FourShore32
theorem leaf000 : Covers ⟨⟨20,20,8,0⟩,⟨24,24,0,0⟩,⟨18,18,6,6⟩,⟨24,12,12,0⟩⟩ := Covers.leaf _ ([⟨1,1,10⟩,⟨2,0,4⟩,⟨2,2,2⟩,⟨4,0,5⟩,⟨4,1,3⟩,⟨9,1,4⟩,⟨10,0,2⟩,⟨12,1,2⟩] : List Trial) (by decide +kernel)
theorem leaf001 : Covers ⟨⟨80,56,56,0⟩,⟨96,48,48,0⟩,⟨68,68,44,12⟩,⟨80,80,32,0⟩⟩ := Covers.leaf _ ([⟨1,1,51⟩,⟨1,2,92⟩,⟨2,0,13⟩,⟨2,2,10⟩,⟨4,1,39⟩,⟨9,1,30⟩,⟨10,0,20⟩] : List Trial) (by decide +kernel)
theorem leaf002 : Covers ⟨⟨64,64,64,0⟩,⟨80,56,56,0⟩,⟨68,68,44,12⟩,⟨80,80,32,0⟩⟩ := Covers.leaf _ ([⟨1,1,120⟩,⟨1,2,172⟩,⟨2,0,246⟩,⟨2,2,98⟩,⟨4,0,10⟩,⟨4,1,132⟩,⟨9,2,85⟩,⟨10,2,64⟩,⟨12,0,98⟩] : List Trial) (by decide +kernel)
theorem leaf003 : Covers ⟨⟨36,36,12,12⟩,⟨34,34,22,6⟩,⟨40,40,16,0⟩,⟨48,24,24,0⟩⟩ := Covers.leaf _ ([⟨1,1,30⟩,⟨1,2,78⟩,⟨2,0,42⟩,⟨4,1,24⟩,⟨9,1,20⟩,⟨9,2,21⟩,⟨10,0,12⟩,⟨10,2,20⟩,⟨12,1,10⟩] : List Trial) (by decide +kernel)
theorem leaf004 : Covers ⟨⟨34,34,22,6⟩,⟨36,36,12,12⟩,⟨36,24,24,12⟩,⟨48,24,24,0⟩⟩ := Covers.leaf _ ([⟨1,1,50⟩,⟨1,2,92⟩,⟨2,0,13⟩,⟨2,2,10⟩,⟨4,1,28⟩,⟨9,1,31⟩,⟨10,0,19⟩,⟨10,2,12⟩] : List Trial) (by decide +kernel)
theorem leaf005 : Covers ⟨⟨80,56,56,0⟩,⟨96,48,48,0⟩,⟨68,68,44,12⟩,⟨72,48,48,24⟩⟩ := Covers.leaf _ ([⟨1,1,16⟩,⟨1,2,23⟩,⟨2,0,1⟩,⟨4,1,11⟩,⟨9,1,6⟩,⟨9,2,1⟩,⟨10,0,5⟩,⟨12,1,1⟩] : List Trial) (by decide +kernel)
theorem leaf006 : Covers ⟨⟨264,264,216,24⟩,⟨272,272,176,48⟩,⟨272,224,224,48⟩,⟨320,224,224,0⟩⟩ := Covers.leaf _ ([⟨1,1,36⟩,⟨1,2,90⟩,⟨2,0,12⟩,⟨2,2,32⟩,⟨4,1,23⟩,⟨9,1,32⟩,⟨10,0,21⟩,⟨12,1,11⟩] : List Trial) (by decide +kernel)
theorem leaf007 : Covers ⟨⟨256,256,256,0⟩,⟨264,264,216,24⟩,⟨272,224,224,48⟩,⟨320,224,224,0⟩⟩ := Covers.leaf _ ([⟨1,1,8⟩,⟨1,2,75⟩,⟨2,0,38⟩,⟨2,2,6⟩,⟨4,1,47⟩,⟨9,1,24⟩,⟨10,0,22⟩,⟨12,0,17⟩,⟨12,1,19⟩] : List Trial) (by decide +kernel)
theorem leaf008 : Covers ⟨⟨144,96,96,48⟩,⟨136,112,112,24⟩,⟨160,112,112,0⟩,⟨136,136,88,24⟩⟩ := Covers.leaf _ ([⟨1,1,20⟩,⟨1,2,18⟩,⟨4,1,5⟩,⟨9,1,3⟩,⟨9,2,8⟩,⟨10,2,7⟩,⟨12,1,4⟩] : List Trial) (by decide +kernel)
theorem leaf009 : Covers ⟨⟨128,128,80,48⟩,⟨144,144,48,48⟩,⟨136,136,88,24⟩,⟨144,96,96,48⟩⟩ := Covers.leaf _ ([⟨1,1,175⟩,⟨1,2,232⟩,⟨2,0,106⟩,⟨4,1,85⟩,⟨9,1,45⟩,⟨9,2,135⟩,⟨10,2,168⟩,⟨12,0,27⟩,⟨12,1,50⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf010 : Covers ⟨⟨1088,896,704,384⟩,⟨1024,1024,640,384⟩,⟨1120,928,736,288⟩,⟨992,992,800,288⟩⟩ := Covers.leaf _ ([⟨1,1,182⟩,⟨1,2,136⟩,⟨2,0,96⟩,⟨2,2,159⟩,⟨4,0,32⟩,⟨9,1,10⟩,⟨9,2,147⟩,⟨10,0,32⟩,⟨10,2,142⟩,⟨12,0,58⟩,⟨12,1,30⟩] : List Trial) (by decide +kernel)
theorem leaf011 : Covers ⟨⟨2144,1760,1568,672⟩,⟨2304,1536,1536,768⟩,⟨2176,1792,1408,768⟩,⟨2240,1856,1472,576⟩⟩ := Covers.leaf _ ([⟨1,1,9⟩,⟨1,2,9⟩,⟨4,1,2⟩,⟨9,1,3⟩,⟨9,2,2⟩,⟨10,2,3⟩,⟨12,1,3⟩] : List Trial) (by decide +kernel)
theorem leaf012 : Covers ⟨⟨1984,1984,1600,576⟩,⟨2144,1760,1568,672⟩,⟨2176,1792,1408,768⟩,⟨2240,1856,1472,576⟩⟩ := Covers.leaf _ ([⟨1,1,184⟩,⟨1,2,193⟩,⟨2,0,93⟩,⟨2,2,136⟩,⟨9,1,20⟩,⟨9,2,149⟩,⟨10,0,17⟩,⟨10,2,146⟩,⟨12,0,38⟩,⟨12,1,48⟩] : List Trial) (by decide +kernel)
theorem leaf013 : Covers ⟨⟨544,544,352,96⟩,⟨560,464,368,144⟩,⟨496,496,400,144⟩,⟨512,512,320,192⟩⟩ := Covers.leaf _ ([⟨1,1,112⟩,⟨1,2,158⟩,⟨2,0,160⟩,⟨2,2,169⟩,⟨4,0,18⟩,⟨9,1,8⟩,⟨9,2,148⟩,⟨10,0,42⟩,⟨10,2,132⟩,⟨12,0,53⟩,⟨12,1,26⟩] : List Trial) (by decide +kernel)
theorem leaf014 : Covers ⟨⟨1088,896,704,384⟩,⟨1024,1024,640,384⟩,⟨1024,832,832,384⟩,⟨992,992,800,288⟩⟩ := Covers.leaf _ ([⟨1,1,225⟩,⟨1,2,221⟩,⟨2,0,47⟩,⟨2,2,118⟩,⟨9,1,51⟩,⟨9,2,128⟩,⟨10,2,143⟩,⟨12,0,17⟩,⟨12,1,75⟩] : List Trial) (by decide +kernel)
theorem leaf015 : Covers ⟨⟨2144,1760,1568,672⟩,⟨2304,1536,1536,768⟩,⟨2176,1792,1408,768⟩,⟨2048,1664,1664,768⟩⟩ := Covers.leaf _ ([⟨1,1,71⟩,⟨1,2,65⟩,⟨4,1,16⟩,⟨9,1,12⟩,⟨9,2,33⟩,⟨10,2,32⟩,⟨12,1,26⟩] : List Trial) (by decide +kernel)
theorem leaf016 : Covers ⟨⟨1984,1984,1600,576⟩,⟨2144,1760,1568,672⟩,⟨2176,1792,1408,768⟩,⟨2048,1664,1664,768⟩⟩ := Covers.leaf _ ([⟨1,1,55⟩,⟨1,2,58⟩,⟨2,0,12⟩,⟨2,2,28⟩,⟨9,1,15⟩,⟨9,2,30⟩,⟨10,2,33⟩,⟨12,0,2⟩,⟨12,1,22⟩] : List Trial) (by decide +kernel)
theorem leaf017 : Covers ⟨⟨2048,1856,1472,768⟩,⟨2048,2048,1280,768⟩,⟨1920,1920,1536,768⟩,⟨1984,1984,1600,576⟩⟩ := Covers.leaf _ ([⟨1,1,30⟩,⟨1,2,50⟩,⟨2,0,35⟩,⟨2,2,35⟩,⟨9,1,1⟩,⟨9,2,48⟩,⟨10,2,39⟩,⟨12,1,17⟩] : List Trial) (by decide +kernel)
theorem leaf018 : Covers ⟨⟨4032,3648,3264,1344⟩,⟨4096,3328,3328,1536⟩,⟨4096,3712,2944,1536⟩,⟨3840,3840,3072,1536⟩⟩ := Covers.leaf _ ([⟨1,1,154⟩,⟨1,2,247⟩,⟨2,0,83⟩,⟨2,2,95⟩,⟨4,1,29⟩,⟨9,1,93⟩,⟨9,2,85⟩,⟨10,0,23⟩,⟨10,2,84⟩,⟨12,1,131⟩] : List Trial) (by decide +kernel)
theorem leaf019 : Covers ⟨⟨3968,3968,3200,1152⟩,⟨4032,3648,3264,1344⟩,⟨4096,3712,2944,1536⟩,⟨3840,3840,3072,1536⟩⟩ := Covers.leaf _ ([⟨1,1,109⟩,⟨1,2,192⟩,⟨2,0,141⟩,⟨2,2,165⟩,⟨4,1,7⟩,⟨9,1,14⟩,⟨9,2,145⟩,⟨10,0,43⟩,⟨10,2,113⟩,⟨12,0,43⟩,⟨12,1,52⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf020 : Covers ⟨⟨7936,7168,6400,3072⟩,⟨7680,7680,6144,3072⟩,⟨8064,7296,6528,2688⟩,⟨7552,7552,6784,2688⟩⟩ := Covers.leaf _ ([⟨1,1,645⟩,⟨1,2,609⟩,⟨2,0,371⟩,⟨2,2,674⟩,⟨4,0,109⟩,⟨9,1,84⟩,⟨9,2,550⟩,⟨10,0,118⟩,⟨10,2,540⟩,⟨12,0,220⟩,⟨12,1,177⟩] : List Trial) (by decide +kernel)
theorem leaf021 : Covers ⟨⟨15744,14208,13440,5760⟩,⟨16384,13312,13312,6144⟩,⟨15872,14336,12800,6144⟩,⟨16128,14592,13056,5376⟩⟩ := Covers.leaf _ ([⟨1,1,62⟩,⟨1,2,64⟩,⟨4,1,27⟩,⟨9,1,26⟩,⟨9,2,19⟩,⟨10,2,28⟩,⟨12,1,30⟩] : List Trial) (by decide +kernel)
theorem leaf022 : Covers ⟨⟨15104,15104,13568,5376⟩,⟨15744,14208,13440,5760⟩,⟨15872,14336,12800,6144⟩,⟨16128,14592,13056,5376⟩⟩ := Covers.leaf _ ([⟨1,1,719⟩,⟨1,2,748⟩,⟨2,0,325⟩,⟨2,2,610⟩,⟨9,1,78⟩,⟨9,2,604⟩,⟨10,0,46⟩,⟨10,2,604⟩,⟨12,0,150⟩,⟨12,1,212⟩] : List Trial) (by decide +kernel)
theorem leaf023 : Covers ⟨⟨3968,3968,3200,1152⟩,⟨4032,3648,3264,1344⟩,⟨3776,3776,3392,1344⟩,⟨3840,3840,3072,1536⟩⟩ := Covers.leaf _ ([⟨1,1,105⟩,⟨1,2,157⟩,⟨2,0,150⟩,⟨2,2,145⟩,⟨4,0,19⟩,⟨4,1,27⟩,⟨9,1,10⟩,⟨9,2,147⟩,⟨10,0,38⟩,⟨10,2,133⟩,⟨12,0,56⟩,⟨12,1,35⟩] : List Trial) (by decide +kernel)
theorem leaf024 : Covers ⟨⟨7936,7168,6400,3072⟩,⟨7680,7680,6144,3072⟩,⟨7680,6912,6912,3072⟩,⟨7552,7552,6784,2688⟩⟩ := Covers.leaf _ ([⟨1,1,200⟩,⟨1,2,209⟩,⟨2,0,51⟩,⟨2,2,144⟩,⟨9,1,57⟩,⟨9,2,118⟩,⟨10,2,144⟩,⟨12,0,26⟩,⟨12,1,76⟩] : List Trial) (by decide +kernel)
theorem leaf025 : Covers ⟨⟨15744,14208,13440,5760⟩,⟨16384,13312,13312,6144⟩,⟨15872,14336,12800,6144⟩,⟨15360,13824,13824,6144⟩⟩ := Covers.leaf _ ([⟨1,1,1040⟩,⟨1,2,889⟩,⟨4,1,466⟩,⟨9,1,200⟩,⟨9,2,502⟩,⟨10,2,591⟩,⟨12,0,100⟩,⟨12,1,307⟩] : List Trial) (by decide +kernel)
theorem leaf026 : Covers ⟨⟨15104,15104,13568,5376⟩,⟨15744,14208,13440,5760⟩,⟨15872,14336,12800,6144⟩,⟨15360,13824,13824,6144⟩⟩ := Covers.leaf _ ([⟨1,1,806⟩,⟨1,2,876⟩,⟨2,0,192⟩,⟨2,2,542⟩,⟨9,1,242⟩,⟨9,2,490⟩,⟨10,2,535⟩,⟨12,0,24⟩,⟨12,1,390⟩] : List Trial) (by decide +kernel)
theorem leaf027 : Covers ⟨⟨7424,7424,6656,3072⟩,⟨7680,7680,6144,3072⟩,⟨7680,6912,6912,3072⟩,⟨7552,7552,6784,2688⟩⟩ := Covers.leaf _ ([⟨1,1,5116⟩,⟨1,2,6250⟩,⟨2,0,2960⟩,⟨2,2,1153⟩,⟨4,1,3586⟩,⟨9,1,1202⟩,⟨9,2,4358⟩,⟨10,2,5129⟩,⟨12,0,1261⟩,⟨12,1,1753⟩] : List Trial) (by decide +kernel)
theorem leaf028 : Covers ⟨⟨60416,57344,54272,24576⟩,⟨59392,59392,53248,24576⟩,⟨60928,57856,54784,23040⟩,⟨58880,58880,55808,23040⟩⟩ := Covers.leaf _ ([⟨1,1,152⟩,⟨1,2,158⟩,⟨2,0,91⟩,⟨2,2,174⟩,⟨4,0,24⟩,⟨9,1,26⟩,⟨9,2,133⟩,⟨10,0,28⟩,⟨10,2,133⟩,⟨12,0,53⟩,⟨12,1,51⟩] : List Trial) (by decide +kernel)
theorem leaf029 : Covers ⟨⟨120320,114176,111104,47616⟩,⟨122880,110592,110592,49152⟩,⟨120832,114688,108544,49152⟩,⟨121856,115712,109568,46080⟩⟩ := Covers.leaf _ ([⟨1,1,230⟩,⟨1,2,241⟩,⟨4,1,132⟩,⟨9,1,106⟩,⟨9,2,76⟩,⟨10,2,114⟩,⟨12,1,125⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf030 : Covers ⟨⟨117760,117760,111616,46080⟩,⟨120320,114176,111104,47616⟩,⟨120832,114688,108544,49152⟩,⟨121856,115712,109568,46080⟩⟩ := Covers.leaf _ ([⟨1,1,146⟩,⟨1,2,193⟩,⟨2,0,95⟩,⟨2,2,167⟩,⟨9,1,38⟩,⟨9,2,126⟩,⟨10,0,22⟩,⟨10,2,131⟩,⟨12,0,42⟩,⟨12,1,65⟩] : List Trial) (by decide +kernel)
theorem leaf031 : Covers ⟨⟨30208,30208,27136,10752⟩,⟨30464,28928,27392,11520⟩,⟨29440,29440,27904,11520⟩,⟨29696,29696,26624,12288⟩⟩ := Covers.leaf _ ([⟨1,1,102⟩,⟨1,2,156⟩,⟨2,0,145⟩,⟨2,2,132⟩,⟨4,0,19⟩,⟨4,1,45⟩,⟨9,1,10⟩,⟨9,2,147⟩,⟨10,0,35⟩,⟨10,2,134⟩,⟨12,0,58⟩,⟨12,1,39⟩] : List Trial) (by decide +kernel)
theorem leaf032 : Covers ⟨⟨60416,57344,54272,24576⟩,⟨59392,59392,53248,24576⟩,⟨59392,56320,56320,24576⟩,⟨58880,58880,55808,23040⟩⟩ := Covers.leaf _ ([⟨1,1,190⟩,⟨1,2,207⟩,⟨2,0,51⟩,⟨2,2,153⟩,⟨9,1,60⟩,⟨9,2,117⟩,⟨10,2,140⟩,⟨12,0,21⟩,⟨12,1,86⟩] : List Trial) (by decide +kernel)
theorem leaf033 : Covers ⟨⟨120320,114176,111104,47616⟩,⟨122880,110592,110592,49152⟩,⟨120832,114688,108544,49152⟩,⟨118784,112640,112640,49152⟩⟩ := Covers.leaf _ ([⟨1,1,990⟩,⟨1,2,837⟩,⟨4,1,561⟩,⟨9,1,206⟩,⟨9,2,497⟩,⟨10,2,586⟩,⟨12,0,102⟩,⟨12,1,316⟩] : List Trial) (by decide +kernel)
theorem leaf034 : Covers ⟨⟨117760,117760,111616,46080⟩,⟨120320,114176,111104,47616⟩,⟨120832,114688,108544,49152⟩,⟨118784,112640,112640,49152⟩⟩ := Covers.leaf _ ([⟨1,1,193⟩,⟨1,2,213⟩,⟨2,0,47⟩,⟨2,2,147⟩,⟨9,1,61⟩,⟨9,2,122⟩,⟨10,2,134⟩,⟨12,0,5⟩,⟨12,1,102⟩] : List Trial) (by decide +kernel)
theorem leaf035 : Covers ⟨⟨58368,58368,55296,24576⟩,⟨59392,59392,53248,24576⟩,⟨59392,56320,56320,24576⟩,⟨58880,58880,55808,23040⟩⟩ := Covers.leaf _ ([⟨1,1,157⟩,⟨1,2,190⟩,⟨2,0,90⟩,⟨2,2,43⟩,⟨4,1,116⟩,⟨9,1,36⟩,⟨9,2,136⟩,⟨10,2,158⟩,⟨12,0,41⟩,⟨12,1,56⟩] : List Trial) (by decide +kernel)
theorem leaf036 : Covers ⟨⟨116224,116224,113152,47616⟩,⟨117760,117760,111616,46080⟩,⟨116736,116736,110592,49152⟩,⟨118784,112640,112640,49152⟩⟩ := Covers.leaf _ ([⟨1,1,146⟩,⟨1,2,142⟩,⟨2,0,81⟩,⟨4,0,51⟩,⟨4,1,176⟩,⟨9,1,50⟩,⟨9,2,107⟩,⟨10,0,39⟩,⟨10,2,112⟩,⟨12,0,55⟩,⟨12,1,64⟩] : List Trial) (by decide +kernel)
theorem leaf037 : Covers ⟨⟨233472,227328,227328,98304⟩,⟨237568,225280,225280,98304⟩,⟨232448,232448,226304,95232⟩,⟨233472,233472,221184,98304⟩⟩ := Covers.leaf _ ([⟨1,1,178⟩,⟨1,2,239⟩,⟨2,0,27⟩,⟨4,1,155⟩,⟨9,1,116⟩,⟨9,2,60⟩,⟨10,0,27⟩,⟨10,2,81⟩,⟨12,1,142⟩] : List Trial) (by decide +kernel)
theorem leaf038 : Covers ⟨⟨229376,229376,229376,98304⟩,⟨233472,227328,227328,98304⟩,⟨232448,232448,226304,95232⟩,⟨233472,233472,221184,98304⟩⟩ := Covers.leaf _ ([⟨1,1,88⟩,⟨1,2,146⟩,⟨2,0,144⟩,⟨2,2,73⟩,⟨4,0,33⟩,⟨4,1,112⟩,⟨9,1,21⟩,⟨9,2,133⟩,⟨10,0,42⟩,⟨10,2,122⟩,⟨12,0,63⟩,⟨12,1,47⟩] : List Trial) (by decide +kernel)
theorem leaf039 : Covers ⟨⟨560,464,368,144⟩,⟨544,544,352,96⟩,⟨496,496,400,144⟩,⟨544,448,448,96⟩⟩ := Covers.leaf _ ([⟨1,1,89⟩,⟨1,2,220⟩,⟨2,0,184⟩,⟨2,2,114⟩,⟨4,1,12⟩,⟨9,1,43⟩,⟨9,2,138⟩,⟨10,0,7⟩,⟨10,2,138⟩,⟨12,0,14⟩,⟨12,1,66⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf040 : Covers ⟨⟨1072,880,784,336⟩,⟨1152,768,768,384⟩,⟨1120,928,736,288⟩,⟨1088,896,896,192⟩⟩ := Covers.leaf _ ([⟨1,1,9⟩,⟨1,2,9⟩,⟨4,1,2⟩,⟨9,1,3⟩,⟨9,2,2⟩,⟨10,2,2⟩,⟨12,1,4⟩] : List Trial) (by decide +kernel)
theorem leaf041 : Covers ⟨⟨992,992,800,288⟩,⟨1072,880,784,336⟩,⟨1120,928,736,288⟩,⟨1088,896,896,192⟩⟩ := Covers.leaf _ ([⟨1,1,128⟩,⟨1,2,242⟩,⟨2,0,117⟩,⟨2,2,143⟩,⟨9,1,82⟩,⟨9,2,73⟩,⟨10,0,41⟩,⟨10,2,70⟩,⟨12,0,32⟩,⟨12,1,97⟩] : List Trial) (by decide +kernel)
theorem leaf042 : Covers ⟨⟨1072,880,784,336⟩,⟨992,992,800,288⟩,⟨1024,832,832,384⟩,⟨1088,896,896,192⟩⟩ := Covers.leaf _ ([⟨1,1,194⟩,⟨1,2,292⟩,⟨2,0,40⟩,⟨4,1,111⟩,⟨9,1,130⟩,⟨9,2,39⟩,⟨10,0,32⟩,⟨10,2,34⟩,⟨12,1,152⟩] : List Trial) (by decide +kernel)
theorem leaf043 : Covers ⟨⟨1152,768,768,384⟩,⟨1072,880,784,336⟩,⟨1024,832,832,384⟩,⟨1088,896,896,192⟩⟩ := Covers.leaf _ ([⟨1,1,299⟩,⟨1,2,253⟩,⟨4,1,79⟩,⟨9,2,183⟩,⟨10,2,157⟩,⟨12,1,53⟩] : List Trial) (by decide +kernel)
theorem leaf044 : Covers ⟨⟨992,896,896,288⟩,⟨1088,896,896,192⟩,⟨1024,832,832,384⟩,⟨992,992,800,288⟩⟩ := Covers.leaf _ ([⟨1,1,216⟩,⟨1,2,278⟩,⟨2,2,21⟩,⟨4,1,124⟩,⟨9,1,133⟩,⟨9,2,20⟩,⟨10,0,40⟩,⟨10,2,35⟩,⟨12,0,27⟩,⟨12,1,130⟩] : List Trial) (by decide +kernel)
theorem leaf045 : Covers ⟨⟨7936,7552,6784,2304⟩,⟨7936,7936,6400,2304⟩,⟨8064,7296,6528,2688⟩,⟨7552,7552,6784,2688⟩⟩ := Covers.leaf _ ([⟨1,1,114⟩,⟨1,2,169⟩,⟨2,0,159⟩,⟨2,2,163⟩,⟨9,2,168⟩,⟨10,2,186⟩,⟨12,0,53⟩,⟨12,1,12⟩] : List Trial) (by decide +kernel)
theorem leaf046 : Covers ⟨⟨15488,14720,13952,4992⟩,⟨15872,14336,14336,4608⟩,⟨15872,15104,13568,4608⟩,⟨16128,14592,13056,5376⟩⟩ := Covers.leaf _ ([⟨1,1,66⟩,⟨1,2,55⟩,⟨2,2,33⟩,⟨9,1,10⟩,⟨9,2,35⟩,⟨10,2,34⟩,⟨12,1,22⟩] : List Trial) (by decide +kernel)
theorem leaf047 : Covers ⟨⟨15104,15104,13568,5376⟩,⟨15488,14720,13952,4992⟩,⟨15872,15104,13568,4608⟩,⟨16128,14592,13056,5376⟩⟩ := Covers.leaf _ ([⟨1,1,112⟩,⟨1,2,164⟩,⟨2,0,162⟩,⟨2,2,169⟩,⟨9,2,163⟩,⟨10,2,190⟩,⟨12,0,65⟩] : List Trial) (by decide +kernel)
theorem leaf048 : Covers ⟨⟨7872,7104,6720,2880⟩,⟨8192,6656,6656,3072⟩,⟨8064,7296,6528,2688⟩,⟨7936,7168,7168,2304⟩⟩ := Covers.leaf _ ([⟨1,1,61⟩,⟨1,2,65⟩,⟨4,1,29⟩,⟨9,1,27⟩,⟨9,2,18⟩,⟨10,0,1⟩,⟨10,2,24⟩,⟨12,1,31⟩] : List Trial) (by decide +kernel)
theorem leaf049 : Covers ⟨⟨15488,14720,13952,4992⟩,⟨15872,14336,14336,4608⟩,⟨15744,14208,13440,5760⟩,⟨16128,14592,13056,5376⟩⟩ := Covers.leaf _ ([⟨1,1,66⟩,⟨1,2,55⟩,⟨2,2,33⟩,⟨9,1,10⟩,⟨9,2,35⟩,⟨10,2,34⟩,⟨12,1,22⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf050 : Covers ⟨⟨15104,15104,13568,5376⟩,⟨15488,14720,13952,4992⟩,⟨15744,14208,13440,5760⟩,⟨16128,14592,13056,5376⟩⟩ := Covers.leaf _ ([⟨1,1,4121⟩,⟨1,2,6673⟩,⟨2,0,3484⟩,⟨2,2,5235⟩,⟨9,1,2002⟩,⟨9,2,3090⟩,⟨10,0,904⟩,⟨10,2,3610⟩,⟨12,0,1433⟩,⟨12,1,2217⟩] : List Trial) (by decide +kernel)
theorem leaf051 : Covers ⟨⟨7872,7104,6720,2880⟩,⟨7552,7552,6784,2688⟩,⟨7680,6912,6912,3072⟩,⟨7936,7168,7168,2304⟩⟩ := Covers.leaf _ ([⟨1,1,714⟩,⟨1,2,1050⟩,⟨2,0,149⟩,⟨2,2,12⟩,⟨4,1,530⟩,⟨9,1,512⟩,⟨9,2,187⟩,⟨10,0,108⟩,⟨10,2,242⟩,⟨12,1,593⟩] : List Trial) (by decide +kernel)
theorem leaf052 : Covers ⟨⟨31744,27136,27136,12288⟩,⟨32768,26624,26624,12288⟩,⟨32256,27648,27648,10752⟩,⟨31488,28416,26880,11520⟩⟩ := Covers.leaf _ ([⟨1,1,15⟩,⟨1,2,17⟩,⟨4,1,7⟩,⟨9,1,8⟩,⟨9,2,3⟩,⟨10,0,1⟩,⟨10,2,5⟩,⟨12,1,9⟩] : List Trial) (by decide +kernel)
theorem leaf053 : Covers ⟨⟨30720,27648,27648,12288⟩,⟨31744,27136,27136,12288⟩,⟨32256,27648,27648,10752⟩,⟨31488,28416,26880,11520⟩⟩ := Covers.leaf _ ([⟨1,1,69⟩,⟨1,2,53⟩,⟨4,1,30⟩,⟨9,2,46⟩,⟨10,2,37⟩,⟨12,1,21⟩] : List Trial) (by decide +kernel)
theorem leaf054 : Covers ⟨⟨15872,14336,14336,4608⟩,⟨16128,13824,13824,5376⟩,⟨15744,14208,13440,5760⟩,⟨15360,13824,13824,6144⟩⟩ := Covers.leaf _ ([⟨1,1,230⟩,⟨1,2,198⟩,⟨2,2,18⟩,⟨4,1,180⟩,⟨9,1,39⟩,⟨9,2,72⟩,⟨10,0,76⟩,⟨10,2,92⟩,⟨12,0,118⟩] : List Trial) (by decide +kernel)
theorem leaf055 : Covers ⟨⟨7552,7168,7168,2688⟩,⟨7936,7168,7168,2304⟩,⟨7680,6912,6912,3072⟩,⟨7552,7552,6784,2688⟩⟩ := Covers.leaf _ ([⟨1,1,7716⟩,⟨1,2,6798⟩,⟨2,2,829⟩,⟨4,1,4426⟩,⟨9,1,108⟩,⟨9,2,4879⟩,⟨10,0,2333⟩,⟨10,2,1877⟩,⟨12,0,102⟩,⟨12,1,3700⟩] : List Trial) (by decide +kernel)
theorem leaf056 : Covers ⟨⟨30464,28928,27392,11520⟩,⟨30208,30208,27136,10752⟩,⟨29440,29440,27904,11520⟩,⟨30208,28672,28672,10752⟩⟩ := Covers.leaf _ ([⟨1,1,86⟩,⟨1,2,193⟩,⟨2,0,157⟩,⟨2,2,149⟩,⟨4,1,19⟩,⟨9,1,36⟩,⟨9,2,129⟩,⟨10,0,20⟩,⟨10,2,134⟩,⟨12,0,41⟩,⟨12,1,61⟩] : List Trial) (by decide +kernel)
theorem leaf057 : Covers ⟨⟨60160,57088,55552,23808⟩,⟨61440,55296,55296,24576⟩,⟨60928,57856,54784,23040⟩,⟨60416,57344,57344,21504⟩⟩ := Covers.leaf _ ([⟨1,1,57⟩,⟨1,2,61⟩,⟨4,1,34⟩,⟨9,1,26⟩,⟨9,2,19⟩,⟨10,0,1⟩,⟨10,2,27⟩,⟨12,1,31⟩] : List Trial) (by decide +kernel)
theorem leaf058 : Covers ⟨⟨58880,58880,55808,23040⟩,⟨60160,57088,55552,23808⟩,⟨60928,57856,54784,23040⟩,⟨60416,57344,57344,21504⟩⟩ := Covers.leaf _ ([⟨1,1,29⟩,⟨1,2,53⟩,⟨2,0,25⟩,⟨2,2,45⟩,⟨9,1,19⟩,⟨9,2,19⟩,⟨10,0,12⟩,⟨10,2,21⟩,⟨12,0,12⟩,⟨12,1,21⟩] : List Trial) (by decide +kernel)
theorem leaf059 : Covers ⟨⟨60160,57088,55552,23808⟩,⟨58880,58880,55808,23040⟩,⟨59392,56320,56320,24576⟩,⟨60416,57344,57344,21504⟩⟩ := Covers.leaf _ ([⟨1,1,166⟩,⟨1,2,250⟩,⟨2,0,37⟩,⟨2,2,25⟩,⟨4,1,127⟩,⟨9,1,128⟩,⟨9,2,45⟩,⟨10,0,31⟩,⟨10,2,64⟩,⟨12,1,150⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf060 : Covers ⟨⟨121856,112640,112640,46080⟩,⟨122880,110592,110592,49152⟩,⟨120320,114176,111104,47616⟩,⟨118784,112640,112640,49152⟩⟩ := Covers.leaf _ ([⟨1,1,1067⟩,⟨1,2,795⟩,⟨4,1,535⟩,⟨9,2,737⟩,⟨10,2,623⟩,⟨12,1,340⟩] : List Trial) (by decide +kernel)
theorem leaf061 : Covers ⟨⟨120832,114688,114688,43008⟩,⟨121856,112640,112640,46080⟩,⟨120320,114176,111104,47616⟩,⟨118784,112640,112640,49152⟩⟩ := Covers.leaf _ ([⟨1,1,211⟩,⟨1,2,190⟩,⟨2,2,47⟩,⟨4,1,163⟩,⟨9,1,47⟩,⟨9,2,68⟩,⟨10,0,90⟩,⟨10,2,72⟩,⟨12,0,119⟩,⟨12,1,16⟩] : List Trial) (by decide +kernel)
theorem leaf062 : Covers ⟨⟨58880,57344,57344,23040⟩,⟨60416,57344,57344,21504⟩,⟨59392,56320,56320,24576⟩,⟨58880,58880,55808,23040⟩⟩ := Covers.leaf _ ([⟨1,1,120⟩,⟨1,2,244⟩,⟨2,0,68⟩,⟨2,2,37⟩,⟨4,1,137⟩,⟨9,1,132⟩,⟨9,2,26⟩,⟨10,0,52⟩,⟨10,2,49⟩,⟨12,0,29⟩,⟨12,1,130⟩] : List Trial) (by decide +kernel)
theorem leaf063 : Covers ⟨⟨116224,116224,113152,47616⟩,⟨117760,117760,111616,46080⟩,⟨117760,114688,114688,46080⟩,⟨118784,112640,112640,49152⟩⟩ := Covers.leaf _ ([⟨1,1,466⟩,⟨1,2,896⟩,⟨2,0,414⟩,⟨2,2,53⟩,⟨4,1,568⟩,⟨9,1,372⟩,⟨9,2,338⟩,⟨10,0,49⟩,⟨10,2,436⟩,⟨12,0,41⟩,⟨12,1,463⟩] : List Trial) (by decide +kernel)
theorem leaf064 : Covers ⟨⟨233472,227328,227328,98304⟩,⟨237568,225280,225280,98304⟩,⟨232448,232448,226304,95232⟩,⟨235520,229376,229376,92160⟩⟩ := Covers.leaf _ ([⟨1,1,177⟩,⟨1,2,239⟩,⟨2,0,11⟩,⟨4,1,174⟩,⟨9,1,121⟩,⟨9,2,36⟩,⟨10,0,65⟩,⟨10,2,40⟩,⟨12,0,23⟩,⟨12,1,138⟩] : List Trial) (by decide +kernel)
theorem leaf065 : Covers ⟨⟨229376,229376,229376,98304⟩,⟨233472,227328,227328,98304⟩,⟨232448,232448,226304,95232⟩,⟨235520,229376,229376,92160⟩⟩ := Covers.leaf _ ([⟨1,1,21⟩,⟨1,2,408⟩,⟨2,0,765⟩,⟨2,2,201⟩,⟨4,0,475⟩,⟨4,1,520⟩,⟨9,1,406⟩,⟨9,2,231⟩,⟨10,0,204⟩,⟨10,2,276⟩,⟨12,0,134⟩,⟨12,1,453⟩] : List Trial) (by decide +kernel)
theorem leaf066 : Covers ⟨⟨1024,1024,832,192⟩,⟨1088,1088,704,192⟩,⟨1056,1056,864,96⟩,⟨1088,896,896,192⟩⟩ := Covers.leaf _ ([⟨1,1,11⟩,⟨1,2,16⟩,⟨2,0,7⟩,⟨2,2,3⟩,⟨4,1,4⟩,⟨9,1,4⟩,⟨9,2,7⟩,⟨10,2,7⟩,⟨12,1,5⟩] : List Trial) (by decide +kernel)
theorem leaf067 : Covers ⟨⟨2016,2016,1824,288⟩,⟨2112,2112,1728,192⟩,⟨2048,2048,1664,384⟩,⟨2176,1792,1792,384⟩⟩ := Covers.leaf _ ([⟨1,1,9⟩,⟨1,2,16⟩,⟨2,0,8⟩,⟨4,1,8⟩,⟨9,1,5⟩,⟨9,2,6⟩,⟨10,2,6⟩,⟨12,1,6⟩] : List Trial) (by decide +kernel)
theorem leaf068 : Covers ⟨⟨4096,3712,3712,768⟩,⟨4352,3584,3584,768⟩,⟨4032,4032,3648,576⟩,⟨4096,4096,3328,768⟩⟩ := Covers.leaf _ ([⟨1,1,13⟩,⟨1,2,18⟩,⟨2,0,2⟩,⟨4,1,8⟩,⟨9,1,7⟩,⟨9,2,4⟩,⟨10,0,1⟩,⟨10,2,4⟩,⟨12,1,8⟩] : List Trial) (by decide +kernel)
theorem leaf069 : Covers ⟨⟨3840,3840,3840,768⟩,⟨4096,3712,3712,768⟩,⟨4032,4032,3648,576⟩,⟨4096,4096,3328,768⟩⟩ := Covers.leaf _ ([⟨1,1,24⟩,⟨1,2,36⟩,⟨2,0,40⟩,⟨2,2,17⟩,⟨4,0,10⟩,⟨4,1,32⟩,⟨9,1,4⟩,⟨9,2,30⟩,⟨10,0,14⟩,⟨10,2,28⟩,⟨12,0,16⟩,⟨12,1,6⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf070 : Covers ⟨⟨2016,2016,1824,288⟩,⟨2112,2112,1728,192⟩,⟨2112,1920,1920,192⟩,⟨2176,1792,1792,384⟩⟩ := Covers.leaf _ ([⟨1,1,35⟩,⟨1,2,66⟩,⟨2,0,31⟩,⟨2,2,1⟩,⟨4,1,30⟩,⟨9,1,22⟩,⟨9,2,23⟩,⟨10,2,25⟩,⟨12,1,24⟩] : List Trial) (by decide +kernel)
theorem leaf071 : Covers ⟨⟨4096,3712,3712,768⟩,⟨4352,3584,3584,768⟩,⟨4032,4032,3648,576⟩,⟨4224,3840,3840,384⟩⟩ := Covers.leaf _ ([⟨1,1,11⟩,⟨1,2,19⟩,⟨2,0,2⟩,⟨4,1,8⟩,⟨9,1,8⟩,⟨9,2,2⟩,⟨10,0,2⟩,⟨10,2,1⟩,⟨12,1,9⟩] : List Trial) (by decide +kernel)
theorem leaf072 : Covers ⟨⟨3840,3840,3840,768⟩,⟨4096,3712,3712,768⟩,⟨4032,4032,3648,576⟩,⟨4224,3840,3840,384⟩⟩ := Covers.leaf _ ([⟨1,1,1⟩,⟨1,2,26⟩,⟨2,0,55⟩,⟨2,2,11⟩,⟨4,0,36⟩,⟨4,1,31⟩,⟨9,1,25⟩,⟨9,2,16⟩,⟨10,0,6⟩,⟨10,2,18⟩,⟨12,0,6⟩,⟨12,1,26⟩] : List Trial) (by decide +kernel)
theorem leaf073 : Covers ⟨⟨1024,1024,1024,0⟩,⟨1056,960,960,96⟩,⟨1056,1056,864,96⟩,⟨960,960,960,192⟩⟩ := Covers.leaf _ ([⟨1,1,7⟩,⟨1,2,49⟩,⟨2,0,46⟩,⟨2,2,32⟩,⟨4,1,31⟩,⟨9,1,8⟩,⟨9,2,10⟩,⟨10,0,25⟩,⟨10,2,14⟩,⟨12,0,29⟩,⟨12,1,4⟩] : List Trial) (by decide +kernel)
theorem leaf074 : Covers ⟨⟨1024,1024,832,192⟩,⟨1088,1088,704,192⟩,⟨992,992,800,288⟩,⟨1088,896,896,192⟩⟩ := Covers.leaf _ ([⟨1,1,55⟩,⟨1,2,49⟩,⟨2,0,4⟩,⟨2,2,30⟩,⟨4,1,30⟩,⟨9,1,10⟩,⟨9,2,8⟩,⟨10,0,30⟩,⟨10,2,5⟩,⟨12,0,30⟩,⟨12,1,7⟩] : List Trial) (by decide +kernel)
theorem leaf075 : Covers ⟨⟨4096,3712,3712,768⟩,⟨4352,3584,3584,768⟩,⟨3904,3904,3520,960⟩,⟨4096,4096,3328,768⟩⟩ := Covers.leaf _ ([⟨1,1,143⟩,⟨1,2,244⟩,⟨2,0,98⟩,⟨2,2,3⟩,⟨4,1,142⟩,⟨9,1,86⟩,⟨9,2,73⟩,⟨10,0,31⟩,⟨10,2,81⟩,⟨12,0,30⟩,⟨12,1,92⟩] : List Trial) (by decide +kernel)
theorem leaf076 : Covers ⟨⟨3840,3840,3840,768⟩,⟨4096,3712,3712,768⟩,⟨3904,3904,3520,960⟩,⟨4096,4096,3328,768⟩⟩ := Covers.leaf _ ([⟨1,1,24⟩,⟨1,2,36⟩,⟨2,0,40⟩,⟨2,2,18⟩,⟨4,0,9⟩,⟨4,1,31⟩,⟨9,1,4⟩,⟨9,2,29⟩,⟨10,0,14⟩,⟨10,2,28⟩,⟨12,0,17⟩,⟨12,1,6⟩] : List Trial) (by decide +kernel)
theorem leaf077 : Covers ⟨⟨1984,1984,1600,576⟩,⟨1952,1952,1760,480⟩,⟨2048,2048,1664,384⟩,⟨2176,1792,1792,384⟩⟩ := Covers.leaf _ ([⟨1,1,102⟩,⟨1,2,233⟩,⟨2,0,142⟩,⟨2,2,8⟩,⟨4,1,143⟩,⟨9,1,74⟩,⟨9,2,82⟩,⟨10,0,35⟩,⟨10,2,87⟩,⟨12,0,36⟩,⟨12,1,80⟩] : List Trial) (by decide +kernel)
theorem leaf078 : Covers ⟨⟨4160,3776,3392,960⟩,⟨3968,3968,3200,1152⟩,⟨3904,3904,3520,960⟩,⟨3968,3584,3584,1152⟩⟩ := Covers.leaf _ ([⟨1,1,57⟩,⟨1,2,51⟩,⟨2,0,10⟩,⟨2,2,38⟩,⟨9,1,11⟩,⟨9,2,31⟩,⟨10,0,3⟩,⟨10,2,34⟩,⟨12,0,7⟩,⟨12,1,14⟩] : List Trial) (by decide +kernel)
theorem leaf079 : Covers ⟨⟨4352,3584,3584,768⟩,⟨4160,3776,3392,960⟩,⟨3904,3904,3520,960⟩,⟨3968,3584,3584,1152⟩⟩ := Covers.leaf _ ([⟨1,1,591⟩,⟨1,2,1169⟩,⟨2,0,183⟩,⟨2,2,299⟩,⟨4,1,325⟩,⟨9,1,583⟩,⟨9,2,10⟩,⟨10,0,229⟩,⟨12,0,86⟩,⟨12,1,621⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf080 : Covers ⟨⟨4096,3712,3712,768⟩,⟨4352,3584,3584,768⟩,⟨3904,3904,3520,960⟩,⟨3968,3584,3584,1152⟩⟩ := Covers.leaf _ ([⟨1,1,191⟩,⟨1,2,274⟩,⟨2,0,8⟩,⟨4,1,173⟩,⟨9,1,123⟩,⟨9,2,5⟩,⟨10,0,73⟩,⟨12,0,47⟩,⟨12,1,130⟩] : List Trial) (by decide +kernel)
theorem leaf081 : Covers ⟨⟨3840,3840,3840,768⟩,⟨4096,3712,3712,768⟩,⟨3904,3904,3520,960⟩,⟨3968,3584,3584,1152⟩⟩ := Covers.leaf _ ([⟨1,1,52⟩,⟨1,2,229⟩,⟨2,0,151⟩,⟨2,2,58⟩,⟨4,0,33⟩,⟨4,1,108⟩,⟨9,1,112⟩,⟨9,2,49⟩,⟨10,0,42⟩,⟨10,2,45⟩,⟨12,0,15⟩,⟨12,1,131⟩] : List Trial) (by decide +kernel)
theorem leaf082 : Covers ⟨⟨7680,7680,6912,2304⟩,⟨7936,7936,6400,2304⟩,⟨7808,7808,7040,1920⟩,⟨7936,7168,7168,2304⟩⟩ := Covers.leaf _ ([⟨1,1,154⟩,⟨1,2,231⟩,⟨2,0,99⟩,⟨2,2,70⟩,⟨4,1,69⟩,⟨9,1,70⟩,⟨9,2,114⟩,⟨10,2,121⟩,⟨12,1,96⟩] : List Trial) (by decide +kernel)
theorem leaf083 : Covers ⟨⟨15232,15232,14464,4224⟩,⟨15616,15616,14080,3840⟩,⟨15360,15360,13824,4608⟩,⟨15872,14336,14336,4608⟩⟩ := Covers.leaf _ ([⟨1,1,150⟩,⟨1,2,229⟩,⟨2,0,101⟩,⟨4,1,141⟩,⟨9,1,68⟩,⟨9,2,114⟩,⟨10,0,7⟩,⟨10,2,115⟩,⟨12,1,100⟩] : List Trial) (by decide +kernel)
theorem leaf084 : Covers ⟨⟨30720,29184,29184,9216⟩,⟨31744,28672,28672,9216⟩,⟨30464,30464,28928,8448⟩,⟨30720,30720,27648,9216⟩⟩ := Covers.leaf _ ([⟨1,1,182⟩,⟨1,2,260⟩,⟨2,0,37⟩,⟨4,1,142⟩,⟨9,1,118⟩,⟨9,2,59⟩,⟨10,0,17⟩,⟨10,2,75⟩,⟨12,1,135⟩] : List Trial) (by decide +kernel)
theorem leaf085 : Covers ⟨⟨29696,29696,29696,9216⟩,⟨30720,29184,29184,9216⟩,⟨30464,30464,28928,8448⟩,⟨30720,30720,27648,9216⟩⟩ := Covers.leaf _ ([⟨1,1,89⟩,⟨1,2,142⟩,⟨2,0,154⟩,⟨2,2,75⟩,⟨4,0,41⟩,⟨4,1,115⟩,⟨9,1,22⟩,⟨9,2,123⟩,⟨10,0,49⟩,⟨10,2,113⟩,⟨12,0,61⟩,⟨12,1,39⟩] : List Trial) (by decide +kernel)
theorem leaf086 : Covers ⟨⟨15232,15232,14464,4224⟩,⟨15616,15616,14080,3840⟩,⟨15616,14848,14848,3840⟩,⟨15872,14336,14336,4608⟩⟩ := Covers.leaf _ ([⟨1,1,33⟩,⟨1,2,60⟩,⟨2,0,28⟩,⟨2,2,2⟩,⟨4,1,33⟩,⟨9,1,21⟩,⟨9,2,24⟩,⟨10,0,1⟩,⟨10,2,27⟩,⟨12,1,27⟩] : List Trial) (by decide +kernel)
theorem leaf087 : Covers ⟨⟨30720,29184,29184,9216⟩,⟨31744,28672,28672,9216⟩,⟨30464,30464,28928,8448⟩,⟨31232,29696,29696,7680⟩⟩ := Covers.leaf _ ([⟨1,1,44⟩,⟨1,2,67⟩,⟨2,0,9⟩,⟨4,1,37⟩,⟨9,1,32⟩,⟨9,2,12⟩,⟨10,0,6⟩,⟨10,2,14⟩,⟨12,1,36⟩] : List Trial) (by decide +kernel)
theorem leaf088 : Covers ⟨⟨29696,29696,29696,9216⟩,⟨30720,29184,29184,9216⟩,⟨30464,30464,28928,8448⟩,⟨31232,29696,29696,7680⟩⟩ := Covers.leaf _ ([⟨1,1,9⟩,⟨1,2,101⟩,⟨2,0,201⟩,⟨2,2,47⟩,⟨4,0,131⟩,⟨4,1,130⟩,⟨9,1,96⟩,⟨9,2,66⟩,⟨10,0,37⟩,⟨10,2,72⟩,⟨12,0,26⟩,⟨12,1,109⟩] : List Trial) (by decide +kernel)
theorem leaf089 : Covers ⟨⟨7680,7680,7680,1536⟩,⟨7808,7424,7424,1920⟩,⟨7808,7808,7040,1920⟩,⟨7424,7424,7424,2304⟩⟩ := Covers.leaf _ ([⟨1,1,34⟩,⟨1,2,193⟩,⟨2,0,168⟩,⟨2,2,126⟩,⟨4,1,111⟩,⟨9,1,45⟩,⟨9,2,52⟩,⟨10,0,103⟩,⟨10,2,51⟩,⟨12,0,113⟩,⟨12,1,29⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf090 : Covers ⟨⟨7680,7680,6912,2304⟩,⟨7936,7936,6400,2304⟩,⟨7552,7552,6784,2688⟩,⟨7936,7168,7168,2304⟩⟩ := Covers.leaf _ ([⟨1,1,205⟩,⟨1,2,191⟩,⟨2,0,3⟩,⟨2,2,115⟩,⟨4,1,115⟩,⟨9,1,49⟩,⟨9,2,44⟩,⟨10,0,121⟩,⟨10,2,28⟩,⟨12,0,120⟩,⟨12,1,32⟩] : List Trial) (by decide +kernel)
theorem leaf091 : Covers ⟨⟨30720,29184,29184,9216⟩,⟨31744,28672,28672,9216⟩,⟨29952,29952,28416,9984⟩,⟨30720,30720,27648,9216⟩⟩ := Covers.leaf _ ([⟨1,1,134340⟩,⟨1,2,227043⟩,⟨2,0,83113⟩,⟨2,2,2994⟩,⟨4,1,150993⟩,⟨9,1,90617⟩,⟨9,2,70148⟩,⟨10,0,29796⟩,⟨10,2,84184⟩,⟨12,0,25958⟩,⟨12,1,100815⟩] : List Trial) (by decide +kernel)
theorem leaf092 : Covers ⟨⟨29696,29696,29696,9216⟩,⟨30720,29184,29184,9216⟩,⟨29952,29952,28416,9984⟩,⟨30720,30720,27648,9216⟩⟩ := Covers.leaf _ ([⟨1,1,85⟩,⟨1,2,150⟩,⟨2,0,153⟩,⟨2,2,78⟩,⟨4,0,33⟩,⟨4,1,116⟩,⟨9,1,27⟩,⟨9,2,114⟩,⟨10,0,53⟩,⟨10,2,108⟩,⟨12,0,70⟩,⟨12,1,37⟩] : List Trial) (by decide +kernel)
theorem leaf093 : Covers ⟨⟨15104,15104,13568,5376⟩,⟨14976,14976,14208,4992⟩,⟨15360,15360,13824,4608⟩,⟨15872,14336,14336,4608⟩⟩ := Covers.leaf _ ([⟨1,1,372⟩,⟨1,2,704⟩,⟨2,0,529⟩,⟨2,2,54⟩,⟨4,0,170⟩,⟨4,1,617⟩,⟨9,1,315⟩,⟨9,2,316⟩,⟨10,0,158⟩,⟨10,2,352⟩,⟨12,0,158⟩,⟨12,1,352⟩] : List Trial) (by decide +kernel)
theorem leaf094 : Covers ⟨⟨30976,29440,27904,9984⟩,⟨30208,30208,27136,10752⟩,⟨29952,29952,28416,9984⟩,⟨30208,28672,28672,10752⟩⟩ := Covers.leaf _ ([⟨1,1,54⟩,⟨1,2,43⟩,⟨2,0,9⟩,⟨2,2,40⟩,⟨4,0,6⟩,⟨9,1,10⟩,⟨9,2,32⟩,⟨10,0,3⟩,⟨10,2,34⟩,⟨12,0,8⟩,⟨12,1,16⟩] : List Trial) (by decide +kernel)
theorem leaf095 : Covers ⟨⟨61696,58624,57088,19200⟩,⟨63488,57344,57344,18432⟩,⟨61952,58880,55808,19968⟩,⟨60416,57344,57344,21504⟩⟩ := Covers.leaf _ ([⟨1,1,180⟩,⟨1,2,212⟩,⟨2,2,123⟩,⟨4,1,115⟩,⟨9,1,87⟩,⟨10,0,124⟩,⟨10,2,13⟩,⟨12,0,135⟩,⟨12,1,33⟩] : List Trial) (by decide +kernel)
theorem leaf096 : Covers ⟨⟨59904,59904,56832,19968⟩,⟨61696,58624,57088,19200⟩,⟨61952,58880,55808,19968⟩,⟨60416,57344,57344,21504⟩⟩ := Covers.leaf _ ([⟨1,1,189⟩,⟨1,2,216⟩,⟨2,0,50⟩,⟨2,2,158⟩,⟨9,1,68⟩,⟨9,2,105⟩,⟨10,0,12⟩,⟨10,2,119⟩,⟨12,0,21⟩,⟨12,1,87⟩] : List Trial) (by decide +kernel)
theorem leaf097 : Covers ⟨⟨30720,29184,29184,9216⟩,⟨31744,28672,28672,9216⟩,⟨29952,29952,28416,9984⟩,⟨30208,28672,28672,10752⟩⟩ := Covers.leaf _ ([⟨1,1,5693⟩,⟨1,2,8136⟩,⟨2,0,468⟩,⟨4,1,5493⟩,⟨9,1,3979⟩,⟨9,2,802⟩,⟨10,0,2051⟩,⟨10,2,850⟩,⟨12,0,956⟩,⟨12,1,4340⟩] : List Trial) (by decide +kernel)
theorem leaf098 : Covers ⟨⟨29696,29696,29696,9216⟩,⟨30720,29184,29184,9216⟩,⟨29952,29952,28416,9984⟩,⟨30208,28672,28672,10752⟩⟩ := Covers.leaf _ ([⟨1,1,31⟩,⟨1,2,223⟩,⟨2,0,162⟩,⟨2,2,56⟩,⟨4,0,23⟩,⟨4,1,119⟩,⟨9,1,119⟩,⟨9,2,40⟩,⟨10,0,46⟩,⟨10,2,52⟩,⟨12,0,24⟩,⟨12,1,128⟩] : List Trial) (by decide +kernel)
theorem leaf099 : Covers ⟨⟨29952,29952,28416,9984⟩,⟨30208,30208,27136,10752⟩,⟨29184,29184,29184,10752⟩,⟨30208,28672,28672,10752⟩⟩ := Covers.leaf _ ([⟨1,1,85497⟩,⟨1,2,140052⟩,⟨2,0,146102⟩,⟨2,2,72618⟩,⟨4,0,37971⟩,⟨4,1,109072⟩,⟨9,1,22237⟩,⟨9,2,124318⟩,⟨10,0,45946⟩,⟨10,2,113541⟩,⟨12,0,59946⟩,⟨12,1,42702⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf100 : Covers ⟨⟨59904,58368,58368,19968⟩,⟨60416,57344,57344,21504⟩,⟨59904,59904,56832,19968⟩,⟨58368,58368,58368,21504⟩⟩ := Covers.leaf _ ([⟨1,1,619⟩,⟨1,2,3355⟩,⟨2,0,6217⟩,⟨2,2,1043⟩,⟨4,0,3640⟩,⟨4,1,4529⟩,⟨9,1,2749⟩,⟨9,2,2464⟩,⟨10,0,1111⟩,⟨10,2,2881⟩,⟨12,0,1053⟩,⟨12,1,3109⟩] : List Trial) (by decide +kernel)
theorem leaf101 : Covers ⟨⟨59392,59392,59392,18432⟩,⟨59904,58368,58368,19968⟩,⟨59904,59904,56832,19968⟩,⟨58368,58368,58368,21504⟩⟩ := Covers.leaf _ ([⟨1,1,38⟩,⟨1,2,190⟩,⟨2,0,157⟩,⟨2,2,126⟩,⟨4,1,103⟩,⟨9,1,52⟩,⟨9,2,57⟩,⟨10,0,105⟩,⟨10,2,48⟩,⟨12,0,112⟩,⟨12,1,36⟩] : List Trial) (by decide +kernel)
theorem leaf102 : Covers ⟨⟨29440,29440,27904,11520⟩,⟨30208,30208,27136,10752⟩,⟨29184,29184,29184,10752⟩,⟨30208,28672,28672,10752⟩⟩ := Covers.leaf _ ([⟨1,1,318⟩,⟨1,2,612⟩,⟨2,0,600⟩,⟨2,2,323⟩,⟨4,0,124⟩,⟨4,1,440⟩,⟨9,1,128⟩,⟨9,2,450⟩,⟨10,0,216⟩,⟨10,2,425⟩,⟨12,0,287⟩,⟨12,1,173⟩] : List Trial) (by decide +kernel)
theorem leaf103 : Covers ⟨⟨58880,57344,57344,23040⟩,⟨60416,57344,57344,21504⟩,⟨58880,58880,55808,23040⟩,⟨58368,58368,58368,21504⟩⟩ := Covers.leaf _ ([⟨1,1,142⟩,⟨1,2,862⟩,⟨2,0,619⟩,⟨2,2,268⟩,⟨4,0,46⟩,⟨4,1,481⟩,⟨9,1,426⟩,⟨9,2,165⟩,⟨10,0,259⟩,⟨10,2,212⟩,⟨12,0,202⟩,⟨12,1,415⟩] : List Trial) (by decide +kernel)
theorem leaf104 : Covers ⟨⟨57344,57344,57344,24576⟩,⟨58880,57344,57344,23040⟩,⟨58880,58880,55808,23040⟩,⟨58368,58368,58368,21504⟩⟩ := Covers.leaf _ ([⟨1,1,165⟩,⟨1,2,758⟩,⟨2,0,604⟩,⟨2,2,498⟩,⟨4,1,392⟩,⟨9,1,224⟩,⟨9,2,235⟩,⟨10,0,431⟩,⟨10,2,184⟩,⟨12,0,446⟩,⟨12,1,158⟩] : List Trial) (by decide +kernel)
theorem leaf105 : Covers ⟨⟨288,240,144,96⟩,⟨288,288,96,96⟩,⟨256,256,160,96⟩,⟨240,240,144,144⟩⟩ := Covers.leaf _ ([⟨1,1,5⟩,⟨1,2,39⟩,⟨2,0,60⟩,⟨2,2,23⟩,⟨4,0,7⟩,⟨4,1,23⟩,⟨9,1,14⟩,⟨9,2,19⟩,⟨10,0,26⟩,⟨10,2,15⟩,⟨12,0,22⟩,⟨12,1,6⟩] : List Trial) (by decide +kernel)
theorem leaf106 : Covers ⟨⟨528,432,336,240⟩,⟨576,384,384,192⟩,⟨576,480,288,192⟩,⟨512,512,320,192⟩⟩ := Covers.leaf _ ([⟨1,1,57⟩,⟨1,2,64⟩,⟨2,0,11⟩,⟨2,2,9⟩,⟨4,1,9⟩,⟨9,1,20⟩,⟨9,2,23⟩,⟨10,0,3⟩,⟨10,2,29⟩,⟨12,0,4⟩,⟨12,1,27⟩] : List Trial) (by decide +kernel)
theorem leaf107 : Covers ⟨⟨1056,960,576,480⟩,⟨1152,960,576,384⟩,⟨1056,864,672,480⟩,⟨1024,1024,640,384⟩⟩ := Covers.leaf _ ([⟨1,1,57⟩,⟨1,2,56⟩,⟨2,0,10⟩,⟨2,2,26⟩,⟨9,1,12⟩,⟨9,2,32⟩,⟨10,0,1⟩,⟨10,2,36⟩,⟨12,0,6⟩,⟨12,1,21⟩] : List Trial) (by decide +kernel)
theorem leaf108 : Covers ⟨⟨960,960,576,576⟩,⟨1056,960,576,480⟩,⟨1056,864,672,480⟩,⟨1024,1024,640,384⟩⟩ := Covers.leaf _ ([⟨1,1,64⟩,⟨1,2,16⟩,⟨2,0,5⟩,⟨2,2,23⟩,⟨4,0,21⟩,⟨4,1,23⟩,⟨9,1,15⟩,⟨9,2,15⟩,⟨10,0,32⟩,⟨10,2,2⟩,⟨12,0,27⟩,⟨12,1,13⟩] : List Trial) (by decide +kernel)
theorem leaf109 : Covers ⟨⟨4032,3648,2880,1728⟩,⟨4352,3584,2816,1536⟩,⟨4096,3712,2944,1536⟩,⟨4096,4096,2560,1536⟩⟩ := Covers.leaf _ ([⟨1,1,16⟩,⟨1,2,16⟩,⟨2,2,6⟩,⟨9,1,4⟩,⟨9,2,7⟩,⟨10,2,8⟩,⟨12,1,7⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf110 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨4032,3648,2880,1728⟩,⟨4096,3712,2944,1536⟩,⟨4096,4096,2560,1536⟩⟩ := Covers.leaf _ ([⟨1,1,38⟩,⟨1,2,176⟩,⟨2,0,199⟩,⟨2,2,172⟩,⟨9,2,163⟩,⟨10,0,31⟩,⟨10,2,143⟩,⟨12,0,62⟩,⟨12,1,39⟩] : List Trial) (by decide +kernel)
theorem leaf111 : Covers ⟨⟨3904,3520,3136,1728⟩,⟨4096,3328,3328,1536⟩,⟨4096,3712,2944,1536⟩,⟨4352,3584,2816,1536⟩⟩ := Covers.leaf _ ([⟨1,1,253⟩,⟨1,2,217⟩,⟨2,2,136⟩,⟨9,1,36⟩,⟨9,2,123⟩,⟨10,0,26⟩,⟨10,2,126⟩,⟨12,0,48⟩,⟨12,1,61⟩] : List Trial) (by decide +kernel)
theorem leaf112 : Covers ⟨⟨8064,7296,5760,3456⟩,⟨8704,7168,5632,3072⟩,⟨7808,7040,6272,3456⟩,⟨8192,7424,5888,3072⟩⟩ := Covers.leaf _ ([⟨1,1,67⟩,⟨1,2,43⟩,⟨2,2,32⟩,⟨4,0,5⟩,⟨9,2,43⟩,⟨10,2,44⟩,⟨12,0,13⟩,⟨12,1,9⟩] : List Trial) (by decide +kernel)
theorem leaf113 : Covers ⟨⟨15616,14848,11776,6912⟩,⟨16384,14848,11776,6144⟩,⟨16128,14592,11520,6912⟩,⟨15616,14080,12544,6912⟩⟩ := Covers.leaf _ ([⟨1,1,64⟩,⟨1,2,49⟩,⟨2,2,37⟩,⟨9,1,3⟩,⟨9,2,39⟩,⟨10,0,2⟩,⟨10,2,39⟩,⟨12,0,11⟩,⟨12,1,12⟩] : List Trial) (by decide +kernel)
theorem leaf114 : Covers ⟨⟨14848,14848,11776,7680⟩,⟨15616,14848,11776,6912⟩,⟨16128,14592,11520,6912⟩,⟨15616,14080,12544,6912⟩⟩ := Covers.leaf _ ([⟨1,1,59⟩,⟨1,2,192⟩,⟨2,0,179⟩,⟨2,2,147⟩,⟨9,1,27⟩,⟨9,2,150⟩,⟨10,0,4⟩,⟨10,2,159⟩,⟨12,0,39⟩,⟨12,1,70⟩] : List Trial) (by decide +kernel)
theorem leaf115 : Covers ⟨⟨2080,1696,1504,864⟩,⟨2304,1536,1536,768⟩,⟨2176,1792,1408,768⟩,⟨2048,1664,1664,768⟩⟩ := Covers.leaf _ ([⟨1,1,68⟩,⟨1,2,68⟩,⟨4,1,15⟩,⟨9,1,22⟩,⟨9,2,23⟩,⟨10,2,30⟩,⟨12,1,30⟩] : List Trial) (by decide +kernel)
theorem leaf116 : Covers ⟨⟨3904,3520,3136,1728⟩,⟨4096,3328,3328,1536⟩,⟨4160,3392,3008,1728⟩,⟨4352,3584,2816,1536⟩⟩ := Covers.leaf _ ([⟨1,1,253⟩,⟨1,2,217⟩,⟨2,2,136⟩,⟨9,1,36⟩,⟨9,2,123⟩,⟨10,0,26⟩,⟨10,2,126⟩,⟨12,0,48⟩,⟨12,1,61⟩] : List Trial) (by decide +kernel)
theorem leaf117 : Covers ⟨⟨8064,7296,5760,3456⟩,⟨8704,7168,5632,3072⟩,⟨7808,7040,6272,3456⟩,⟨8320,6784,6016,3456⟩⟩ := Covers.leaf _ ([⟨1,1,267⟩,⟨1,2,200⟩,⟨2,2,127⟩,⟨9,2,169⟩,⟨10,2,176⟩,⟨12,0,50⟩,⟨12,1,35⟩] : List Trial) (by decide +kernel)
theorem leaf118 : Covers ⟨⟨15744,14208,11904,7296⟩,⟨16640,13568,12032,6912⟩,⟨16128,14592,11520,6912⟩,⟨15616,14080,12544,6912⟩⟩ := Covers.leaf _ ([⟨1,1,63⟩,⟨1,2,60⟩,⟨2,2,26⟩,⟨9,1,18⟩,⟨9,2,26⟩,⟨10,2,33⟩,⟨12,0,2⟩,⟨12,1,28⟩] : List Trial) (by decide +kernel)
theorem leaf119 : Covers ⟨⟨14848,14848,11776,7680⟩,⟨15744,14208,11904,7296⟩,⟨16128,14592,11520,6912⟩,⟨15616,14080,12544,6912⟩⟩ := Covers.leaf _ ([⟨1,1,80⟩,⟨1,2,194⟩,⟨2,0,153⟩,⟨2,2,155⟩,⟨9,1,39⟩,⟨9,2,129⟩,⟨10,0,21⟩,⟨10,2,136⟩,⟨12,0,46⟩,⟨12,1,72⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf120 : Covers ⟨⟨2048,1856,1472,768⟩,⟨2048,2048,1280,768⟩,⟨1920,1920,1536,768⟩,⟨1856,1856,1472,960⟩⟩ := Covers.leaf _ ([⟨1,2,172⟩,⟨2,0,233⟩,⟨2,2,130⟩,⟨4,1,60⟩,⟨9,1,18⟩,⟨9,2,118⟩,⟨10,0,72⟩,⟨10,2,100⟩,⟨12,0,97⟩,⟨12,1,25⟩] : List Trial) (by decide +kernel)
theorem leaf121 : Covers ⟨⟨3904,3520,3136,1728⟩,⟨4096,3328,3328,1536⟩,⟨4096,3712,2944,1536⟩,⟨3840,3840,3072,1536⟩⟩ := Covers.leaf _ ([⟨1,1,200⟩,⟨1,2,241⟩,⟨2,0,45⟩,⟨2,2,62⟩,⟨4,1,48⟩,⟨9,1,84⟩,⟨9,2,99⟩,⟨10,0,4⟩,⟨10,2,119⟩,⟨12,1,121⟩] : List Trial) (by decide +kernel)
theorem leaf122 : Covers ⟨⟨7808,7424,5888,3456⟩,⟨8192,7424,5888,3072⟩,⟨7808,7040,6272,3456⟩,⟨7680,7680,6144,3072⟩⟩ := Covers.leaf _ ([⟨1,1,217⟩,⟨1,2,209⟩,⟨2,0,34⟩,⟨2,2,135⟩,⟨9,1,47⟩,⟨9,2,130⟩,⟨10,0,2⟩,⟨10,2,145⟩,⟨12,0,23⟩,⟨12,1,83⟩] : List Trial) (by decide +kernel)
theorem leaf123 : Covers ⟨⟨7424,7424,5888,3840⟩,⟨7808,7424,5888,3456⟩,⟨7808,7040,6272,3456⟩,⟨7680,7680,6144,3072⟩⟩ := Covers.leaf _ ([⟨1,1,646⟩,⟨1,2,764⟩,⟨2,0,278⟩,⟨2,2,360⟩,⟨4,1,339⟩,⟨9,1,122⟩,⟨9,2,457⟩,⟨10,0,314⟩,⟨10,2,301⟩,⟨12,0,294⟩,⟨12,1,222⟩] : List Trial) (by decide +kernel)
theorem leaf124 : Covers ⟨⟨30464,28928,25856,13056⟩,⟨31744,28672,25600,12288⟩,⟨30720,29184,26112,12288⟩,⟨30720,30720,24576,12288⟩⟩ := Covers.leaf _ ([⟨1,1,61⟩,⟨1,2,57⟩,⟨2,2,29⟩,⟨4,1,2⟩,⟨9,1,16⟩,⟨9,2,30⟩,⟨10,2,32⟩,⟨12,1,28⟩] : List Trial) (by decide +kernel)
theorem leaf125 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨30464,28928,25856,13056⟩,⟨30720,29184,26112,12288⟩,⟨30720,30720,24576,12288⟩⟩ := Covers.leaf _ ([⟨1,1,30⟩,⟨1,2,172⟩,⟨2,0,214⟩,⟨2,2,172⟩,⟨9,2,165⟩,⟨10,0,16⟩,⟨10,2,160⟩,⟨12,0,58⟩,⟨12,1,36⟩] : List Trial) (by decide +kernel)
theorem leaf126 : Covers ⟨⟨29952,28416,26880,13056⟩,⟨30720,27648,27648,12288⟩,⟨30720,29184,26112,12288⟩,⟨31744,28672,25600,12288⟩⟩ := Covers.leaf _ ([⟨1,1,152⟩,⟨1,2,205⟩,⟨2,0,85⟩,⟨2,2,153⟩,⟨9,1,40⟩,⟨9,2,126⟩,⟨10,0,20⟩,⟨10,2,133⟩,⟨12,0,41⟩,⟨12,1,69⟩] : List Trial) (by decide +kernel)
theorem leaf127 : Covers ⟨⟨60928,57856,51712,26112⟩,⟨63488,57344,51200,24576⟩,⟨59904,56832,53760,26112⟩,⟨61440,58368,52224,24576⟩⟩ := Covers.leaf _ ([⟨1,1,65⟩,⟨1,2,45⟩,⟨2,2,39⟩,⟨9,2,41⟩,⟨10,2,45⟩,⟨12,0,15⟩,⟨12,1,6⟩] : List Trial) (by decide +kernel)
theorem leaf128 : Covers ⟨⟨58368,58368,52224,27648⟩,⟨60928,57856,51712,26112⟩,⟨59904,56832,53760,26112⟩,⟨61440,58368,52224,24576⟩⟩ := Covers.leaf _ ([⟨1,1,56⟩,⟨1,2,178⟩,⟨2,0,192⟩,⟨2,2,162⟩,⟨9,2,175⟩,⟨10,0,5⟩,⟨10,2,167⟩,⟨12,0,40⟩,⟨12,1,51⟩] : List Trial) (by decide +kernel)
theorem leaf129 : Covers ⟨⟨15488,13952,13184,6528⟩,⟨16384,13312,13312,6144⟩,⟨15872,14336,12800,6144⟩,⟨15360,13824,13824,6144⟩⟩ := Covers.leaf _ ([⟨1,1,245⟩,⟨1,2,244⟩,⟨4,0,1⟩,⟨4,1,106⟩,⟨9,1,92⟩,⟨9,2,92⟩,⟨10,2,122⟩,⟨12,1,122⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf130 : Covers ⟨⟨29952,28416,26880,13056⟩,⟨30720,27648,27648,12288⟩,⟨30976,27904,26368,13056⟩,⟨31744,28672,25600,12288⟩⟩ := Covers.leaf _ ([⟨1,1,80⟩,⟨1,2,205⟩,⟨2,0,152⟩,⟨2,2,155⟩,⟨9,1,40⟩,⟨9,2,127⟩,⟨10,0,20⟩,⟨10,2,134⟩,⟨12,0,41⟩,⟨12,1,69⟩] : List Trial) (by decide +kernel)
theorem leaf131 : Covers ⟨⟨60928,57856,51712,26112⟩,⟨63488,57344,51200,24576⟩,⟨59904,56832,53760,26112⟩,⟨61952,55808,52736,26112⟩⟩ := Covers.leaf _ ([⟨1,1,50⟩,⟨1,2,47⟩,⟨2,0,15⟩,⟨2,2,37⟩,⟨9,2,43⟩,⟨10,2,43⟩,⟨12,0,11⟩,⟨12,1,11⟩] : List Trial) (by decide +kernel)
theorem leaf132 : Covers ⟨⟨120320,114176,104960,53760⟩,⟨123904,111616,105472,52224⟩,⟨121856,115712,103424,52224⟩,⟨119808,113664,107520,52224⟩⟩ := Covers.leaf _ ([⟨1,1,61⟩,⟨1,2,54⟩,⟨2,2,33⟩,⟨9,1,14⟩,⟨9,2,30⟩,⟨10,2,35⟩,⟨12,0,3⟩,⟨12,1,25⟩] : List Trial) (by decide +kernel)
theorem leaf133 : Covers ⟨⟨116736,116736,104448,55296⟩,⟨120320,114176,104960,53760⟩,⟨121856,115712,103424,52224⟩,⟨119808,113664,107520,52224⟩⟩ := Covers.leaf _ ([⟨1,1,77⟩,⟨1,2,194⟩,⟨2,0,156⟩,⟨2,2,162⟩,⟨9,1,42⟩,⟨9,2,127⟩,⟨10,0,16⟩,⟨10,2,136⟩,⟨12,0,39⟩,⟨12,1,74⟩] : List Trial) (by decide +kernel)
theorem leaf134 : Covers ⟨⟨15360,14592,13056,6144⟩,⟨15360,15360,12288,6144⟩,⟨14848,14848,13312,6144⟩,⟨14592,14592,13056,6912⟩⟩ := Covers.leaf _ ([⟨1,2,685⟩,⟨2,0,933⟩,⟨2,2,764⟩,⟨9,1,46⟩,⟨9,2,546⟩,⟨10,0,186⟩,⟨10,2,500⟩,⟨12,0,311⟩,⟨12,1,125⟩] : List Trial) (by decide +kernel)
theorem leaf135 : Covers ⟨⟨29952,28416,26880,13056⟩,⟨30720,27648,27648,12288⟩,⟨30720,29184,26112,12288⟩,⟨29696,29696,26624,12288⟩⟩ := Covers.leaf _ ([⟨1,1,193⟩,⟨1,2,228⟩,⟨2,0,42⟩,⟨2,2,68⟩,⟨4,1,64⟩,⟨9,1,82⟩,⟨9,2,102⟩,⟨10,2,126⟩,⟨12,1,119⟩] : List Trial) (by decide +kernel)
theorem leaf136 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨29952,28416,26880,13056⟩,⟨30720,29184,26112,12288⟩,⟨29696,29696,26624,12288⟩⟩ := Covers.leaf _ ([⟨1,1,97⟩,⟨1,2,186⟩,⟨2,0,135⟩,⟨2,2,155⟩,⟨4,1,22⟩,⟨9,1,31⟩,⟨9,2,125⟩,⟨10,0,37⟩,⟨10,2,123⟩,⟨12,0,60⟩,⟨12,1,53⟩] : List Trial) (by decide +kernel)
theorem leaf137 : Covers ⟨⟨118784,115712,109568,49152⟩,⟨118784,118784,106496,49152⟩,⟨120832,114688,108544,49152⟩,⟨115712,115712,109568,52224⟩⟩ := Covers.leaf _ ([⟨1,1,39⟩,⟨1,2,172⟩,⟨2,0,204⟩,⟨2,2,178⟩,⟨9,2,159⟩,⟨10,0,32⟩,⟨10,2,141⟩,⟨12,0,61⟩,⟨12,1,38⟩] : List Trial) (by decide +kernel)
theorem leaf138 : Covers ⟨⟨234496,228352,222208,101376⟩,⟨237568,225280,225280,98304⟩,⟨237568,231424,219136,98304⟩,⟨241664,229376,217088,98304⟩⟩ := Covers.leaf _ ([⟨1,1,162⟩,⟨1,2,199⟩,⟨2,0,74⟩,⟨2,2,162⟩,⟨9,1,43⟩,⟨9,2,125⟩,⟨10,0,16⟩,⟨10,2,134⟩,⟨12,0,36⟩,⟨12,1,73⟩] : List Trial) (by decide +kernel)
theorem leaf139 : Covers ⟨⟨231424,231424,219136,104448⟩,⟨234496,228352,222208,101376⟩,⟨237568,231424,219136,98304⟩,⟨241664,229376,217088,98304⟩⟩ := Covers.leaf _ ([⟨1,1,464⟩,⟨1,2,130⟩,⟨2,0,463⟩,⟨2,2,826⟩,⟨4,0,488⟩,⟨9,2,542⟩,⟨10,0,278⟩,⟨10,2,448⟩,⟨12,0,414⟩,⟨12,1,43⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf140 : Covers ⟨⟨119296,113152,110080,50688⟩,⟨122880,110592,110592,49152⟩,⟨120832,114688,108544,49152⟩,⟨118784,112640,112640,49152⟩⟩ := Covers.leaf _ ([⟨1,1,231⟩,⟨1,2,232⟩,⟨2,0,1⟩,⟨4,1,131⟩,⟨9,1,92⟩,⟨9,2,92⟩,⟨10,2,122⟩,⟨12,1,122⟩] : List Trial) (by decide +kernel)
theorem leaf141 : Covers ⟨⟨234496,228352,222208,101376⟩,⟨237568,225280,225280,98304⟩,⟨238592,226304,220160,101376⟩,⟨241664,229376,217088,98304⟩⟩ := Covers.leaf _ ([⟨1,1,79⟩,⟨1,2,199⟩,⟨2,0,154⟩,⟨2,2,162⟩,⟨9,1,43⟩,⟨9,2,126⟩,⟨10,0,16⟩,⟨10,2,135⟩,⟨12,0,37⟩,⟨12,1,73⟩] : List Trial) (by decide +kernel)
theorem leaf142 : Covers ⟨⟨231424,231424,219136,104448⟩,⟨234496,228352,222208,101376⟩,⟨238592,226304,220160,101376⟩,⟨241664,229376,217088,98304⟩⟩ := Covers.leaf _ ([⟨1,1,3127⟩,⟨1,2,5553⟩,⟨2,0,4667⟩,⟨2,2,4647⟩,⟨4,1,934⟩,⟨9,1,134⟩,⟨9,2,4989⟩,⟨10,0,906⟩,⟨10,2,4618⟩,⟨12,0,1954⟩,⟨12,1,1240⟩] : List Trial) (by decide +kernel)
theorem leaf143 : Covers ⟨⟨58368,58368,55296,24576⟩,⟨59392,59392,53248,24576⟩,⟨59392,56320,56320,24576⟩,⟨57856,57856,54784,26112⟩⟩ := Covers.leaf _ ([⟨1,1,194⟩,⟨1,2,188⟩,⟨2,0,1⟩,⟨2,2,109⟩,⟨4,1,109⟩,⟨9,1,58⟩,⟨9,2,56⟩,⟨10,0,117⟩,⟨10,2,36⟩,⟨12,0,116⟩,⟨12,1,38⟩] : List Trial) (by decide +kernel)
theorem leaf144 : Covers ⟨⟨233472,227328,227328,98304⟩,⟨237568,225280,225280,98304⟩,⟨230400,230400,224256,101376⟩,⟨233472,233472,221184,98304⟩⟩ := Covers.leaf _ ([⟨1,1,540⟩,⟨1,2,890⟩,⟨2,0,295⟩,⟨2,2,2⟩,⟨4,1,649⟩,⟨9,1,400⟩,⟨9,2,276⟩,⟨10,0,122⟩,⟨10,2,369⟩,⟨12,0,91⟩,⟨12,1,461⟩] : List Trial) (by decide +kernel)
theorem leaf145 : Covers ⟨⟨229376,229376,229376,98304⟩,⟨233472,227328,227328,98304⟩,⟨230400,230400,224256,101376⟩,⟨233472,233472,221184,98304⟩⟩ := Covers.leaf _ ([⟨1,1,74⟩,⟨1,2,154⟩,⟨2,0,147⟩,⟨2,2,84⟩,⟨4,0,29⟩,⟨4,1,107⟩,⟨9,1,36⟩,⟨9,2,111⟩,⟨10,0,54⟩,⟨10,2,105⟩,⟨12,0,73⟩,⟨12,1,49⟩] : List Trial) (by decide +kernel)
theorem leaf146 : Covers ⟨⟨115712,115712,109568,52224⟩,⟨115200,115200,112128,50688⟩,⟨116736,116736,110592,49152⟩,⟨118784,112640,112640,49152⟩⟩ := Covers.leaf _ ([⟨1,1,337⟩,⟨1,2,644⟩,⟨2,0,528⟩,⟨2,2,15⟩,⟨4,0,197⟩,⟨4,1,648⟩,⟨9,1,322⟩,⟨9,2,348⟩,⟨10,0,119⟩,⟨10,2,416⟩,⟨12,0,126⟩,⟨12,1,396⟩] : List Trial) (by decide +kernel)
theorem leaf147 : Covers ⟨⟨60416,57344,54272,24576⟩,⟨59392,59392,53248,24576⟩,⟨59904,56832,53760,26112⟩,⟨57856,57856,54784,26112⟩⟩ := Covers.leaf _ ([⟨1,1,394⟩,⟨1,2,704⟩,⟨2,0,565⟩,⟨2,2,709⟩,⟨9,1,59⟩,⟨9,2,573⟩,⟨10,0,108⟩,⟨10,2,573⟩,⟨12,0,260⟩,⟨12,1,150⟩] : List Trial) (by decide +kernel)
theorem leaf148 : Covers ⟨⟨119296,113152,110080,50688⟩,⟨122880,110592,110592,49152⟩,⟨120832,114688,108544,49152⟩,⟨119808,113664,107520,52224⟩⟩ := Covers.leaf _ ([⟨1,1,55⟩,⟨1,2,61⟩,⟨4,1,34⟩,⟨9,1,29⟩,⟨9,2,15⟩,⟨10,0,3⟩,⟨10,2,24⟩,⟨12,1,34⟩] : List Trial) (by decide +kernel)
theorem leaf149 : Covers ⟨⟨115712,115712,109568,52224⟩,⟨119296,113152,110080,50688⟩,⟨120832,114688,108544,49152⟩,⟨119808,113664,107520,52224⟩⟩ := Covers.leaf _ ([⟨1,1,318⟩,⟨2,0,607⟩,⟨2,2,507⟩,⟨4,0,706⟩,⟨4,1,204⟩,⟨9,1,139⟩,⟨9,2,502⟩,⟨10,0,167⟩,⟨10,2,470⟩,⟨12,0,222⟩,⟨12,1,254⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf150 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨29952,28416,26880,13056⟩,⟨28928,28928,27392,13056⟩,⟨29696,29696,26624,12288⟩⟩ := Covers.leaf _ ([⟨1,1,400⟩,⟨1,2,627⟩,⟨2,0,561⟩,⟨2,2,456⟩,⟨4,0,73⟩,⟨4,1,239⟩,⟨9,1,43⟩,⟨9,2,597⟩,⟨10,0,134⟩,⟨10,2,547⟩,⟨12,0,245⟩,⟨12,1,174⟩] : List Trial) (by decide +kernel)
theorem leaf151 : Covers ⟨⟨30464,28928,25856,13056⟩,⟨31744,28672,25600,12288⟩,⟨30976,29440,24832,13056⟩,⟨30720,30720,24576,12288⟩⟩ := Covers.leaf _ ([⟨1,1,61⟩,⟨1,2,57⟩,⟨2,2,29⟩,⟨4,1,2⟩,⟨9,1,16⟩,⟨9,2,30⟩,⟨10,2,32⟩,⟨12,1,28⟩] : List Trial) (by decide +kernel)
theorem leaf152 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨30464,28928,25856,13056⟩,⟨30976,29440,24832,13056⟩,⟨30720,30720,24576,12288⟩⟩ := Covers.leaf _ ([⟨1,1,32⟩,⟨1,2,172⟩,⟨2,0,212⟩,⟨2,2,172⟩,⟨9,2,167⟩,⟨10,0,17⟩,⟨10,2,157⟩,⟨12,0,55⟩,⟨12,1,39⟩] : List Trial) (by decide +kernel)
theorem leaf153 : Covers ⟨⟨30464,28928,25856,13056⟩,⟨31744,28672,25600,12288⟩,⟨31232,28160,25088,13824⟩,⟨30976,29440,24832,13056⟩⟩ := Covers.leaf _ ([⟨1,1,66⟩,⟨1,2,51⟩,⟨2,2,32⟩,⟨9,2,47⟩,⟨10,2,37⟩,⟨12,1,23⟩] : List Trial) (by decide +kernel)
theorem leaf154 : Covers ⟨⟨60416,57344,51200,27648⟩,⟨58368,58368,52224,27648⟩,⟨60928,57856,51712,26112⟩,⟨61952,58880,49664,26112⟩⟩ := Covers.leaf _ ([⟨1,1,108⟩,⟨1,2,167⟩,⟨2,0,134⟩,⟨2,2,179⟩,⟨9,2,158⟩,⟨10,0,23⟩,⟨10,2,156⟩,⟨12,0,74⟩,⟨12,1,26⟩] : List Trial) (by decide +kernel)
theorem leaf155 : Covers ⟨⟨62464,56320,50176,27648⟩,⟨60416,57344,51200,27648⟩,⟨60928,57856,51712,26112⟩,⟨61952,58880,49664,26112⟩⟩ := Covers.leaf _ ([⟨1,1,63⟩,⟨1,2,50⟩,⟨2,2,34⟩,⟨9,1,2⟩,⟨9,2,43⟩,⟨10,2,39⟩,⟨12,0,5⟩,⟨12,1,19⟩] : List Trial) (by decide +kernel)
theorem leaf156 : Covers ⟨⟨15488,13952,13184,6528⟩,⟨16384,13312,13312,6144⟩,⟨15872,14336,12800,6144⟩,⟨15616,14080,12544,6912⟩⟩ := Covers.leaf _ ([⟨1,1,59⟩,⟨1,2,64⟩,⟨4,1,27⟩,⟨9,1,28⟩,⟨9,2,16⟩,⟨10,0,3⟩,⟨10,2,25⟩,⟨12,1,34⟩] : List Trial) (by decide +kernel)
theorem leaf157 : Covers ⟨⟨30464,28928,25856,13056⟩,⟨31744,28672,25600,12288⟩,⟨30976,27904,26368,13056⟩,⟨31232,28160,25088,13824⟩⟩ := Covers.leaf _ ([⟨1,1,64⟩,⟨1,2,49⟩,⟨2,2,36⟩,⟨9,1,6⟩,⟨9,2,37⟩,⟨10,2,40⟩,⟨12,0,9⟩,⟨12,1,14⟩] : List Trial) (by decide +kernel)
theorem leaf158 : Covers ⟨⟨120320,114176,104960,53760⟩,⟨123904,111616,105472,52224⟩,⟨120832,114688,102400,55296⟩,⟨121856,115712,103424,52224⟩⟩ := Covers.leaf _ ([⟨1,1,46⟩,⟨1,2,58⟩,⟨2,0,13⟩,⟨4,1,30⟩,⟨9,1,21⟩,⟨9,2,25⟩,⟨10,2,32⟩,⟨12,1,31⟩] : List Trial) (by decide +kernel)
theorem leaf159 : Covers ⟨⟨116736,116736,104448,55296⟩,⟨120320,114176,104960,53760⟩,⟨120832,114688,102400,55296⟩,⟨121856,115712,103424,52224⟩⟩ := Covers.leaf _ ([⟨1,1,25⟩,⟨1,2,45⟩,⟨2,0,36⟩,⟨2,2,40⟩,⟨9,1,3⟩,⟨9,2,40⟩,⟨10,0,1⟩,⟨10,2,41⟩,⟨12,0,11⟩,⟨12,1,13⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf160 : Covers ⟨⟨62464,56320,50176,27648⟩,⟨60416,57344,51200,27648⟩,⟨60928,57856,51712,26112⟩,⟨61952,55808,52736,26112⟩⟩ := Covers.leaf _ ([⟨1,1,60⟩,⟨1,2,56⟩,⟨2,2,33⟩,⟨9,1,17⟩,⟨9,2,28⟩,⟨10,2,34⟩,⟨12,0,3⟩,⟨12,1,26⟩] : List Trial) (by decide +kernel)
theorem leaf161 : Covers ⟨⟨14976,14976,12672,6528⟩,⟨15360,15360,12288,6144⟩,⟨15104,15104,12032,6912⟩,⟨15616,14080,12544,6912⟩⟩ := Covers.leaf _ ([⟨1,1,40⟩,⟨1,2,51⟩,⟨2,0,23⟩,⟨4,1,31⟩,⟨9,1,11⟩,⟨9,2,34⟩,⟨10,2,39⟩,⟨12,0,7⟩,⟨12,1,20⟩] : List Trial) (by decide +kernel)
theorem leaf162 : Covers ⟨⟨60416,57344,51200,27648⟩,⟨62464,56320,50176,27648⟩,⟨59392,59392,50176,27648⟩,⟨59904,59904,50688,26112⟩⟩ := Covers.leaf _ ([⟨1,1,649⟩,⟨1,2,785⟩,⟨2,0,344⟩,⟨4,1,524⟩,⟨9,1,156⟩,⟨9,2,543⟩,⟨10,2,660⟩,⟨12,0,183⟩,⟨12,1,251⟩] : List Trial) (by decide +kernel)
theorem leaf163 : Covers ⟨⟨58368,58368,52224,27648⟩,⟨60416,57344,51200,27648⟩,⟨59392,59392,50176,27648⟩,⟨59904,59904,50688,26112⟩⟩ := Covers.leaf _ ([⟨1,1,109⟩,⟨1,2,171⟩,⟨2,0,139⟩,⟨2,2,165⟩,⟨9,2,171⟩,⟨10,2,177⟩,⟨12,0,55⟩,⟨12,1,38⟩] : List Trial) (by decide +kernel)
theorem leaf164 : Covers ⟨⟨30208,30208,24064,13824⟩,⟨29696,29696,25088,13824⟩,⟨29952,29952,25344,13056⟩,⟨31232,28160,25088,13824⟩⟩ := Covers.leaf _ ([⟨1,1,123⟩,⟨1,2,218⟩,⟨2,0,122⟩,⟨4,1,117⟩,⟨9,1,49⟩,⟨9,2,143⟩,⟨10,2,142⟩,⟨12,1,111⟩] : List Trial) (by decide +kernel)
theorem leaf165 : Covers ⟨⟨7424,7424,5888,3840⟩,⟨7552,7552,6016,3456⟩,⟨7808,7040,6272,3456⟩,⟨7296,7296,6528,3456⟩⟩ := Covers.leaf _ ([⟨1,1,2978⟩,⟨1,2,5369⟩,⟨2,0,4524⟩,⟨2,2,5531⟩,⟨4,0,249⟩,⟨9,1,608⟩,⟨9,2,4376⟩,⟨10,0,1277⟩,⟨10,2,4114⟩,⟨12,0,2337⟩,⟨12,1,1405⟩] : List Trial) (by decide +kernel)
theorem leaf166 : Covers ⟨⟨4032,3648,2880,1728⟩,⟨4352,3584,2816,1536⟩,⟨4160,3776,2624,1728⟩,⟨4096,4096,2560,1536⟩⟩ := Covers.leaf _ ([⟨1,1,16⟩,⟨1,2,16⟩,⟨2,2,6⟩,⟨9,1,4⟩,⟨9,2,7⟩,⟨10,2,8⟩,⟨12,1,7⟩] : List Trial) (by decide +kernel)
theorem leaf167 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨4032,3648,2880,1728⟩,⟨4160,3776,2624,1728⟩,⟨4096,4096,2560,1536⟩⟩ := Covers.leaf _ ([⟨1,1,34⟩,⟨1,2,175⟩,⟨2,0,203⟩,⟨2,2,168⟩,⟨9,2,169⟩,⟨10,0,23⟩,⟨10,2,155⟩,⟨12,0,60⟩,⟨12,1,38⟩] : List Trial) (by decide +kernel)
theorem leaf168 : Covers ⟨⟨4032,3648,2880,1728⟩,⟨4352,3584,2816,1536⟩,⟨4224,3456,2688,1920⟩,⟨4160,3776,2624,1728⟩⟩ := Covers.leaf _ ([⟨1,1,8⟩,⟨1,2,7⟩,⟨2,2,3⟩,⟨9,2,6⟩,⟨10,2,4⟩,⟨12,1,3⟩] : List Trial) (by decide +kernel)
theorem leaf169 : Covers ⟨⟨7936,7168,5632,3840⟩,⟨7424,7424,5888,3840⟩,⟨8064,7296,5760,3456⟩,⟨8320,7552,5248,3456⟩⟩ := Covers.leaf _ ([⟨1,1,91⟩,⟨1,2,58⟩,⟨2,0,150⟩,⟨2,2,179⟩,⟨4,0,88⟩,⟨9,2,165⟩,⟨10,0,36⟩,⟨10,2,143⟩,⟨12,0,75⟩,⟨12,1,39⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf170 : Covers ⟨⟨8448,6912,5376,3840⟩,⟨7936,7168,5632,3840⟩,⟨8064,7296,5760,3456⟩,⟨8320,7552,5248,3456⟩⟩ := Covers.leaf _ ([⟨1,1,65⟩,⟨1,2,59⟩,⟨4,1,21⟩,⟨9,1,4⟩,⟨9,2,44⟩,⟨10,2,37⟩,⟨12,0,3⟩,⟨12,1,24⟩] : List Trial) (by decide +kernel)
theorem leaf171 : Covers ⟨⟨2080,1696,1504,864⟩,⟨2304,1536,1536,768⟩,⟨2176,1792,1408,768⟩,⟨2112,1728,1344,960⟩⟩ := Covers.leaf _ ([⟨1,1,68⟩,⟨1,2,70⟩,⟨4,1,16⟩,⟨9,1,26⟩,⟨9,2,17⟩,⟨10,0,2⟩,⟨10,2,25⟩,⟨12,1,32⟩] : List Trial) (by decide +kernel)
theorem leaf172 : Covers ⟨⟨4032,3648,2880,1728⟩,⟨4352,3584,2816,1536⟩,⟨4160,3392,3008,1728⟩,⟨4224,3456,2688,1920⟩⟩ := Covers.leaf _ ([⟨1,1,65⟩,⟨1,2,63⟩,⟨2,2,23⟩,⟨9,1,19⟩,⟨9,2,26⟩,⟨10,2,31⟩,⟨12,0,1⟩,⟨12,1,28⟩] : List Trial) (by decide +kernel)
theorem leaf173 : Covers ⟨⟨15744,14208,11904,7296⟩,⟨16640,13568,12032,6912⟩,⟨15872,14336,11264,7680⟩,⟨16128,14592,11520,6912⟩⟩ := Covers.leaf _ ([⟨1,1,62⟩,⟨1,2,65⟩,⟨4,1,23⟩,⟨9,1,28⟩,⟨9,2,16⟩,⟨10,0,3⟩,⟨10,2,26⟩,⟨12,1,34⟩] : List Trial) (by decide +kernel)
theorem leaf174 : Covers ⟨⟨14848,14848,11776,7680⟩,⟨15744,14208,11904,7296⟩,⟨15872,14336,11264,7680⟩,⟨16128,14592,11520,6912⟩⟩ := Covers.leaf _ ([⟨1,1,80⟩,⟨1,2,106⟩,⟨2,0,160⟩,⟨2,2,145⟩,⟨4,0,62⟩,⟨4,1,15⟩,⟨9,1,22⟩,⟨9,2,149⟩,⟨10,0,21⟩,⟨10,2,150⟩,⟨12,0,57⟩,⟨12,1,58⟩] : List Trial) (by decide +kernel)
theorem leaf175 : Covers ⟨⟨8448,6912,5376,3840⟩,⟨7936,7168,5632,3840⟩,⟨8064,7296,5760,3456⟩,⟨8320,6784,6016,3456⟩⟩ := Covers.leaf _ ([⟨1,1,16⟩,⟨1,2,16⟩,⟨2,2,6⟩,⟨9,1,5⟩,⟨9,2,6⟩,⟨10,2,8⟩,⟨12,1,8⟩] : List Trial) (by decide +kernel)
theorem leaf176 : Covers ⟨⟨1952,1952,1376,864⟩,⟨2048,2048,1280,768⟩,⟨1984,1984,1216,960⟩,⟨2112,1728,1344,960⟩⟩ := Covers.leaf _ ([⟨1,1,41⟩,⟨1,2,53⟩,⟨2,0,24⟩,⟨4,1,23⟩,⟨9,1,9⟩,⟨9,2,38⟩,⟨10,2,41⟩,⟨12,0,7⟩,⟨12,1,20⟩] : List Trial) (by decide +kernel)
theorem leaf177 : Covers ⟨⟨7936,7168,5632,3840⟩,⟨8448,6912,5376,3840⟩,⟨7680,7680,5376,3840⟩,⟨7808,7808,5504,3456⟩⟩ := Covers.leaf _ ([⟨1,1,13⟩,⟨1,2,17⟩,⟨2,0,2⟩,⟨4,1,6⟩,⟨9,1,9⟩,⟨9,2,1⟩,⟨10,0,4⟩,⟨10,2,1⟩,⟨12,1,10⟩] : List Trial) (by decide +kernel)
theorem leaf178 : Covers ⟨⟨7424,7424,5888,3840⟩,⟨7936,7168,5632,3840⟩,⟨7680,7680,5376,3840⟩,⟨7808,7808,5504,3456⟩⟩ := Covers.leaf _ ([⟨1,1,109⟩,⟨1,2,173⟩,⟨2,0,129⟩,⟨2,2,160⟩,⟨4,0,1⟩,⟨9,2,172⟩,⟨10,0,14⟩,⟨10,2,161⟩,⟨12,0,58⟩,⟨12,1,46⟩] : List Trial) (by decide +kernel)
theorem leaf179 : Covers ⟨⟨3968,3968,2432,1920⟩,⟨3840,3840,2688,1920⟩,⟨3904,3904,2752,1728⟩,⟨4224,3456,2688,1920⟩⟩ := Covers.leaf _ ([⟨1,1,143⟩,⟨1,2,210⟩,⟨2,0,106⟩,⟨4,1,124⟩,⟨9,1,56⟩,⟨9,2,101⟩,⟨10,0,63⟩,⟨10,2,84⟩,⟨12,0,63⟩,⟨12,1,75⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf180 : Covers ⟨⟨3968,3584,2816,1920⟩,⟨4224,3456,2688,1920⟩,⟨3776,3776,2624,2112⟩,⟨3968,3968,2432,1920⟩⟩ := Covers.leaf _ ([⟨1,1,210⟩,⟨1,2,109⟩,⟨2,0,44⟩,⟨4,0,95⟩,⟨4,1,117⟩,⟨9,1,131⟩,⟨9,2,29⟩,⟨10,0,70⟩,⟨10,2,56⟩,⟨12,0,38⟩,⟨12,1,126⟩] : List Trial) (by decide +kernel)
theorem leaf181 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨3968,3584,2816,1920⟩,⟨3776,3776,2624,2112⟩,⟨3968,3968,2432,1920⟩⟩ := Covers.leaf _ ([⟨1,1,23⟩,⟨1,2,42⟩,⟨2,0,35⟩,⟨2,2,43⟩,⟨4,0,2⟩,⟨9,1,5⟩,⟨9,2,34⟩,⟨10,0,10⟩,⟨10,2,32⟩,⟨12,0,19⟩,⟨12,1,12⟩] : List Trial) (by decide +kernel)
theorem leaf182 : Covers ⟨⟨1920,1920,1152,1152⟩,⟨1888,1888,1312,1056⟩,⟨1984,1984,1216,960⟩,⟨2112,1728,1344,960⟩⟩ := Covers.leaf _ ([⟨1,1,27⟩,⟨1,2,41⟩,⟨2,0,35⟩,⟨4,0,10⟩,⟨4,1,30⟩,⟨9,1,21⟩,⟨9,2,19⟩,⟨10,0,14⟩,⟨10,2,22⟩,⟨12,0,13⟩,⟨12,1,24⟩] : List Trial) (by decide +kernel)
theorem leaf183 : Covers ⟨⟨1888,1888,1312,1056⟩,⟨1920,1920,1152,1152⟩,⟨1920,1728,1344,1152⟩,⟨2112,1728,1344,960⟩⟩ := Covers.leaf _ ([⟨1,1,156⟩,⟨1,2,213⟩,⟨2,0,84⟩,⟨4,0,26⟩,⟨4,1,110⟩,⟨9,1,154⟩,⟨10,0,69⟩,⟨10,2,47⟩,⟨12,0,27⟩,⟨12,1,137⟩] : List Trial) (by decide +kernel)
theorem leaf184 : Covers ⟨⟨3968,3584,2816,1920⟩,⟨4224,3456,2688,1920⟩,⟨3776,3776,2624,2112⟩,⟨3840,3456,2688,2304⟩⟩ := Covers.leaf _ ([⟨1,1,244⟩,⟨2,0,19⟩,⟨4,0,168⟩,⟨4,1,135⟩,⟨9,1,131⟩,⟨9,2,22⟩,⟨10,0,93⟩,⟨10,2,39⟩,⟨12,0,59⟩,⟨12,1,114⟩] : List Trial) (by decide +kernel)
theorem leaf185 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨3968,3584,2816,1920⟩,⟨3776,3776,2624,2112⟩,⟨3840,3456,2688,2304⟩⟩ := Covers.leaf _ ([⟨1,1,21⟩,⟨1,2,53⟩,⟨2,0,33⟩,⟨2,2,40⟩,⟨9,1,23⟩,⟨9,2,15⟩,⟨10,0,14⟩,⟨10,2,19⟩,⟨12,0,11⟩,⟨12,1,25⟩] : List Trial) (by decide +kernel)
theorem leaf186 : Covers ⟨⟨3968,3584,2816,1920⟩,⟨4224,3456,2688,1920⟩,⟨3776,3392,3008,2112⟩,⟨3840,3456,2688,2304⟩⟩ := Covers.leaf _ ([⟨1,1,165⟩,⟨1,2,170⟩,⟨2,0,66⟩,⟨2,2,136⟩,⟨4,0,32⟩,⟨9,1,31⟩,⟨9,2,137⟩,⟨10,0,23⟩,⟨10,2,140⟩,⟨12,0,56⟩,⟨12,1,68⟩] : List Trial) (by decide +kernel)
theorem leaf187 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨3968,3584,2816,1920⟩,⟨3776,3392,3008,2112⟩,⟨3840,3456,2688,2304⟩⟩ := Covers.leaf _ ([⟨1,1,210⟩,⟨1,2,115⟩,⟨2,0,28⟩,⟨2,2,156⟩,⟨4,0,57⟩,⟨9,1,28⟩,⟨9,2,143⟩,⟨10,0,18⟩,⟨10,2,148⟩,⟨12,0,53⟩,⟨12,1,69⟩] : List Trial) (by decide +kernel)
theorem leaf188 : Covers ⟨⟨1920,1536,1536,1152⟩,⟨1888,1696,1504,1056⟩,⟨1920,1728,1344,1152⟩,⟨2112,1728,1344,960⟩⟩ := Covers.leaf _ ([⟨1,1,239⟩,⟨1,2,114⟩,⟨2,0,3⟩,⟨2,2,122⟩,⟨4,0,64⟩,⟨4,1,25⟩,⟨9,2,163⟩,⟨10,0,37⟩,⟨10,2,134⟩,⟨12,0,78⟩,⟨12,1,45⟩] : List Trial) (by decide +kernel)
theorem leaf189 : Covers ⟨⟨2112,1536,1536,960⟩,⟨2304,1536,1536,768⟩,⟨2080,1696,1504,864⟩,⟨2112,1728,1344,960⟩⟩ := Covers.leaf _ ([⟨1,1,16⟩,⟨1,2,18⟩,⟨4,1,5⟩,⟨9,1,7⟩,⟨9,2,3⟩,⟨10,0,2⟩,⟨10,2,4⟩,⟨12,1,9⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf190 : Covers ⟨⟨1920,1536,1536,1152⟩,⟨2112,1536,1536,960⟩,⟨2080,1696,1504,864⟩,⟨2112,1728,1344,960⟩⟩ := Covers.leaf _ ([⟨1,1,997⟩,⟨1,2,905⟩,⟨4,1,446⟩,⟨9,1,99⟩,⟨9,2,552⟩,⟨10,2,713⟩,⟨12,0,275⟩,⟨12,1,108⟩] : List Trial) (by decide +kernel)
theorem leaf191 : Covers ⟨⟨8000,6848,5696,4032⟩,⟨8448,6912,5376,3840⟩,⟨7936,7168,5632,3840⟩,⟨8320,6784,6016,3456⟩⟩ := Covers.leaf _ ([⟨1,1,61⟩,⟨1,2,64⟩,⟨2,2,26⟩,⟨9,1,25⟩,⟨9,2,17⟩,⟨10,0,8⟩,⟨10,2,19⟩,⟨12,1,36⟩] : List Trial) (by decide +kernel)
theorem leaf192 : Covers ⟨⟨15872,13568,12032,7680⟩,⟨16640,13568,12032,6912⟩,⟨16000,13696,11392,8064⟩,⟨15872,14336,11264,7680⟩⟩ := Covers.leaf _ ([⟨1,1,16⟩,⟨1,2,16⟩,⟨2,2,3⟩,⟨4,1,3⟩,⟨9,1,5⟩,⟨9,2,6⟩,⟨10,2,8⟩,⟨12,1,8⟩] : List Trial) (by decide +kernel)
theorem leaf193 : Covers ⟨⟨15104,13568,12032,8448⟩,⟨15872,13568,12032,7680⟩,⟨16000,13696,11392,8064⟩,⟨15872,14336,11264,7680⟩⟩ := Covers.leaf _ ([⟨1,1,60⟩,⟨1,2,53⟩,⟨2,2,30⟩,⟨9,2,45⟩,⟨10,2,38⟩,⟨12,0,5⟩,⟨12,1,23⟩] : List Trial) (by decide +kernel)
theorem leaf194 : Covers ⟨⟨15872,13568,12032,7680⟩,⟨16640,13568,12032,6912⟩,⟨15744,14208,11904,7296⟩,⟨15872,14336,11264,7680⟩⟩ := Covers.leaf _ ([⟨1,1,61⟩,⟨1,2,66⟩,⟨4,1,23⟩,⟨9,1,30⟩,⟨9,2,13⟩,⟨10,0,5⟩,⟨10,2,23⟩,⟨12,1,35⟩] : List Trial) (by decide +kernel)
theorem leaf195 : Covers ⟨⟨15104,13568,12032,8448⟩,⟨15872,13568,12032,7680⟩,⟨15744,14208,11904,7296⟩,⟨15872,14336,11264,7680⟩⟩ := Covers.leaf _ ([⟨1,1,242⟩,⟨1,2,201⟩,⟨2,2,138⟩,⟨9,1,12⟩,⟨9,2,155⟩,⟨10,2,173⟩,⟨12,0,59⟩,⟨12,1,45⟩] : List Trial) (by decide +kernel)
theorem leaf196 : Covers ⟨⟨7424,7424,5888,3840⟩,⟨7872,7104,5952,3648⟩,⟨7936,7168,5632,3840⟩,⟨7552,6784,6016,4224⟩⟩ := Covers.leaf _ ([⟨1,1,182⟩,⟨1,2,214⟩,⟨2,0,48⟩,⟨2,2,138⟩,⟨9,1,71⟩,⟨9,2,103⟩,⟨10,0,12⟩,⟨10,2,129⟩,⟨12,0,23⟩,⟨12,1,104⟩] : List Trial) (by decide +kernel)
theorem leaf197 : Covers ⟨⟨8000,6848,5696,4032⟩,⟨8448,6912,5376,3840⟩,⟨8064,6528,5760,4224⟩,⟨8320,6784,6016,3456⟩⟩ := Covers.leaf _ ([⟨1,1,63⟩,⟨1,2,62⟩,⟨2,2,24⟩,⟨9,1,18⟩,⟨9,2,26⟩,⟨10,2,32⟩,⟨12,0,1⟩,⟨12,1,29⟩] : List Trial) (by decide +kernel)
theorem leaf198 : Covers ⟨⟨15872,13568,12032,7680⟩,⟨16640,13568,12032,6912⟩,⟨16000,13696,11392,8064⟩,⟨16128,13056,11520,8448⟩⟩ := Covers.leaf _ ([⟨1,1,8⟩,⟨1,2,8⟩,⟨2,2,3⟩,⟨9,1,2⟩,⟨9,2,4⟩,⟨10,2,4⟩,⟨12,1,4⟩] : List Trial) (by decide +kernel)
theorem leaf199 : Covers ⟨⟨15104,13568,12032,8448⟩,⟨15872,13568,12032,7680⟩,⟨16000,13696,11392,8064⟩,⟨16128,13056,11520,8448⟩⟩ := Covers.leaf _ ([⟨1,1,60⟩,⟨1,2,56⟩,⟨2,2,26⟩,⟨9,1,3⟩,⟨9,2,44⟩,⟨10,2,35⟩,⟨12,1,30⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf200 : Covers ⟨⟨15872,13568,12032,7680⟩,⟨16640,13568,12032,6912⟩,⟨16000,12928,12160,8064⟩,⟨16128,13056,11520,8448⟩⟩ := Covers.leaf _ ([⟨1,1,63⟩,⟨1,2,62⟩,⟨2,2,25⟩,⟨9,1,18⟩,⟨9,2,26⟩,⟨10,2,32⟩,⟨12,0,1⟩,⟨12,1,29⟩] : List Trial) (by decide +kernel)
theorem leaf201 : Covers ⟨⟨15104,13568,12032,8448⟩,⟨15872,13568,12032,7680⟩,⟨16000,12928,12160,8064⟩,⟨16128,13056,11520,8448⟩⟩ := Covers.leaf _ ([⟨1,1,234⟩,⟨1,2,234⟩,⟨2,0,2⟩,⟨2,2,106⟩,⟨9,1,79⟩,⟨9,2,104⟩,⟨10,2,134⟩,⟨12,1,131⟩] : List Trial) (by decide +kernel)
theorem leaf202 : Covers ⟨⟨7680,6144,6144,4608⟩,⟨8000,6464,6080,4032⟩,⟨8064,6528,5760,4224⟩,⟨7552,6784,6016,4224⟩⟩ := Covers.leaf _ ([⟨1,1,48⟩,⟨1,2,60⟩,⟨2,0,8⟩,⟨2,2,28⟩,⟨9,1,25⟩,⟨9,2,20⟩,⟨10,0,6⟩,⟨10,2,26⟩,⟨12,1,37⟩] : List Trial) (by decide +kernel)
theorem leaf203 : Covers ⟨⟨15744,14208,11904,7296⟩,⟨14848,14848,11776,7680⟩,⟨15360,13824,12288,7680⟩,⟨15616,14080,12544,6912⟩⟩ := Covers.leaf _ ([⟨1,1,147⟩,⟨1,2,227⟩,⟨2,0,75⟩,⟨2,2,144⟩,⟨9,1,97⟩,⟨9,2,71⟩,⟨10,0,38⟩,⟨10,2,82⟩,⟨12,0,15⟩,⟨12,1,128⟩] : List Trial) (by decide +kernel)
theorem leaf204 : Covers ⟨⟨16640,13568,12032,6912⟩,⟨15744,14208,11904,7296⟩,⟨15360,13824,12288,7680⟩,⟨15616,14080,12544,6912⟩⟩ := Covers.leaf _ ([⟨1,1,255⟩,⟨1,2,212⟩,⟨2,2,117⟩,⟨9,1,12⟩,⟨9,2,164⟩,⟨10,2,161⟩,⟨12,0,35⟩,⟨12,1,68⟩] : List Trial) (by decide +kernel)
theorem leaf205 : Covers ⟨⟨7936,6400,6400,3840⟩,⟨7680,6912,6144,3840⟩,⟨7808,7040,6272,3456⟩,⟨8320,6784,6016,3456⟩⟩ := Covers.leaf _ ([⟨1,1,212⟩,⟨1,2,223⟩,⟨2,0,34⟩,⟨2,2,113⟩,⟨9,1,43⟩,⟨9,2,135⟩,⟨10,2,152⟩,⟨12,0,26⟩,⟨12,1,86⟩] : List Trial) (by decide +kernel)
theorem leaf206 : Covers ⟨⟨4096,3328,3328,1536⟩,⟨3904,3520,3136,1728⟩,⟨3968,3200,3200,1920⟩,⟨4160,3392,3008,1728⟩⟩ := Covers.leaf _ ([⟨1,1,59⟩,⟨1,2,64⟩,⟨2,2,28⟩,⟨9,1,25⟩,⟨9,2,18⟩,⟨10,0,7⟩,⟨10,2,19⟩,⟨12,1,36⟩] : List Trial) (by decide +kernel)
theorem leaf207 : Covers ⟨⟨15744,14208,11904,7296⟩,⟨14848,14848,11776,7680⟩,⟨15360,13824,12288,7680⟩,⟨15104,13568,12032,8448⟩⟩ := Covers.leaf _ ([⟨1,1,163⟩,⟨1,2,246⟩,⟨2,0,53⟩,⟨2,2,75⟩,⟨4,1,61⟩,⟨9,1,145⟩,⟨9,2,14⟩,⟨10,0,55⟩,⟨10,2,52⟩,⟨12,0,17⟩,⟨12,1,143⟩] : List Trial) (by decide +kernel)
theorem leaf208 : Covers ⟨⟨31744,27136,24064,15360⟩,⟨33280,27136,24064,13824⟩,⟨31488,28416,23808,14592⟩,⟨30720,27648,24576,15360⟩⟩ := Covers.leaf _ ([⟨1,1,256⟩,⟨1,2,223⟩,⟨2,2,101⟩,⟨9,2,191⟩,⟨10,2,140⟩,⟨12,0,2⟩,⟨12,1,111⟩] : List Trial) (by decide +kernel)
theorem leaf209 : Covers ⟨⟨30208,27136,24064,16896⟩,⟨31744,27136,24064,15360⟩,⟨31488,28416,23808,14592⟩,⟨30720,27648,24576,15360⟩⟩ := Covers.leaf _ ([⟨1,1,60⟩,⟨1,2,52⟩,⟨2,2,33⟩,⟨9,1,6⟩,⟨9,2,37⟩,⟨10,2,42⟩,⟨12,0,12⟩,⟨12,1,15⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf210 : Covers ⟨⟨15872,13568,12032,7680⟩,⟨16640,13568,12032,6912⟩,⟨15872,12800,12800,7680⟩,⟨15360,13824,12288,7680⟩⟩ := Covers.leaf _ ([⟨1,1,129⟩,⟨1,2,216⟩,⟨2,0,109⟩,⟨2,2,121⟩,⟨9,1,25⟩,⟨9,2,153⟩,⟨10,2,165⟩,⟨12,0,38⟩,⟨12,1,68⟩] : List Trial) (by decide +kernel)
theorem leaf211 : Covers ⟨⟨15104,13568,12032,8448⟩,⟨15872,13568,12032,7680⟩,⟨15872,12800,12800,7680⟩,⟨15360,13824,12288,7680⟩⟩ := Covers.leaf _ ([⟨1,1,59⟩,⟨1,2,59⟩,⟨2,2,13⟩,⟨4,1,13⟩,⟨9,1,23⟩,⟨9,2,23⟩,⟨10,2,33⟩,⟨12,1,33⟩] : List Trial) (by decide +kernel)
theorem leaf212 : Covers ⟨⟨15872,13568,12032,7680⟩,⟨15104,13568,12032,8448⟩,⟨16000,12928,12160,8064⟩,⟨15872,12800,12800,7680⟩⟩ := Covers.leaf _ ([⟨1,1,58⟩,⟨1,2,61⟩,⟨4,1,26⟩,⟨9,1,28⟩,⟨9,2,16⟩,⟨10,0,4⟩,⟨10,2,27⟩,⟨12,1,36⟩] : List Trial) (by decide +kernel)
theorem leaf213 : Covers ⟨⟨16640,13568,12032,6912⟩,⟨15872,13568,12032,7680⟩,⟨16000,12928,12160,8064⟩,⟨15872,12800,12800,7680⟩⟩ := Covers.leaf _ ([⟨1,1,16⟩,⟨1,2,16⟩,⟨2,2,6⟩,⟨9,1,5⟩,⟨9,2,6⟩,⟨10,2,8⟩,⟨12,1,8⟩] : List Trial) (by decide +kernel)
theorem leaf214 : Covers ⟨⟨7680,6144,6144,4608⟩,⟨8000,6464,6080,4032⟩,⟨7552,6784,6016,4224⟩,⟨7936,6400,6400,3840⟩⟩ := Covers.leaf _ ([⟨1,1,44⟩,⟨1,2,62⟩,⟨2,0,10⟩,⟨2,2,8⟩,⟨4,1,21⟩,⟨9,1,33⟩,⟨9,2,10⟩,⟨10,0,10⟩,⟨10,2,18⟩,⟨12,1,40⟩] : List Trial) (by decide +kernel)
theorem leaf215 : Covers ⟨⟨2112,1536,1536,960⟩,⟨2304,1536,1536,768⟩,⟨2080,1696,1504,864⟩,⟨2048,1664,1664,768⟩⟩ := Covers.leaf _ ([⟨1,1,68⟩,⟨1,2,68⟩,⟨4,1,15⟩,⟨9,1,22⟩,⟨9,2,23⟩,⟨10,2,30⟩,⟨12,1,30⟩] : List Trial) (by decide +kernel)
theorem leaf216 : Covers ⟨⟨3968,3200,3200,1920⟩,⟨4096,3328,3328,1536⟩,⟨4224,3072,3072,1920⟩,⟨4160,3392,3008,1728⟩⟩ := Covers.leaf _ ([⟨1,1,64⟩,⟨1,2,64⟩,⟨4,1,23⟩,⟨9,1,26⟩,⟨9,2,20⟩,⟨10,2,29⟩,⟨12,1,31⟩] : List Trial) (by decide +kernel)
theorem leaf217 : Covers ⟨⟨3840,3072,3072,2304⟩,⟨3968,3200,3200,1920⟩,⟨4224,3072,3072,1920⟩,⟨4160,3392,3008,1728⟩⟩ := Covers.leaf _ ([⟨1,1,244⟩,⟨1,2,226⟩,⟨4,1,124⟩,⟨9,1,27⟩,⟨9,2,126⟩,⟨10,0,22⟩,⟨10,2,149⟩,⟨12,0,77⟩,⟨12,1,29⟩] : List Trial) (by decide +kernel)
theorem leaf218 : Covers ⟨⟨30464,28928,24320,14592⟩,⟨29696,29696,23552,15360⟩,⟨29440,29440,24832,14592⟩,⟨29696,28160,25088,15360⟩⟩ := Covers.leaf _ ([⟨1,1,47⟩,⟨1,2,51⟩,⟨2,0,11⟩,⟨2,2,37⟩,⟨9,1,14⟩,⟨9,2,30⟩,⟨10,0,1⟩,⟨10,2,35⟩,⟨12,0,6⟩,⟨12,1,24⟩] : List Trial) (by decide +kernel)
theorem leaf219 : Covers ⟨⟨60672,57600,49920,28416⟩,⟨62464,56320,50176,27648⟩,⟨60928,57856,48640,29184⟩,⟨59392,56320,50176,30720⟩⟩ := Covers.leaf _ ([⟨1,2,193⟩,⟨2,0,226⟩,⟨2,2,158⟩,⟨9,2,171⟩,⟨10,0,25⟩,⟨10,2,141⟩,⟨12,0,49⟩,⟨12,1,61⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf220 : Covers ⟨⟨58880,58880,49664,29184⟩,⟨60672,57600,49920,28416⟩,⟨60928,57856,48640,29184⟩,⟨59392,56320,50176,30720⟩⟩ := Covers.leaf _ ([⟨1,1,47⟩,⟨1,2,52⟩,⟨2,0,11⟩,⟨2,2,36⟩,⟨9,1,14⟩,⟨9,2,31⟩,⟨10,2,35⟩,⟨12,0,2⟩,⟨12,1,27⟩] : List Trial) (by decide +kernel)
theorem leaf221 : Covers ⟨⟨60672,57600,49920,28416⟩,⟨58880,58880,49664,29184⟩,⟨60416,57344,51200,27648⟩,⟨59392,56320,50176,30720⟩⟩ := Covers.leaf _ ([⟨1,1,169⟩,⟨1,2,230⟩,⟨2,0,49⟩,⟨2,2,147⟩,⟨9,1,96⟩,⟨9,2,79⟩,⟨10,0,28⟩,⟨10,2,89⟩,⟨12,1,138⟩] : List Trial) (by decide +kernel)
theorem leaf222 : Covers ⟨⟨62464,56320,50176,27648⟩,⟨60672,57600,49920,28416⟩,⟨60416,57344,51200,27648⟩,⟨59392,56320,50176,30720⟩⟩ := Covers.leaf _ ([⟨1,1,3⟩,⟨1,2,194⟩,⟨2,0,207⟩,⟨2,2,186⟩,⟨9,1,39⟩,⟨9,2,104⟩,⟨10,0,67⟩,⟨10,2,93⟩,⟨12,0,85⟩,⟨12,1,46⟩] : List Trial) (by decide +kernel)
theorem leaf223 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨30208,28672,25600,13824⟩,⟨29440,29440,24832,14592⟩,⟨29696,28160,25088,15360⟩⟩ := Covers.leaf _ ([⟨1,1,139⟩,⟨1,2,208⟩,⟨2,0,82⟩,⟨2,2,160⟩,⟨9,1,73⟩,⟨9,2,94⟩,⟨10,0,26⟩,⟨10,2,112⟩,⟨12,0,32⟩,⟨12,1,97⟩] : List Trial) (by decide +kernel)
theorem leaf224 : Covers ⟨⟨30208,28672,25600,13824⟩,⟨31232,28160,25088,13824⟩,⟨29440,27904,26368,14592⟩,⟨29696,28160,25088,15360⟩⟩ := Covers.leaf _ ([⟨1,1,61⟩,⟨1,2,189⟩,⟨2,0,161⟩,⟨2,2,175⟩,⟨9,1,21⟩,⟨9,2,132⟩,⟨10,0,44⟩,⟨10,2,122⟩,⟨12,0,76⟩,⟨12,1,43⟩] : List Trial) (by decide +kernel)
theorem leaf225 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨30208,28672,25600,13824⟩,⟨29440,27904,26368,14592⟩,⟨29696,28160,25088,15360⟩⟩ := Covers.leaf _ ([⟨1,1,188⟩,⟨1,2,203⟩,⟨2,0,44⟩,⟨2,2,152⟩,⟨9,1,55⟩,⟨9,2,120⟩,⟨10,0,6⟩,⟨10,2,139⟩,⟨12,0,25⟩,⟨12,1,92⟩] : List Trial) (by decide +kernel)
theorem leaf226 : Covers ⟨⟨14848,13312,13312,7680⟩,⟨14720,13952,13184,7296⟩,⟨14848,14080,12544,7680⟩,⟨15616,14080,12544,6912⟩⟩ := Covers.leaf _ ([⟨1,1,751⟩,⟨1,2,609⟩,⟨2,0,206⟩,⟨2,2,610⟩,⟨4,0,144⟩,⟨9,1,80⟩,⟨9,2,601⟩,⟨10,0,42⟩,⟨10,2,622⟩,⟨12,0,197⟩,⟨12,1,234⟩] : List Trial) (by decide +kernel)
theorem leaf227 : Covers ⟨⟨15616,13312,13312,6912⟩,⟨16384,13312,13312,6144⟩,⟨15488,13952,13184,6528⟩,⟨15616,14080,12544,6912⟩⟩ := Covers.leaf _ ([⟨1,1,46⟩,⟨1,2,66⟩,⟨2,0,9⟩,⟨4,1,29⟩,⟨9,1,32⟩,⟨9,2,11⟩,⟨10,0,7⟩,⟨10,2,18⟩,⟨12,1,38⟩] : List Trial) (by decide +kernel)
theorem leaf228 : Covers ⟨⟨14848,13312,13312,7680⟩,⟨15616,13312,13312,6912⟩,⟨15488,13952,13184,6528⟩,⟨15616,14080,12544,6912⟩⟩ := Covers.leaf _ ([⟨1,1,985⟩,⟨1,2,812⟩,⟨2,2,39⟩,⟨4,1,524⟩,⟨9,1,141⟩,⟨9,2,520⟩,⟨10,2,675⟩,⟨12,0,255⟩,⟨12,1,145⟩] : List Trial) (by decide +kernel)
theorem leaf229 : Covers ⟨⟨30208,28672,25600,13824⟩,⟨31232,28160,25088,13824⟩,⟨29440,27904,26368,14592⟩,⟨30976,27904,26368,13056⟩⟩ := Covers.leaf _ ([⟨1,2,750⟩,⟨2,0,892⟩,⟨2,2,701⟩,⟨9,1,10⟩,⟨9,2,609⟩,⟨10,0,185⟩,⟨10,2,501⟩,⟨12,0,283⟩,⟨12,1,166⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf230 : Covers ⟨⟨60160,57088,52480,26880⟩,⟨61952,55808,52736,26112⟩,⟨60416,57344,51200,27648⟩,⟨58880,55808,52736,29184⟩⟩ := Covers.leaf _ ([⟨1,1,131⟩,⟨1,2,779⟩,⟨2,0,684⟩,⟨2,2,795⟩,⟨9,1,129⟩,⟨9,2,396⟩,⟨10,0,389⟩,⟨10,2,231⟩,⟨12,0,362⟩,⟨12,1,201⟩] : List Trial) (by decide +kernel)
theorem leaf231 : Covers ⟨⟨58368,58368,52224,27648⟩,⟨60160,57088,52480,26880⟩,⟨60416,57344,51200,27648⟩,⟨58880,55808,52736,29184⟩⟩ := Covers.leaf _ ([⟨1,1,189⟩,⟨1,2,209⟩,⟨2,0,44⟩,⟨2,2,145⟩,⟨9,1,58⟩,⟨9,2,124⟩,⟨10,0,1⟩,⟨10,2,138⟩,⟨12,0,8⟩,⟨12,1,107⟩] : List Trial) (by decide +kernel)
theorem leaf232 : Covers ⟨⟨30464,27392,25856,14592⟩,⟨31232,28160,25088,13824⟩,⟨29440,27904,26368,14592⟩,⟨30976,27904,26368,13056⟩⟩ := Covers.leaf _ ([⟨1,1,3394⟩,⟨1,2,5794⟩,⟨2,0,4179⟩,⟨2,2,5433⟩,⟨9,2,4998⟩,⟨10,0,752⟩,⟨10,2,5071⟩,⟨12,0,2552⟩,⟨12,1,595⟩] : List Trial) (by decide +kernel)
theorem leaf233 : Covers ⟨⟨60672,54528,52992,28416⟩,⟨61952,55808,52736,26112⟩,⟨60928,54784,51712,29184⟩,⟨58880,55808,52736,29184⟩⟩ := Covers.leaf _ ([⟨1,1,105244⟩,⟨1,2,180425⟩,⟨2,0,129701⟩,⟨2,2,155531⟩,⟨9,2,161755⟩,⟨10,0,9721⟩,⟨10,2,165251⟩,⟨12,0,62308⟩,⟨12,1,30065⟩] : List Trial) (by decide +kernel)
theorem leaf234 : Covers ⟨⟨59392,53248,53248,30720⟩,⟨60672,54528,52992,28416⟩,⟨60928,54784,51712,29184⟩,⟨58880,55808,52736,29184⟩⟩ := Covers.leaf _ ([⟨1,1,46⟩,⟨1,2,55⟩,⟨2,0,12⟩,⟨2,2,33⟩,⟨9,1,17⟩,⟨9,2,29⟩,⟨10,2,34⟩,⟨12,1,31⟩] : List Trial) (by decide +kernel)
theorem leaf235 : Covers ⟨⟨120320,114176,104960,53760⟩,⟨116736,116736,104448,55296⟩,⟨118784,112640,106496,55296⟩,⟨119808,113664,107520,52224⟩⟩ := Covers.leaf _ ([⟨1,1,137⟩,⟨1,2,225⟩,⟨2,0,81⟩,⟨2,2,150⟩,⟨9,1,86⟩,⟨9,2,91⟩,⟨10,0,26⟩,⟨10,2,95⟩,⟨12,1,134⟩] : List Trial) (by decide +kernel)
theorem leaf236 : Covers ⟨⟨123904,111616,105472,52224⟩,⟨120320,114176,104960,53760⟩,⟨118784,112640,106496,55296⟩,⟨119808,113664,107520,52224⟩⟩ := Covers.leaf _ ([⟨1,1,200⟩,⟨1,2,197⟩,⟨2,0,48⟩,⟨2,2,143⟩,⟨9,1,20⟩,⟨9,2,155⟩,⟨10,2,162⟩,⟨12,0,36⟩,⟨12,1,63⟩] : List Trial) (by decide +kernel)
theorem leaf237 : Covers ⟨⟨60416,54272,54272,27648⟩,⟨59392,56320,53248,27648⟩,⟨59904,56832,53760,26112⟩,⟨61952,55808,52736,26112⟩⟩ := Covers.leaf _ ([⟨1,1,737⟩,⟨1,2,787⟩,⟨2,0,243⟩,⟨2,2,588⟩,⟨9,1,86⟩,⟨9,2,603⟩,⟨10,0,21⟩,⟨10,2,626⟩,⟨12,0,159⟩,⟨12,1,246⟩] : List Trial) (by decide +kernel)
theorem leaf238 : Covers ⟨⟨30720,27648,27648,12288⟩,⟨29952,28416,26880,13056⟩,⟨30208,27136,27136,13824⟩,⟨30976,27904,26368,13056⟩⟩ := Covers.leaf _ ([⟨1,1,45⟩,⟨1,2,60⟩,⟨2,0,10⟩,⟨2,2,35⟩,⟨9,1,24⟩,⟨9,2,20⟩,⟨10,0,7⟩,⟨10,2,22⟩,⟨12,1,35⟩] : List Trial) (by decide +kernel)
theorem leaf239 : Covers ⟨⟨120320,114176,104960,53760⟩,⟨116736,116736,104448,55296⟩,⟨118784,112640,106496,55296⟩,⟨117760,111616,105472,58368⟩⟩ := Covers.leaf _ ([⟨1,1,178⟩,⟨1,2,221⟩,⟨2,0,46⟩,⟨2,2,146⟩,⟨9,1,78⟩,⟨9,2,102⟩,⟨10,0,16⟩,⟨10,2,110⟩,⟨12,1,128⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf240 : Covers ⟨⟨123904,111616,105472,52224⟩,⟨120320,114176,104960,53760⟩,⟨118784,112640,106496,55296⟩,⟨117760,111616,105472,58368⟩⟩ := Covers.leaf _ ([⟨1,1,251⟩,⟨1,2,784⟩,⟨2,0,521⟩,⟨2,2,864⟩,⟨9,1,187⟩,⟨9,2,270⟩,⟨10,0,517⟩,⟨10,2,77⟩,⟨12,0,437⟩,⟨12,1,189⟩] : List Trial) (by decide +kernel)
theorem leaf241 : Covers ⟨⟨120832,111616,105472,55296⟩,⟨123904,111616,105472,52224⟩,⟨120832,108544,108544,55296⟩,⟨118784,112640,106496,55296⟩⟩ := Covers.leaf _ ([⟨1,1,133⟩,⟨1,2,194⟩,⟨2,0,112⟩,⟨2,2,147⟩,⟨9,1,18⟩,⟨9,2,156⟩,⟨10,2,166⟩,⟨12,0,42⟩,⟨12,1,56⟩] : List Trial) (by decide +kernel)
theorem leaf242 : Covers ⟨⟨117760,111616,105472,58368⟩,⟨120832,111616,105472,55296⟩,⟨120832,108544,108544,55296⟩,⟨118784,112640,106496,55296⟩⟩ := Covers.leaf _ ([⟨1,1,57⟩,⟨1,2,57⟩,⟨2,2,16⟩,⟨4,1,16⟩,⟨9,1,23⟩,⟨9,2,23⟩,⟨10,2,32⟩,⟨12,1,32⟩] : List Trial) (by decide +kernel)
theorem leaf243 : Covers ⟨⟨120832,111616,105472,55296⟩,⟨117760,111616,105472,58368⟩,⟨121344,109056,105984,56832⟩,⟨120832,108544,108544,55296⟩⟩ := Covers.leaf _ ([⟨1,1,220⟩,⟨1,2,237⟩,⟨2,2,2⟩,⟨4,1,128⟩,⟨9,1,114⟩,⟨9,2,66⟩,⟨10,0,14⟩,⟨10,2,105⟩,⟨12,1,139⟩] : List Trial) (by decide +kernel)
theorem leaf244 : Covers ⟨⟨123904,111616,105472,52224⟩,⟨120832,111616,105472,55296⟩,⟨121344,109056,105984,56832⟩,⟨120832,108544,108544,55296⟩⟩ := Covers.leaf _ ([⟨1,1,63⟩,⟨1,2,50⟩,⟨2,2,36⟩,⟨9,1,5⟩,⟨9,2,38⟩,⟨10,2,41⟩,⟨12,0,10⟩,⟨12,1,14⟩] : List Trial) (by decide +kernel)
theorem leaf245 : Covers ⟨⟨59392,53248,53248,30720⟩,⟨60672,54528,52992,28416⟩,⟨58880,55808,52736,29184⟩,⟨60416,54272,54272,27648⟩⟩ := Covers.leaf _ ([⟨1,1,41⟩,⟨1,2,61⟩,⟨2,0,10⟩,⟨2,2,9⟩,⟨4,1,26⟩,⟨9,1,32⟩,⟨9,2,11⟩,⟨10,0,10⟩,⟨10,2,17⟩,⟨12,1,39⟩] : List Trial) (by decide +kernel)
theorem leaf246 : Covers ⟨⟨15616,13312,13312,6912⟩,⟨16384,13312,13312,6144⟩,⟨15488,13952,13184,6528⟩,⟨15360,13824,13824,6144⟩⟩ := Covers.leaf _ ([⟨1,1,245⟩,⟨1,2,245⟩,⟨4,1,106⟩,⟨9,1,92⟩,⟨9,2,91⟩,⟨10,2,122⟩,⟨12,1,123⟩] : List Trial) (by decide +kernel)
theorem leaf247 : Covers ⟨⟨30208,27136,27136,13824⟩,⟨30720,27648,27648,12288⟩,⟨31232,26624,26624,13824⟩,⟨30976,27904,26368,13056⟩⟩ := Covers.leaf _ ([⟨1,1,234⟩,⟨1,2,241⟩,⟨4,1,122⟩,⟨9,1,106⟩,⟨9,2,77⟩,⟨10,2,117⟩,⟨12,1,127⟩] : List Trial) (by decide +kernel)
theorem leaf248 : Covers ⟨⟨29696,26624,26624,15360⟩,⟨30208,27136,27136,13824⟩,⟨31232,26624,26624,13824⟩,⟨30976,27904,26368,13056⟩⟩ := Covers.leaf _ ([⟨1,1,948⟩,⟨1,2,821⟩,⟨4,1,602⟩,⟨9,1,170⟩,⟨9,2,458⟩,⟨10,0,93⟩,⟨10,2,557⟩,⟨12,0,275⟩,⟨12,1,173⟩] : List Trial) (by decide +kernel)
theorem leaf249 : Covers ⟨⟨29952,28416,26880,13056⟩,⟨29184,29184,26112,13824⟩,⟨28928,28928,27392,13056⟩,⟨29184,27648,27648,13824⟩⟩ := Covers.leaf _ ([⟨1,1,798⟩,⟨1,2,643⟩,⟨2,0,146⟩,⟨2,2,643⟩,⟨4,0,122⟩,⟨9,1,166⟩,⟨9,2,519⟩,⟨10,0,53⟩,⟨10,2,560⟩,⟨12,0,146⟩,⟨12,1,300⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf250 : Covers ⟨⟨119808,110592,110592,52224⟩,⟨122880,110592,110592,49152⟩,⟨119296,113152,110080,50688⟩,⟨119808,113664,107520,52224⟩⟩ := Covers.leaf _ ([⟨1,1,45⟩,⟨1,2,62⟩,⟨2,0,7⟩,⟨4,1,36⟩,⟨9,1,30⟩,⟨9,2,13⟩,⟨10,0,8⟩,⟨10,2,18⟩,⟨12,1,37⟩] : List Trial) (by decide +kernel)
theorem leaf251 : Covers ⟨⟨116736,110592,110592,55296⟩,⟨119808,110592,110592,52224⟩,⟨119296,113152,110080,50688⟩,⟨119808,113664,107520,52224⟩⟩ := Covers.leaf _ ([⟨1,1,235⟩,⟨1,2,186⟩,⟨2,2,39⟩,⟨4,1,136⟩,⟨9,1,26⟩,⟨9,2,123⟩,⟨10,0,35⟩,⟨10,2,134⟩,⟨12,0,84⟩,⟨12,1,26⟩] : List Trial) (by decide +kernel)
theorem leaf252 : Covers ⟨⟨235520,229376,217088,104448⟩,⟨239616,227328,215040,104448⟩,⟨232448,226304,220160,107520⟩,⟨238592,226304,220160,101376⟩⟩ := Covers.leaf _ ([⟨1,2,178⟩,⟨2,0,231⟩,⟨2,2,182⟩,⟨9,2,154⟩,⟨10,0,45⟩,⟨10,2,127⟩,⟨12,0,66⟩,⟨12,1,41⟩] : List Trial) (by decide +kernel)
theorem leaf253 : Covers ⟨⟨231424,231424,219136,104448⟩,⟨235520,229376,217088,104448⟩,⟨232448,226304,220160,107520⟩,⟨238592,226304,220160,101376⟩⟩ := Covers.leaf _ ([⟨1,1,567⟩,⟨1,2,963⟩,⟨2,0,158⟩,⟨2,2,185⟩,⟨4,1,515⟩,⟨9,1,603⟩,⟨10,0,274⟩,⟨10,2,146⟩,⟨12,0,169⟩,⟨12,1,516⟩] : List Trial) (by decide +kernel)
theorem leaf254 : Covers ⟨⟨116736,110592,110592,55296⟩,⟨116224,113152,110080,53760⟩,⟨119296,113152,110080,50688⟩,⟨119808,113664,107520,52224⟩⟩ := Covers.leaf _ ([⟨1,1,228⟩,⟨1,2,176⟩,⟨2,0,24⟩,⟨2,2,165⟩,⟨9,2,166⟩,⟨10,0,5⟩,⟨10,2,170⟩,⟨12,0,56⟩,⟨12,1,33⟩] : List Trial) (by decide +kernel)
theorem leaf255 : Covers ⟨⟨59648,56576,55040,25344⟩,⟨57856,57856,54784,26112⟩,⟨59392,56320,56320,24576⟩,⟨58368,55296,55296,27648⟩⟩ := Covers.leaf _ ([⟨1,1,527⟩,⟨1,2,927⟩,⟨2,0,235⟩,⟨2,2,700⟩,⟨9,1,511⟩,⟨9,2,111⟩,⟨10,0,238⟩,⟨10,2,208⟩,⟨12,0,143⟩,⟨12,1,496⟩] : List Trial) (by decide +kernel)
theorem leaf256 : Covers ⟨⟨119808,110592,110592,52224⟩,⟨122880,110592,110592,49152⟩,⟨119296,113152,110080,50688⟩,⟨118784,112640,112640,49152⟩⟩ := Covers.leaf _ ([⟨1,1,231⟩,⟨1,2,232⟩,⟨2,0,1⟩,⟨4,1,131⟩,⟨9,1,92⟩,⟨9,2,92⟩,⟨10,2,122⟩,⟨12,1,122⟩] : List Trial) (by decide +kernel)
theorem leaf257 : Covers ⟨⟨116736,110592,110592,55296⟩,⟨119808,110592,110592,52224⟩,⟨119296,113152,110080,50688⟩,⟨118784,112640,112640,49152⟩⟩ := Covers.leaf _ ([⟨1,1,203⟩,⟨1,2,191⟩,⟨4,1,208⟩,⟨9,1,51⟩,⟨9,2,66⟩,⟨10,0,100⟩,⟨10,2,60⟩,⟨12,0,121⟩,⟨12,1,23⟩] : List Trial) (by decide +kernel)
theorem leaf258 : Covers ⟨⟨115200,115200,112128,50688⟩,⟨115712,115712,109568,52224⟩,⟨115712,112640,112640,52224⟩,⟨118784,112640,112640,49152⟩⟩ := Covers.leaf _ ([⟨1,1,553⟩,⟨1,2,962⟩,⟨2,0,154⟩,⟨2,2,182⟩,⟨4,1,537⟩,⟨9,1,600⟩,⟨9,2,9⟩,⟨10,0,266⟩,⟨10,2,148⟩,⟨12,0,165⟩,⟨12,1,520⟩] : List Trial) (by decide +kernel)
theorem leaf259 : Covers ⟨⟨233472,227328,227328,98304⟩,⟨237568,225280,225280,98304⟩,⟨230400,230400,224256,101376⟩,⟨231424,225280,225280,104448⟩⟩ := Covers.leaf _ ([⟨1,1,733⟩,⟨1,2,266⟩,⟨4,0,645⟩,⟨4,1,734⟩,⟨9,1,523⟩,⟨9,2,80⟩,⟨10,0,288⟩,⟨10,2,158⟩,⟨12,0,178⟩,⟨12,1,491⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf260 : Covers ⟨⟨229376,229376,229376,98304⟩,⟨233472,227328,227328,98304⟩,⟨230400,230400,224256,101376⟩,⟨231424,225280,225280,104448⟩⟩ := Covers.leaf _ ([⟨1,1,49⟩,⟨1,2,857⟩,⟨2,0,692⟩,⟨2,2,224⟩,⟨4,0,65⟩,⟨4,1,494⟩,⟨9,1,497⟩,⟨9,2,137⟩,⟨10,0,223⟩,⟨10,2,226⟩,⟨12,0,130⟩,⟨12,1,501⟩] : List Trial) (by decide +kernel)
theorem leaf261 : Covers ⟨⟨58368,55296,55296,27648⟩,⟨57856,56320,56320,26112⟩,⟨59392,56320,56320,24576⟩,⟨57856,57856,54784,26112⟩⟩ := Covers.leaf _ ([⟨1,1,460⟩,⟨1,2,953⟩,⟨2,0,270⟩,⟨2,2,151⟩,⟨4,1,548⟩,⟨9,1,558⟩,⟨9,2,72⟩,⟨10,0,235⟩,⟨10,2,190⟩,⟨12,0,131⟩,⟨12,1,528⟩] : List Trial) (by decide +kernel)
theorem leaf262 : Covers ⟨⟨29952,28416,26880,13056⟩,⟨29184,29184,26112,13824⟩,⟨30208,27136,27136,13824⟩,⟨29184,27648,27648,13824⟩⟩ := Covers.leaf _ ([⟨1,1,7326⟩,⟨1,2,7021⟩,⟨4,1,4448⟩,⟨9,1,2758⟩,⟨9,2,2962⟩,⟨10,2,4336⟩,⟨12,0,630⟩,⟨12,1,3288⟩] : List Trial) (by decide +kernel)
theorem leaf263 : Covers ⟨⟨59904,55296,55296,26112⟩,⟨61440,55296,55296,24576⟩,⟨59904,56832,53760,26112⟩,⟨60416,54272,54272,27648⟩⟩ := Covers.leaf _ ([⟨1,1,57⟩,⟨1,2,60⟩,⟨4,1,33⟩,⟨9,1,27⟩,⟨9,2,19⟩,⟨10,2,29⟩,⟨12,1,32⟩] : List Trial) (by decide +kernel)
theorem leaf264 : Covers ⟨⟨120320,111104,108032,53760⟩,⟨119808,113664,107520,52224⟩,⟨116736,110592,110592,55296⟩,⟨119808,110592,110592,52224⟩⟩ := Covers.leaf _ ([⟨1,1,218⟩,⟨1,2,192⟩,⟨2,2,182⟩,⟨4,1,6⟩,⟨9,1,37⟩,⟨9,2,101⟩,⟨10,0,70⟩,⟨10,2,89⟩,⟨12,0,87⟩,⟨12,1,42⟩] : List Trial) (by decide +kernel)
theorem leaf265 : Covers ⟨⟨237568,219136,219136,110592⟩,⟨233472,221184,221184,110592⟩,⟨240640,222208,216064,107520⟩,⟨239616,221184,221184,104448⟩⟩ := Covers.leaf _ ([⟨1,1,230⟩,⟨1,2,196⟩,⟨2,2,169⟩,⟨9,1,27⟩,⟨9,2,129⟩,⟨10,0,46⟩,⟨10,2,108⟩,⟨12,0,51⟩,⟨12,1,68⟩] : List Trial) (by decide +kernel)
theorem leaf266 : Covers ⟨⟨241664,217088,217088,110592⟩,⟨237568,219136,219136,110592⟩,⟨240640,222208,216064,107520⟩,⟨239616,221184,221184,104448⟩⟩ := Covers.leaf _ ([⟨1,1,56⟩,⟨1,2,59⟩,⟨4,1,33⟩,⟨9,1,27⟩,⟨9,2,19⟩,⟨10,2,30⟩,⟨12,1,32⟩] : List Trial) (by decide +kernel)
theorem leaf267 : Covers ⟨⟨14848,13312,13312,7680⟩,⟨15104,13568,13568,6912⟩,⟨14592,13824,13824,6912⟩,⟨14592,14592,13056,6912⟩⟩ := Covers.leaf _ ([⟨1,1,902⟩,⟨1,2,905⟩,⟨2,0,4⟩,⟨4,1,526⟩,⟨9,1,366⟩,⟨9,2,369⟩,⟨10,2,513⟩,⟨12,0,1⟩,⟨12,1,510⟩] : List Trial) (by decide +kernel)
theorem leaf268 : Covers ⟨⟨7680,6912,6144,3840⟩,⟨7424,7424,5888,3840⟩,⟨7808,7040,6272,3456⟩,⟨7424,6656,6656,3840⟩⟩ := Covers.leaf _ ([⟨1,1,233⟩,⟨1,2,233⟩,⟨2,2,60⟩,⟨4,1,59⟩,⟨9,1,92⟩,⟨9,2,92⟩,⟨10,2,128⟩,⟨12,1,128⟩] : List Trial) (by decide +kernel)
theorem leaf269 : Covers ⟨⟨15744,13440,12672,7296⟩,⟨15616,14080,12544,6912⟩,⟨15360,13824,12288,7680⟩,⟨14848,13312,13312,7680⟩⟩ := Covers.leaf _ ([⟨1,1,63⟩,⟨1,2,48⟩,⟨2,2,36⟩,⟨9,2,41⟩,⟨10,2,44⟩,⟨12,0,17⟩,⟨12,1,7⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf270 : Covers ⟨⟨30720,26112,26112,15360⟩,⟨29696,26624,26624,15360⟩,⟨31488,26880,25344,14592⟩,⟨30720,27648,24576,15360⟩⟩ := Covers.leaf _ ([⟨1,1,251⟩,⟨1,2,165⟩,⟨2,2,138⟩,⟨4,0,29⟩,⟨9,1,7⟩,⟨9,2,162⟩,⟨10,2,171⟩,⟨12,0,55⟩,⟨12,1,47⟩] : List Trial) (by decide +kernel)
theorem leaf271 : Covers ⟨⟨31744,25600,25600,15360⟩,⟨30720,26112,26112,15360⟩,⟨31488,26880,25344,14592⟩,⟨30720,27648,24576,15360⟩⟩ := Covers.leaf _ ([⟨1,1,60⟩,⟨1,2,61⟩,⟨4,1,27⟩,⟨9,1,26⟩,⟨9,2,19⟩,⟨10,2,32⟩,⟨12,1,33⟩] : List Trial) (by decide +kernel)
theorem leaf272 : Covers ⟨⟨7808,6656,6656,3456⟩,⟨8192,6656,6656,3072⟩,⟨7808,7040,6272,3456⟩,⟨7936,6400,6400,3840⟩⟩ := Covers.leaf _ ([⟨1,1,65⟩,⟨1,2,59⟩,⟨4,1,26⟩,⟨9,1,9⟩,⟨9,2,36⟩,⟨10,2,33⟩,⟨12,1,27⟩] : List Trial) (by decide +kernel)
theorem leaf273 : Covers ⟨⟨15744,13440,12672,7296⟩,⟨15616,14080,12544,6912⟩,⟨14848,13312,13312,7680⟩,⟨15616,13312,13312,6912⟩⟩ := Covers.leaf _ ([⟨1,1,1009⟩,⟨1,2,843⟩,⟨2,2,482⟩,⟨4,1,5⟩,⟨9,2,726⟩,⟨10,2,612⟩,⟨12,0,35⟩,⟨12,1,384⟩] : List Trial) (by decide +kernel)
theorem leaf274 : Covers ⟨⟨30720,26112,26112,15360⟩,⟨29696,26624,26624,15360⟩,⟨31488,26880,25344,14592⟩,⟨31232,26624,26624,13824⟩⟩ := Covers.leaf _ ([⟨1,1,1009⟩,⟨1,2,844⟩,⟨2,2,485⟩,⟨9,2,727⟩,⟨10,2,610⟩,⟨12,0,30⟩,⟨12,1,391⟩] : List Trial) (by decide +kernel)
theorem leaf275 : Covers ⟨⟨31744,25600,25600,15360⟩,⟨30720,26112,26112,15360⟩,⟨31488,26880,25344,14592⟩,⟨31232,26624,26624,13824⟩⟩ := Covers.leaf _ ([⟨1,1,60⟩,⟨1,2,61⟩,⟨4,1,27⟩,⟨9,1,26⟩,⟨9,2,19⟩,⟨10,2,31⟩,⟨12,1,32⟩] : List Trial) (by decide +kernel)
theorem leaf276 : Covers ⟨⟨1920,1536,1536,1152⟩,⟨1984,1600,1600,960⟩,⟨1856,1664,1664,960⟩,⟨1856,1856,1472,960⟩⟩ := Covers.leaf _ ([⟨1,1,928⟩,⟨1,2,930⟩,⟨2,0,2⟩,⟨4,1,428⟩,⟨9,1,367⟩,⟨9,2,369⟩,⟨10,2,536⟩,⟨12,1,535⟩] : List Trial) (by decide +kernel)
theorem leaf277 : Covers ⟨⟨3776,3776,2624,2112⟩,⟨3840,3840,2304,2304⟩,⟨3840,3456,2688,2304⟩,⟨3584,3584,2816,2304⟩⟩ := Covers.leaf _ ([⟨1,1,96⟩,⟨1,2,166⟩,⟨2,0,127⟩,⟨2,2,50⟩,⟨4,0,11⟩,⟨4,1,92⟩,⟨9,1,9⟩,⟨9,2,165⟩,⟨10,0,28⟩,⟨10,2,149⟩,⟨12,0,75⟩,⟨12,1,57⟩] : List Trial) (by decide +kernel)
theorem leaf278 : Covers ⟨⟨7552,7168,5632,4224⟩,⟨7680,6912,5376,4608⟩,⟨7552,7552,5248,4224⟩,⟨7168,7168,5632,4608⟩⟩ := Covers.leaf _ ([⟨1,1,6⟩,⟨1,2,24⟩,⟨2,0,50⟩,⟨2,2,8⟩,⟨4,0,23⟩,⟨4,1,25⟩,⟨9,1,22⟩,⟨9,2,22⟩,⟨10,0,8⟩,⟨10,2,30⟩,⟨12,0,8⟩,⟨12,1,29⟩] : List Trial) (by decide +kernel)
theorem leaf279 : Covers ⟨⟨7424,7424,5888,3840⟩,⟨7552,7168,5632,4224⟩,⟨7552,7552,5248,4224⟩,⟨7168,7168,5632,4608⟩⟩ := Covers.leaf _ ([⟨1,1,5⟩,⟨1,2,46⟩,⟨2,0,48⟩,⟨2,2,49⟩,⟨9,1,16⟩,⟨9,2,17⟩,⟨10,0,22⟩,⟨10,2,15⟩,⟨12,0,23⟩,⟨12,1,13⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf280 : Covers ⟨⟨3776,3392,3008,2112⟩,⟨3840,3072,3072,2304⟩,⟨3840,3456,2688,2304⟩,⟨3584,3584,2816,2304⟩⟩ := Covers.leaf _ ([⟨1,1,166⟩,⟨1,2,160⟩,⟨2,0,51⟩,⟨2,2,95⟩,⟨4,0,52⟩,⟨4,1,43⟩,⟨9,1,140⟩,⟨9,2,25⟩,⟨10,0,61⟩,⟨10,2,66⟩,⟨12,0,19⟩,⟨12,1,144⟩] : List Trial) (by decide +kernel)
theorem leaf281 : Covers ⟨⟨7552,7168,5632,4224⟩,⟨7680,6912,5376,4608⟩,⟨7552,6784,6016,4224⟩,⟨7168,7168,5632,4608⟩⟩ := Covers.leaf _ ([⟨1,1,16⟩,⟨1,2,38⟩,⟨2,0,39⟩,⟨2,2,29⟩,⟨4,0,9⟩,⟨4,1,6⟩,⟨9,1,11⟩,⟨9,2,34⟩,⟨10,0,1⟩,⟨10,2,39⟩,⟨12,0,9⟩,⟨12,1,24⟩] : List Trial) (by decide +kernel)
theorem leaf282 : Covers ⟨⟨7424,7424,5888,3840⟩,⟨7552,7168,5632,4224⟩,⟨7552,6784,6016,4224⟩,⟨7168,7168,5632,4608⟩⟩ := Covers.leaf _ ([⟨1,1,214⟩,⟨1,2,182⟩,⟨2,0,4⟩,⟨2,2,94⟩,⟨4,1,94⟩,⟨9,1,61⟩,⟨9,2,63⟩,⟨10,0,125⟩,⟨10,2,30⟩,⟨12,0,120⟩,⟨12,1,36⟩] : List Trial) (by decide +kernel)
theorem leaf283 : Covers ⟨⟨7424,6656,5888,4608⟩,⟨7168,7168,5632,4608⟩,⟨7552,6784,6016,4224⟩,⟨7040,7040,6272,4224⟩⟩ := Covers.leaf _ ([⟨1,1,45⟩,⟨1,2,203⟩,⟨2,0,156⟩,⟨2,2,139⟩,⟨4,1,25⟩,⟨9,1,97⟩,⟨9,2,60⟩,⟨10,0,68⟩,⟨10,2,75⟩,⟨12,0,56⟩,⟨12,1,99⟩] : List Trial) (by decide +kernel)
theorem leaf284 : Covers ⟨⟨7680,6144,6144,4608⟩,⟨7424,6656,5888,4608⟩,⟨7552,6784,6016,4224⟩,⟨7040,7040,6272,4224⟩⟩ := Covers.leaf _ ([⟨1,1,555⟩,⟨2,0,322⟩,⟨4,0,673⟩,⟨4,1,635⟩,⟨9,1,178⟩,⟨9,2,480⟩,⟨10,0,274⟩,⟨10,2,386⟩,⟨12,0,293⟩,⟨12,1,300⟩] : List Trial) (by decide +kernel)
theorem leaf285 : Covers ⟨⟨7296,7296,5760,4224⟩,⟨7168,7168,5632,4608⟩,⟨7552,6784,6016,4224⟩,⟨7040,7040,6272,4224⟩⟩ := Covers.leaf _ ([⟨1,1,86⟩,⟨1,2,169⟩,⟨2,0,133⟩,⟨2,2,158⟩,⟨4,0,7⟩,⟨4,1,8⟩,⟨9,1,23⟩,⟨9,2,139⟩,⟨10,0,38⟩,⟨10,2,131⟩,⟨12,0,78⟩,⟨12,1,55⟩] : List Trial) (by decide +kernel)
theorem leaf286 : Covers ⟨⟨14464,14464,12160,8064⟩,⟨14848,14848,11776,7680⟩,⟨14592,14592,11520,8448⟩,⟨15104,13568,12032,8448⟩⟩ := Covers.leaf _ ([⟨1,1,151⟩,⟨1,2,193⟩,⟨2,0,80⟩,⟨4,1,136⟩,⟨9,1,40⟩,⟨9,2,132⟩,⟨10,0,15⟩,⟨10,2,150⟩,⟨12,0,53⟩,⟨12,1,74⟩] : List Trial) (by decide +kernel)
theorem leaf287 : Covers ⟨⟨14080,14080,12544,8448⟩,⟨14464,14464,12160,8064⟩,⟨14592,14592,11520,8448⟩,⟨15104,13568,12032,8448⟩⟩ := Covers.leaf _ ([⟨1,1,329⟩,⟨1,2,592⟩,⟨2,0,562⟩,⟨4,0,121⟩,⟨4,1,607⟩,⟨9,1,96⟩,⟨9,2,567⟩,⟨10,0,179⟩,⟨10,2,507⟩,⟨12,0,304⟩,⟨12,1,233⟩] : List Trial) (by decide +kernel)
theorem leaf288 : Covers ⟨⟨7424,6656,5888,4608⟩,⟨7168,7168,5632,4608⟩,⟨7168,6400,6400,4608⟩,⟨7040,7040,6272,4224⟩⟩ := Covers.leaf _ ([⟨1,1,696⟩,⟨1,2,686⟩,⟨2,0,182⟩,⟨2,2,603⟩,⟨4,0,70⟩,⟨9,1,218⟩,⟨9,2,471⟩,⟨10,0,21⟩,⟨10,2,619⟩,⟨12,0,194⟩,⟨12,1,337⟩] : List Trial) (by decide +kernel)
theorem leaf289 : Covers ⟨⟨14720,13184,12416,8832⟩,⟨15360,12288,12288,9216⟩,⟨14848,13312,11776,9216⟩,⟨14336,12800,12800,9216⟩⟩ := Covers.leaf _ ([⟨1,1,143⟩,⟨1,2,152⟩,⟨2,0,70⟩,⟨4,0,45⟩,⟨4,1,141⟩,⟨9,1,30⟩,⟨9,2,137⟩,⟨10,0,30⟩,⟨10,2,137⟩,⟨12,0,69⟩,⟨12,1,69⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf290 : Covers ⟨⟨14080,14080,12544,8448⟩,⟨14720,13184,12416,8832⟩,⟨14848,13312,11776,9216⟩,⟨14336,12800,12800,9216⟩⟩ := Covers.leaf _ ([⟨1,1,804⟩,⟨1,2,720⟩,⟨2,0,101⟩,⟨2,2,435⟩,⟨4,1,159⟩,⟨9,1,93⟩,⟨9,2,595⟩,⟨10,2,687⟩,⟨12,0,256⟩,⟨12,1,246⟩] : List Trial) (by decide +kernel)
theorem leaf291 : Covers ⟨⟨6912,6912,6144,4608⟩,⟨7168,7168,5632,4608⟩,⟨7168,6400,6400,4608⟩,⟨7040,7040,6272,4224⟩⟩ := Covers.leaf _ ([⟨1,1,199⟩,⟨1,2,183⟩,⟨2,2,93⟩,⟨4,1,93⟩,⟨9,1,68⟩,⟨9,2,70⟩,⟨10,0,116⟩,⟨10,2,43⟩,⟨12,0,114⟩,⟨12,1,46⟩] : List Trial) (by decide +kernel)
theorem leaf292 : Covers ⟨⟨13696,13696,12928,8832⟩,⟨14080,14080,12544,8448⟩,⟨13824,13824,12288,9216⟩,⟨14336,12800,12800,9216⟩⟩ := Covers.leaf _ ([⟨1,1,139⟩,⟨1,2,129⟩,⟨2,0,70⟩,⟨4,0,54⟩,⟨4,1,162⟩,⟨9,1,46⟩,⟨9,2,120⟩,⟨10,0,45⟩,⟨10,2,118⟩,⟨12,0,63⟩,⟨12,1,78⟩] : List Trial) (by decide +kernel)
theorem leaf293 : Covers ⟨⟨13312,13312,13312,9216⟩,⟨13696,13696,12928,8832⟩,⟨13824,13824,12288,9216⟩,⟨14336,12800,12800,9216⟩⟩ := Covers.leaf _ ([⟨1,1,260⟩,⟨1,2,709⟩,⟨2,0,529⟩,⟨2,2,27⟩,⟨4,0,1⟩,⟨4,1,678⟩,⟨9,1,174⟩,⟨9,2,441⟩,⟨10,0,269⟩,⟨10,2,417⟩,⟨12,0,436⟩,⟨12,1,156⟩] : List Trial) (by decide +kernel)
theorem leaf294 : Covers ⟨⟨14464,14464,12160,8064⟩,⟨14848,14848,11776,7680⟩,⟨14848,14080,12544,7680⟩,⟨15104,13568,12032,8448⟩⟩ := Covers.leaf _ ([⟨1,1,124⟩,⟨1,2,221⟩,⟨2,0,102⟩,⟨2,2,13⟩,⟨4,1,108⟩,⟨9,1,81⟩,⟨9,2,105⟩,⟨10,2,137⟩,⟨12,1,132⟩] : List Trial) (by decide +kernel)
theorem leaf295 : Covers ⟨⟨29184,27648,24576,16896⟩,⟨30208,27136,24064,16896⟩,⟨28928,28928,24320,16128⟩,⟨29696,28160,25088,15360⟩⟩ := Covers.leaf _ ([⟨1,1,167⟩,⟨1,2,238⟩,⟨2,0,43⟩,⟨2,2,49⟩,⟨4,1,83⟩,⟨9,1,133⟩,⟨9,2,40⟩,⟨10,0,42⟩,⟨10,2,73⟩,⟨12,1,156⟩] : List Trial) (by decide +kernel)
theorem leaf296 : Covers ⟨⟨28160,28160,25088,16896⟩,⟨29184,27648,24576,16896⟩,⟨28928,28928,24320,16128⟩,⟨29696,28160,25088,15360⟩⟩ := Covers.leaf _ ([⟨1,1,64⟩,⟨1,2,184⟩,⟨2,0,150⟩,⟨2,2,178⟩,⟨9,1,50⟩,⟨9,2,105⟩,⟨10,0,35⟩,⟨10,2,129⟩,⟨12,0,77⟩,⟨12,1,52⟩] : List Trial) (by decide +kernel)
theorem leaf297 : Covers ⟨⟨14464,13696,12928,8064⟩,⟨14848,13312,13312,7680⟩,⟨14848,14080,12544,7680⟩,⟨15104,13568,12032,8448⟩⟩ := Covers.leaf _ ([⟨1,1,100⟩,⟨1,2,203⟩,⟨2,0,125⟩,⟨2,2,125⟩,⟨4,1,17⟩,⟨9,1,40⟩,⟨9,2,139⟩,⟨10,2,157⟩,⟨12,0,31⟩,⟨12,1,88⟩] : List Trial) (by decide +kernel)
theorem leaf298 : Covers ⟨⟨29184,27648,24576,16896⟩,⟨30208,27136,24064,16896⟩,⟨28928,27392,25856,16128⟩,⟨29696,28160,25088,15360⟩⟩ := Covers.leaf _ ([⟨1,1,228⟩,⟨1,2,195⟩,⟨2,2,151⟩,⟨4,0,3⟩,⟨9,1,62⟩,⟨9,2,103⟩,⟨10,2,161⟩,⟨12,0,59⟩,⟨12,1,63⟩] : List Trial) (by decide +kernel)
theorem leaf299 : Covers ⟨⟨28160,28160,25088,16896⟩,⟨29184,27648,24576,16896⟩,⟨28928,27392,25856,16128⟩,⟨29696,28160,25088,15360⟩⟩ := Covers.leaf _ ([⟨1,1,92⟩,⟨1,2,97⟩,⟨2,0,133⟩,⟨2,2,136⟩,⟨4,0,68⟩,⟨4,1,40⟩,⟨9,1,1⟩,⟨9,2,161⟩,⟨10,0,40⟩,⟨10,2,135⟩,⟨12,0,77⟩,⟨12,1,45⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf300 : Covers ⟨⟨7360,6592,6208,4416⟩,⟨7680,6144,6144,4608⟩,⟨7552,6784,6016,4224⟩,⟨7424,6656,6656,3840⟩⟩ := Covers.leaf _ ([⟨1,1,56⟩,⟨1,2,58⟩,⟨4,1,30⟩,⟨9,1,24⟩,⟨9,2,21⟩,⟨10,0,3⟩,⟨10,2,29⟩,⟨12,1,35⟩] : List Trial) (by decide +kernel)
theorem leaf301 : Covers ⟨⟨14464,13696,12928,8064⟩,⟨14848,13312,13312,7680⟩,⟨14720,13184,12416,8832⟩,⟨15104,13568,12032,8448⟩⟩ := Covers.leaf _ ([⟨1,1,103⟩,⟨1,2,192⟩,⟨2,0,105⟩,⟨2,2,160⟩,⟨4,0,14⟩,⟨9,1,80⟩,⟨9,2,83⟩,⟨10,0,42⟩,⟨10,2,104⟩,⟨12,0,51⟩,⟨12,1,90⟩] : List Trial) (by decide +kernel)
theorem leaf302 : Covers ⟨⟨29184,27648,24576,16896⟩,⟨30208,27136,24064,16896⟩,⟨28928,27392,25856,16128⟩,⟨29440,26368,24832,17664⟩⟩ := Covers.leaf _ ([⟨1,1,57⟩,⟨1,2,43⟩,⟨2,2,39⟩,⟨4,0,5⟩,⟨9,1,9⟩,⟨9,2,32⟩,⟨10,0,5⟩,⟨10,2,35⟩,⟨12,0,16⟩,⟨12,1,16⟩] : List Trial) (by decide +kernel)
theorem leaf303 : Covers ⟨⟨28160,28160,25088,16896⟩,⟨29184,27648,24576,16896⟩,⟨28928,27392,25856,16128⟩,⟨29440,26368,24832,17664⟩⟩ := Covers.leaf _ ([⟨1,1,111⟩,⟨1,2,218⟩,⟨2,0,102⟩,⟨2,2,26⟩,⟨4,1,108⟩,⟨9,1,96⟩,⟨9,2,86⟩,⟨10,0,15⟩,⟨10,2,120⟩,⟨12,1,143⟩] : List Trial) (by decide +kernel)
theorem leaf304 : Covers ⟨⟨7360,6592,6208,4416⟩,⟨7040,7040,6272,4224⟩,⟨7168,6400,6400,4608⟩,⟨7424,6656,6656,3840⟩⟩ := Covers.leaf _ ([⟨1,1,5091⟩,⟨1,2,7314⟩,⟨2,0,1382⟩,⟨2,2,1878⟩,⟨4,1,2644⟩,⟨9,1,4274⟩,⟨9,2,1317⟩,⟨10,0,1348⟩,⟨10,2,2419⟩,⟨12,1,5100⟩] : List Trial) (by decide +kernel)
theorem leaf305 : Covers ⟨⟨15104,12800,12800,8448⟩,⟨15360,12288,12288,9216⟩,⟨14720,13184,12416,8832⟩,⟨14336,12800,12800,9216⟩⟩ := Covers.leaf _ ([⟨1,2,265⟩,⟨2,0,745⟩,⟨4,0,575⟩,⟨4,1,575⟩,⟨9,1,511⟩,⟨9,2,201⟩,⟨10,0,220⟩,⟨10,2,331⟩,⟨12,0,70⟩,⟨12,1,603⟩] : List Trial) (by decide +kernel)
theorem leaf306 : Covers ⟨⟨14848,13312,13312,7680⟩,⟨15104,12800,12800,8448⟩,⟨14720,13184,12416,8832⟩,⟨14336,12800,12800,9216⟩⟩ := Covers.leaf _ ([⟨1,1,202⟩,⟨1,2,199⟩,⟨2,2,68⟩,⟨4,1,120⟩,⟨9,1,59⟩,⟨9,2,65⟩,⟨10,0,114⟩,⟨10,2,44⟩,⟨12,0,124⟩,⟨12,1,29⟩] : List Trial) (by decide +kernel)
theorem leaf307 : Covers ⟨⟨14592,13056,13056,8448⟩,⟨14336,12800,12800,9216⟩,⟨14080,13312,13312,8448⟩,⟨14080,14080,12544,8448⟩⟩ := Covers.leaf _ ([⟨1,1,33⟩,⟨1,2,54⟩,⟨2,0,17⟩,⟨4,1,37⟩,⟨9,1,26⟩,⟨9,2,17⟩,⟨10,0,8⟩,⟨10,2,27⟩,⟨12,0,5⟩,⟨12,1,32⟩] : List Trial) (by decide +kernel)
theorem leaf308 : Covers ⟨⟨28928,27392,25856,16128⟩,⟨28160,28160,25088,16896⟩,⟨29184,26112,26112,16896⟩,⟨28160,26624,26624,16896⟩⟩ := Covers.leaf _ ([⟨1,1,216⟩,⟨1,2,210⟩,⟨4,1,139⟩,⟨9,1,86⟩,⟨9,2,93⟩,⟨10,2,144⟩,⟨12,0,20⟩,⟨12,1,115⟩] : List Trial) (by decide +kernel)
theorem leaf309 : Covers ⟨⟨29696,26624,26624,15360⟩,⟨28928,27392,25856,16128⟩,⟨29184,26112,26112,16896⟩,⟨28160,26624,26624,16896⟩⟩ := Covers.leaf _ ([⟨1,2,105831⟩,⟨2,0,177564⟩,⟨2,2,50368⟩,⟨4,0,100985⟩,⟨4,1,116861⟩,⟨9,1,122718⟩,⟨9,2,33646⟩,⟨10,0,70889⟩,⟨10,2,59599⟩,⟨12,0,47523⟩,⟨12,1,114015⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf310 : Covers ⟨⟨13696,13696,12928,8832⟩,⟨14080,14080,12544,8448⟩,⟨14080,13312,13312,8448⟩,⟨14336,12800,12800,9216⟩⟩ := Covers.leaf _ ([⟨1,1,131⟩,⟨1,2,56⟩,⟨2,0,69⟩,⟨2,2,29⟩,⟨4,0,151⟩,⟨4,1,120⟩,⟨9,1,121⟩,⟨9,2,59⟩,⟨10,0,28⟩,⟨10,2,105⟩,⟨12,1,155⟩] : List Trial) (by decide +kernel)
theorem leaf311 : Covers ⟨⟨27648,26112,26112,18432⟩,⟨28672,25600,25600,18432⟩,⟨27392,27392,25856,17664⟩,⟨28160,26624,26624,16896⟩⟩ := Covers.leaf _ ([⟨1,1,765⟩,⟨1,2,857⟩,⟨2,0,2⟩,⟨4,1,627⟩,⟨9,1,444⟩,⟨9,2,221⟩,⟨10,0,309⟩,⟨10,2,214⟩,⟨12,0,42⟩,⟨12,1,615⟩] : List Trial) (by decide +kernel)
theorem leaf312 : Covers ⟨⟨26624,26624,26624,18432⟩,⟨27648,26112,26112,18432⟩,⟨27392,27392,25856,17664⟩,⟨28160,26624,26624,16896⟩⟩ := Covers.leaf _ ([⟨1,1,5⟩,⟨1,2,99⟩,⟨2,0,173⟩,⟨2,2,51⟩,⟨4,0,104⟩,⟨4,1,125⟩,⟨9,1,135⟩,⟨9,2,26⟩,⟨10,0,77⟩,⟨10,2,59⟩,⟨12,0,47⟩,⟨12,1,121⟩] : List Trial) (by decide +kernel)
theorem leaf313 : Covers ⟨⟨14848,14080,12544,7680⟩,⟨14848,14848,11776,7680⟩,⟨14336,14336,12800,7680⟩,⟨14592,14592,13056,6912⟩⟩ := Covers.leaf _ ([⟨1,1,276⟩,⟨1,2,736⟩,⟨2,0,614⟩,⟨2,2,718⟩,⟨9,1,180⟩,⟨9,2,435⟩,⟨10,0,120⟩,⟨10,2,529⟩,⟨12,0,301⟩,⟨12,1,186⟩] : List Trial) (by decide +kernel)
theorem leaf314 : Covers ⟨⟨29440,27904,26368,14592⟩,⟨29696,26624,26624,15360⟩,⟨29696,28160,25088,15360⟩,⟨28672,28672,25600,15360⟩⟩ := Covers.leaf _ ([⟨1,1,142⟩,⟨1,2,227⟩,⟨2,0,67⟩,⟨2,2,107⟩,⟨4,1,38⟩,⟨9,1,107⟩,⟨9,2,69⟩,⟨10,0,33⟩,⟨10,2,87⟩,⟨12,1,146⟩] : List Trial) (by decide +kernel)
theorem leaf315 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨29440,27904,26368,14592⟩,⟨29696,28160,25088,15360⟩,⟨28672,28672,25600,15360⟩⟩ := Covers.leaf _ ([⟨1,1,387⟩,⟨1,2,752⟩,⟨2,0,513⟩,⟨2,2,688⟩,⟨9,1,90⟩,⟨9,2,569⟩,⟨10,0,166⟩,⟨10,2,458⟩,⟨12,0,176⟩,⟨12,1,297⟩] : List Trial) (by decide +kernel)
theorem leaf316 : Covers ⟨⟨58368,55296,52224,30720⟩,⟨57344,57344,51200,30720⟩,⟨58880,55808,52736,29184⟩,⟨56832,56832,53760,29184⟩⟩ := Covers.leaf _ ([⟨1,1,67⟩,⟨1,2,204⟩,⟨2,0,137⟩,⟨2,2,174⟩,⟨9,1,84⟩,⟨9,2,74⟩,⟨10,0,53⟩,⟨10,2,87⟩,⟨12,0,50⟩,⟨12,1,94⟩] : List Trial) (by decide +kernel)
theorem leaf317 : Covers ⟨⟨116224,110080,107008,59904⟩,⟨118784,106496,106496,61440⟩,⟨116736,110592,104448,61440⟩,⟨117760,111616,105472,58368⟩⟩ := Covers.leaf _ ([⟨1,1,55⟩,⟨1,2,57⟩,⟨4,1,33⟩,⟨9,1,27⟩,⟨9,2,19⟩,⟨10,2,32⟩,⟨12,1,34⟩] : List Trial) (by decide +kernel)
theorem leaf318 : Covers ⟨⟨113664,113664,107520,58368⟩,⟨116224,110080,107008,59904⟩,⟨116736,110592,104448,61440⟩,⟨117760,111616,105472,58368⟩⟩ := Covers.leaf _ ([⟨1,1,608⟩,⟨1,2,498⟩,⟨2,0,317⟩,⟨2,2,565⟩,⟨4,0,191⟩,⟨4,1,126⟩,⟨9,1,61⟩,⟨9,2,585⟩,⟨10,0,120⟩,⟨10,2,560⟩,⟨12,0,276⟩,⟨12,1,191⟩] : List Trial) (by decide +kernel)
theorem leaf319 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨29440,27904,26368,14592⟩,⟨28416,28416,26880,14592⟩,⟨28672,28672,25600,15360⟩⟩ := Covers.leaf _ ([⟨1,1,389⟩,⟨1,2,631⟩,⟨2,0,540⟩,⟨2,2,382⟩,⟨4,0,69⟩,⟨4,1,300⟩,⟨9,1,44⟩,⟨9,2,607⟩,⟨10,0,127⟩,⟨10,2,557⟩,⟨12,0,258⟩,⟨12,1,192⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf320 : Covers ⟨⟨58368,55296,52224,30720⟩,⟨57344,57344,51200,30720⟩,⟨57344,54272,54272,30720⟩,⟨56832,56832,53760,29184⟩⟩ := Covers.leaf _ ([⟨1,1,711⟩,⟨1,2,690⟩,⟨2,0,196⟩,⟨2,2,628⟩,⟨4,0,87⟩,⟨9,1,230⟩,⟨9,2,468⟩,⟨10,0,4⟩,⟨10,2,600⟩,⟨12,0,143⟩,⟨12,1,338⟩] : List Trial) (by decide +kernel)
theorem leaf321 : Covers ⟨⟨116224,110080,107008,59904⟩,⟨118784,106496,106496,61440⟩,⟨116736,110592,104448,61440⟩,⟨114688,108544,108544,61440⟩⟩ := Covers.leaf _ ([⟨1,1,224⟩,⟨1,2,133⟩,⟨4,0,68⟩,⟨4,1,149⟩,⟨9,1,70⟩,⟨9,2,102⟩,⟨10,0,12⟩,⟨10,2,137⟩,⟨12,0,41⟩,⟨12,1,88⟩] : List Trial) (by decide +kernel)
theorem leaf322 : Covers ⟨⟨113664,113664,107520,58368⟩,⟨116224,110080,107008,59904⟩,⟨116736,110592,104448,61440⟩,⟨114688,108544,108544,61440⟩⟩ := Covers.leaf _ ([⟨1,1,182⟩,⟨1,2,205⟩,⟨2,0,44⟩,⟨2,2,148⟩,⟨9,1,60⟩,⟨9,2,123⟩,⟨10,2,141⟩,⟨12,0,5⟩,⟨12,1,115⟩] : List Trial) (by decide +kernel)
theorem leaf323 : Covers ⟨⟨56320,56320,53248,30720⟩,⟨57344,57344,51200,30720⟩,⟨57344,54272,54272,30720⟩,⟨56832,56832,53760,29184⟩⟩ := Covers.leaf _ ([⟨1,1,145⟩,⟨1,2,186⟩,⟨2,0,85⟩,⟨2,2,49⟩,⟨4,1,109⟩,⟨9,1,33⟩,⟨9,2,141⟩,⟨10,2,161⟩,⟨12,0,44⟩,⟨12,1,69⟩] : List Trial) (by decide +kernel)
theorem leaf324 : Covers ⟨⟨112128,112128,109056,59904⟩,⟨113664,113664,107520,58368⟩,⟨112640,112640,106496,61440⟩,⟨114688,108544,108544,61440⟩⟩ := Covers.leaf _ ([⟨1,1,144⟩,⟨1,2,133⟩,⟨2,0,73⟩,⟨4,0,52⟩,⟨4,1,173⟩,⟨9,1,44⟩,⟨9,2,117⟩,⟨10,0,40⟩,⟨10,2,119⟩,⟨12,0,64⟩,⟨12,1,65⟩] : List Trial) (by decide +kernel)
theorem leaf325 : Covers ⟨⟨110592,110592,110592,61440⟩,⟨112128,112128,109056,59904⟩,⟨112640,112640,106496,61440⟩,⟨114688,108544,108544,61440⟩⟩ := Covers.leaf _ ([⟨1,1,2083⟩,⟨1,2,5316⟩,⟨2,0,4467⟩,⟨2,2,462⟩,⟨4,0,421⟩,⟨4,1,5619⟩,⟨9,1,1416⟩,⟨9,2,3236⟩,⟨10,0,2189⟩,⟨10,2,3118⟩,⟨12,0,3213⟩,⟨12,1,1230⟩] : List Trial) (by decide +kernel)
theorem leaf326 : Covers ⟨⟨58368,56832,53760,27648⟩,⟨58368,58368,52224,27648⟩,⟨58880,55808,52736,29184⟩,⟨56832,56832,53760,29184⟩⟩ := Covers.leaf _ ([⟨1,1,3197⟩,⟨1,2,5577⟩,⟨2,0,4509⟩,⟨2,2,5286⟩,⟨9,1,288⟩,⟨9,2,5156⟩,⟨10,2,5554⟩,⟨12,0,1854⟩,⟨12,1,1346⟩] : List Trial) (by decide +kernel)
theorem leaf327 : Covers ⟨⟨115200,112128,109056,56832⟩,⟨116736,110592,110592,55296⟩,⟨116736,113664,107520,55296⟩,⟨117760,111616,105472,58368⟩⟩ := Covers.leaf _ ([⟨1,1,100⟩,⟨1,2,198⟩,⟨2,0,133⟩,⟨2,2,135⟩,⟨4,1,18⟩,⟨9,1,40⟩,⟨9,2,137⟩,⟨10,2,153⟩,⟨12,0,27⟩,⟨12,1,84⟩] : List Trial) (by decide +kernel)
theorem leaf328 : Covers ⟨⟨113664,113664,107520,58368⟩,⟨115200,112128,109056,56832⟩,⟨116736,113664,107520,55296⟩,⟨117760,111616,105472,58368⟩⟩ := Covers.leaf _ ([⟨1,1,73⟩,⟨1,2,5⟩,⟨2,0,164⟩,⟨2,2,183⟩,⟨4,0,152⟩,⟨9,2,158⟩,⟨10,0,29⟩,⟨10,2,151⟩,⟨12,0,82⟩,⟨12,1,26⟩] : List Trial) (by decide +kernel)
theorem leaf329 : Covers ⟨⟨58112,55040,53504,29952⟩,⟨59392,53248,53248,30720⟩,⟨58880,55808,52736,29184⟩,⟨58368,55296,55296,27648⟩⟩ := Covers.leaf _ ([⟨1,1,55⟩,⟨1,2,57⟩,⟨4,1,35⟩,⟨9,1,24⟩,⟨9,2,21⟩,⟨10,0,3⟩,⟨10,2,28⟩,⟨12,1,33⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf330 : Covers ⟨⟨56832,56832,53760,29184⟩,⟨58112,55040,53504,29952⟩,⟨58880,55808,52736,29184⟩,⟨58368,55296,55296,27648⟩⟩ := Covers.leaf _ ([⟨1,1,3316⟩,⟨1,2,5886⟩,⟨2,0,3380⟩,⟨2,2,5531⟩,⟨4,0,556⟩,⟨9,1,2538⟩,⟨9,2,2602⟩,⟨10,0,1359⟩,⟨10,2,3189⟩,⟨12,0,1612⟩,⟨12,1,2800⟩] : List Trial) (by decide +kernel)
theorem leaf331 : Covers ⟨⟨58112,55040,53504,29952⟩,⟨56832,56832,53760,29184⟩,⟨57344,54272,54272,30720⟩,⟨58368,55296,55296,27648⟩⟩ := Covers.leaf _ ([⟨1,1,625⟩,⟨1,2,937⟩,⟨2,0,161⟩,⟨2,2,206⟩,⟨4,1,408⟩,⟨9,1,526⟩,⟨9,2,170⟩,⟨10,0,154⟩,⟨10,2,287⟩,⟨12,1,622⟩] : List Trial) (by decide +kernel)
theorem leaf332 : Covers ⟨⟨233472,215040,215040,122880⟩,⟨237568,212992,212992,122880⟩,⟨235520,217088,217088,116736⟩,⟨232448,220160,214016,119808⟩⟩ := Covers.leaf _ ([⟨1,1,191⟩,⟨1,2,234⟩,⟨2,0,10⟩,⟨4,1,148⟩,⟨9,1,110⟩,⟨9,2,59⟩,⟨10,0,55⟩,⟨10,2,61⟩,⟨12,1,156⟩] : List Trial) (by decide +kernel)
theorem leaf333 : Covers ⟨⟨229376,217088,217088,122880⟩,⟨233472,215040,215040,122880⟩,⟨235520,217088,217088,116736⟩,⟨232448,220160,214016,119808⟩⟩ := Covers.leaf _ ([⟨1,1,181⟩,⟨1,2,234⟩,⟨2,2,30⟩,⟨4,1,139⟩,⟨9,1,156⟩,⟨10,0,75⟩,⟨10,2,36⟩,⟨12,0,32⟩,⟨12,1,141⟩] : List Trial) (by decide +kernel)
theorem leaf334 : Covers ⟨⟨116736,110592,110592,55296⟩,⟨117760,108544,108544,58368⟩,⟨116224,110080,107008,59904⟩,⟨114688,108544,108544,61440⟩⟩ := Covers.leaf _ ([⟨1,1,191⟩,⟨1,2,197⟩,⟨2,2,91⟩,⟨4,1,114⟩,⟨9,1,65⟩,⟨9,2,57⟩,⟨10,0,123⟩,⟨10,2,29⟩,⟨12,0,110⟩,⟨12,1,49⟩] : List Trial) (by decide +kernel)
theorem leaf335 : Covers ⟨⟨56832,55296,55296,29184⟩,⟨58368,55296,55296,27648⟩,⟨57344,54272,54272,30720⟩,⟨56832,56832,53760,29184⟩⟩ := Covers.leaf _ ([⟨1,1,433⟩,⟨1,2,927⟩,⟨2,0,281⟩,⟨2,2,155⟩,⟨4,1,545⟩,⟨9,1,589⟩,⟨9,2,42⟩,⟨10,0,264⟩,⟨10,2,186⟩,⟨12,0,142⟩,⟨12,1,533⟩] : List Trial) (by decide +kernel)
theorem leaf336 : Covers ⟨⟨112128,112128,109056,59904⟩,⟨113664,113664,107520,58368⟩,⟨113664,110592,110592,58368⟩,⟨114688,108544,108544,61440⟩⟩ := Covers.leaf _ ([⟨1,1,427⟩,⟨1,2,613⟩,⟨2,0,421⟩,⟨2,2,88⟩,⟨4,0,239⟩,⟨4,1,518⟩,⟨9,1,368⟩,⟨9,2,361⟩,⟨10,0,39⟩,⟨10,2,483⟩,⟨12,1,538⟩] : List Trial) (by decide +kernel)
theorem leaf337 : Covers ⟨⟨225280,219136,219136,122880⟩,⟨229376,217088,217088,122880⟩,⟨224256,224256,218112,119808⟩,⟨227328,221184,221184,116736⟩⟩ := Covers.leaf _ ([⟨1,1,185⟩,⟨1,2,223⟩,⟨2,0,3⟩,⟨4,1,169⟩,⟨9,1,113⟩,⟨9,2,49⟩,⟨10,0,73⟩,⟨10,2,48⟩,⟨12,0,15⟩,⟨12,1,146⟩] : List Trial) (by decide +kernel)
theorem leaf338 : Covers ⟨⟨221184,221184,221184,122880⟩,⟨225280,219136,219136,122880⟩,⟨224256,224256,218112,119808⟩,⟨227328,221184,221184,116736⟩⟩ := Covers.leaf _ ([⟨1,2,103⟩,⟨2,0,185⟩,⟨2,2,52⟩,⟨4,0,109⟩,⟨4,1,128⟩,⟨9,1,116⟩,⟨9,2,43⟩,⟨10,0,64⟩,⟨10,2,65⟩,⟨12,0,41⟩,⟨12,1,117⟩] : List Trial) (by decide +kernel)
theorem leaf339 : Covers ⟨⟨57344,57344,54272,27648⟩,⟨58368,58368,52224,27648⟩,⟨57856,57856,54784,26112⟩,⟨58368,55296,55296,27648⟩⟩ := Covers.leaf _ ([⟨1,1,609⟩,⟨1,2,746⟩,⟨2,0,350⟩,⟨2,2,175⟩,⟨4,1,462⟩,⟨9,1,130⟩,⟨9,2,561⟩,⟨10,2,647⟩,⟨12,0,181⟩,⟨12,1,235⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf340 : Covers ⟨⟨114176,114176,111104,53760⟩,⟨115712,115712,109568,52224⟩,⟨114688,114688,108544,55296⟩,⟨116736,110592,110592,55296⟩⟩ := Covers.leaf _ ([⟨1,1,145⟩,⟨1,2,138⟩,⟨2,0,78⟩,⟨4,0,51⟩,⟨4,1,174⟩,⟨9,1,47⟩,⟨9,2,112⟩,⟨10,0,38⟩,⟨10,2,117⟩,⟨12,0,58⟩,⟨12,1,65⟩] : List Trial) (by decide +kernel)
theorem leaf341 : Covers ⟨⟨229376,223232,223232,110592⟩,⟨233472,221184,221184,110592⟩,⟨228352,228352,222208,107520⟩,⟨229376,229376,217088,110592⟩⟩ := Covers.leaf _ ([⟨1,1,696⟩,⟨1,2,930⟩,⟨2,0,104⟩,⟨4,1,620⟩,⟨9,1,476⟩,⟨9,2,227⟩,⟨10,0,124⟩,⟨10,2,330⟩,⟨12,1,588⟩] : List Trial) (by decide +kernel)
theorem leaf342 : Covers ⟨⟨225280,225280,225280,110592⟩,⟨229376,223232,223232,110592⟩,⟨228352,228352,222208,107520⟩,⟨229376,229376,217088,110592⟩⟩ := Covers.leaf _ ([⟨1,1,89⟩,⟨1,2,149⟩,⟨2,0,138⟩,⟨2,2,71⟩,⟨4,0,28⟩,⟨4,1,110⟩,⟨9,1,18⟩,⟨9,2,139⟩,⟨10,0,38⟩,⟨10,2,128⟩,⟨12,0,65⟩,⟨12,1,49⟩] : List Trial) (by decide +kernel)
theorem leaf343 : Covers ⟨⟨114176,114176,111104,53760⟩,⟨115712,115712,109568,52224⟩,⟨115712,112640,112640,52224⟩,⟨116736,110592,110592,55296⟩⟩ := Covers.leaf _ ([⟨1,1,450⟩,⟨1,2,852⟩,⟨2,0,409⟩,⟨2,2,61⟩,⟨4,0,23⟩,⟨4,1,559⟩,⟨9,1,376⟩,⟨9,2,336⟩,⟨10,0,53⟩,⟨10,2,453⟩,⟨12,0,42⟩,⟨12,1,483⟩] : List Trial) (by decide +kernel)
theorem leaf344 : Covers ⟨⟨229376,223232,223232,110592⟩,⟨233472,221184,221184,110592⟩,⟨228352,228352,222208,107520⟩,⟨231424,225280,225280,104448⟩⟩ := Covers.leaf _ ([⟨1,1,181⟩,⟨1,2,231⟩,⟨2,0,7⟩,⟨4,1,172⟩,⟨9,1,117⟩,⟨9,2,43⟩,⟨10,0,69⟩,⟨10,2,44⟩,⟨12,0,19⟩,⟨12,1,142⟩] : List Trial) (by decide +kernel)
theorem leaf345 : Covers ⟨⟨225280,225280,225280,110592⟩,⟨229376,223232,223232,110592⟩,⟨228352,228352,222208,107520⟩,⟨231424,225280,225280,104448⟩⟩ := Covers.leaf _ ([⟨1,1,1⟩,⟨1,2,412⟩,⟨2,0,761⟩,⟨2,2,207⟩,⟨4,0,453⟩,⟨4,1,515⟩,⟨9,1,432⟩,⟨9,2,205⟩,⟨10,0,229⟩,⟨10,2,269⟩,⟨12,0,151⟩,⟨12,1,460⟩] : List Trial) (by decide +kernel)
theorem leaf346 : Covers ⟨⟨57344,57344,57344,24576⟩,⟨57856,56320,56320,26112⟩,⟨57856,57856,54784,26112⟩,⟨56320,56320,56320,27648⟩⟩ := Covers.leaf _ ([⟨1,1,1426⟩,⟨1,2,6030⟩,⟨2,0,4619⟩,⟨2,2,3951⟩,⟨4,1,2981⟩,⟨9,1,1926⟩,⟨9,2,1943⟩,⟨10,0,3536⟩,⟨10,2,1419⟩,⟨12,0,3563⟩,⟨12,1,1374⟩] : List Trial) (by decide +kernel)
theorem leaf347 : Covers ⟨⟨57344,57344,54272,27648⟩,⟨58368,58368,52224,27648⟩,⟨56832,56832,53760,29184⟩,⟨58368,55296,55296,27648⟩⟩ := Covers.leaf _ ([⟨1,1,773⟩,⟨1,2,746⟩,⟨2,0,3⟩,⟨2,2,422⟩,⟨4,1,422⟩,⟨9,1,250⟩,⟨9,2,238⟩,⟨10,0,464⟩,⟨10,2,154⟩,⟨12,0,461⟩,⟨12,1,163⟩] : List Trial) (by decide +kernel)
theorem leaf348 : Covers ⟨⟨229376,223232,223232,110592⟩,⟨233472,221184,221184,110592⟩,⟨226304,226304,220160,113664⟩,⟨229376,229376,217088,110592⟩⟩ := Covers.leaf _ ([⟨1,1,5480⟩,⟨1,2,3010⟩,⟨2,0,514⟩,⟨2,2,675⟩,⟨4,0,4007⟩,⟨4,1,4985⟩,⟨9,1,4004⟩,⟨9,2,1023⟩,⟨10,0,2125⟩,⟨10,2,1757⟩,⟨12,0,1287⟩,⟨12,1,3900⟩] : List Trial) (by decide +kernel)
theorem leaf349 : Covers ⟨⟨225280,225280,225280,110592⟩,⟨229376,223232,223232,110592⟩,⟨226304,226304,220160,113664⟩,⟨229376,229376,217088,110592⟩⟩ := Covers.leaf _ ([⟨1,1,69⟩,⟨1,2,156⟩,⟨2,0,144⟩,⟨2,2,86⟩,⟨4,0,28⟩,⟨4,1,101⟩,⟨9,1,41⟩,⟨9,2,110⟩,⟨10,0,55⟩,⟨10,2,104⟩,⟨12,0,74⟩,⟨12,1,55⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf350 : Covers ⟨⟨113664,113664,107520,58368⟩,⟨113152,113152,110080,56832⟩,⟨114688,114688,108544,55296⟩,⟨116736,110592,110592,55296⟩⟩ := Covers.leaf _ ([⟨1,1,330⟩,⟨1,2,628⟩,⟨2,0,516⟩,⟨2,2,5⟩,⟨4,0,197⟩,⟨4,1,651⟩,⟨9,1,328⟩,⟨9,2,349⟩,⟨10,0,119⟩,⟨10,2,431⟩,⟨12,0,125⟩,⟨12,1,416⟩] : List Trial) (by decide +kernel)
theorem leaf351 : Covers ⟨⟨113152,113152,110080,56832⟩,⟨113664,113664,107520,58368⟩,⟨113664,110592,110592,58368⟩,⟨116736,110592,110592,55296⟩⟩ := Covers.leaf _ ([⟨1,1,552⟩,⟨1,2,929⟩,⟨2,0,147⟩,⟨2,2,185⟩,⟨4,1,533⟩,⟨9,1,611⟩,⟨10,0,302⟩,⟨10,2,144⟩,⟨12,0,173⟩,⟨12,1,521⟩] : List Trial) (by decide +kernel)
theorem leaf352 : Covers ⟨⟨229376,223232,223232,110592⟩,⟨233472,221184,221184,110592⟩,⟨226304,226304,220160,113664⟩,⟨227328,221184,221184,116736⟩⟩ := Covers.leaf _ ([⟨1,1,735⟩,⟨1,2,273⟩,⟨4,0,610⟩,⟨4,1,717⟩,⟨9,1,526⟩,⟨9,2,94⟩,⟨10,0,291⟩,⟨10,2,186⟩,⟨12,0,169⟩,⟨12,1,496⟩] : List Trial) (by decide +kernel)
theorem leaf353 : Covers ⟨⟨225280,225280,225280,110592⟩,⟨229376,223232,223232,110592⟩,⟨226304,226304,220160,113664⟩,⟨227328,221184,221184,116736⟩⟩ := Covers.leaf _ ([⟨1,1,29⟩,⟨1,2,835⟩,⟨2,0,706⟩,⟨2,2,204⟩,⟨4,0,51⟩,⟨4,1,514⟩,⟨9,1,500⟩,⟨9,2,135⟩,⟨10,0,236⟩,⟨10,2,250⟩,⟨12,0,159⟩,⟨12,1,478⟩] : List Trial) (by decide +kernel)
theorem leaf354 : Covers ⟨⟨55296,55296,55296,30720⟩,⟨56832,55296,55296,29184⟩,⟨56832,56832,53760,29184⟩,⟨56320,56320,56320,27648⟩⟩ := Covers.leaf _ ([⟨1,1,193⟩,⟨1,2,748⟩,⟨2,0,551⟩,⟨2,2,489⟩,⟨4,1,353⟩,⟨9,1,257⟩,⟨9,2,251⟩,⟨10,0,454⟩,⟨10,2,170⟩,⟨12,0,444⟩,⟨12,1,185⟩] : List Trial) (by decide +kernel)
theorem leaf355 : Covers ⟨⟨14848,14080,12544,7680⟩,⟨14848,14848,11776,7680⟩,⟨14336,14336,12800,7680⟩,⟨14080,14080,12544,8448⟩⟩ := Covers.leaf _ ([⟨1,2,172⟩,⟨2,0,215⟩,⟨2,2,116⟩,⟨4,1,71⟩,⟨9,1,22⟩,⟨9,2,124⟩,⟨10,0,69⟩,⟨10,2,102⟩,⟨12,0,101⟩,⟨12,1,32⟩] : List Trial) (by decide +kernel)
theorem leaf356 : Covers ⟨⟨28928,27392,25856,16128⟩,⟨29696,26624,26624,15360⟩,⟨29696,28160,25088,15360⟩,⟨28672,28672,25600,15360⟩⟩ := Covers.leaf _ ([⟨1,1,184⟩,⟨1,2,213⟩,⟨2,0,36⟩,⟨2,2,70⟩,⟨4,1,70⟩,⟨9,1,82⟩,⟨9,2,96⟩,⟨10,0,12⟩,⟨10,2,127⟩,⟨12,0,16⟩,⟨12,1,118⟩] : List Trial) (by decide +kernel)
theorem leaf357 : Covers ⟨⟨28160,28160,25088,16896⟩,⟨28928,27392,25856,16128⟩,⟨29696,28160,25088,15360⟩,⟨28672,28672,25600,15360⟩⟩ := Covers.leaf _ ([⟨1,1,88⟩,⟨1,2,186⟩,⟨2,0,128⟩,⟨2,2,168⟩,⟨4,1,5⟩,⟨9,1,39⟩,⟨9,2,122⟩,⟨10,0,37⟩,⟨10,2,123⟩,⟨12,0,63⟩,⟨12,1,66⟩] : List Trial) (by decide +kernel)
theorem leaf358 : Covers ⟨⟨58368,55296,52224,30720⟩,⟨57344,57344,51200,30720⟩,⟨57344,54272,54272,30720⟩,⟨55808,55808,52736,32256⟩⟩ := Covers.leaf _ ([⟨1,1,345⟩,⟨1,2,719⟩,⟨2,0,532⟩,⟨2,2,624⟩,⟨4,1,70⟩,⟨9,1,104⟩,⟨9,2,539⟩,⟨10,0,142⟩,⟨10,2,522⟩,⟨12,0,278⟩,⟨12,1,223⟩] : List Trial) (by decide +kernel)
theorem leaf359 : Covers ⟨⟨115200,109056,105984,62976⟩,⟨118784,106496,106496,61440⟩,⟨116736,110592,104448,61440⟩,⟨114688,108544,108544,61440⟩⟩ := Covers.leaf _ ([⟨1,1,219⟩,⟨1,2,220⟩,⟨2,0,1⟩,⟨4,1,132⟩,⟨9,1,92⟩,⟨9,2,92⟩,⟨10,2,134⟩,⟨12,1,134⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf360 : Covers ⟨⟨111616,111616,105472,64512⟩,⟨115200,109056,105984,62976⟩,⟨116736,110592,104448,61440⟩,⟨114688,108544,108544,61440⟩⟩ := Covers.leaf _ ([⟨1,1,284⟩,⟨1,2,689⟩,⟨2,0,592⟩,⟨2,2,653⟩,⟨4,0,63⟩,⟨9,1,172⟩,⟨9,2,511⟩,⟨10,0,74⟩,⟨10,2,555⟩,⟨12,0,180⟩,⟨12,1,323⟩] : List Trial) (by decide +kernel)
theorem leaf361 : Covers ⟨⟨27648,27648,27648,15360⟩,⟨28672,27136,27136,15360⟩,⟨27904,27904,26368,16128⟩,⟨28672,28672,25600,15360⟩⟩ := Covers.leaf _ ([⟨1,1,256⟩,⟨1,2,633⟩,⟨2,0,572⟩,⟨2,2,346⟩,⟨4,0,104⟩,⟨4,1,378⟩,⟨9,1,186⟩,⟨9,2,432⟩,⟨10,0,228⟩,⟨10,2,413⟩,⟨12,0,305⟩,⟨12,1,244⟩] : List Trial) (by decide +kernel)
theorem leaf362 : Covers ⟨⟨58368,55296,52224,30720⟩,⟨57344,57344,51200,30720⟩,⟨57856,54784,51712,32256⟩,⟨55808,55808,52736,32256⟩⟩ := Covers.leaf _ ([⟨1,1,87⟩,⟨1,2,179⟩,⟨2,0,132⟩,⟨2,2,163⟩,⟨4,1,13⟩,⟨9,1,25⟩,⟨9,2,134⟩,⟨10,0,39⟩,⟨10,2,127⟩,⟨12,0,73⟩,⟨12,1,53⟩] : List Trial) (by decide +kernel)
theorem leaf363 : Covers ⟨⟨59392,53248,53248,30720⟩,⟨58368,55296,52224,30720⟩,⟨57856,54784,51712,32256⟩,⟨55808,55808,52736,32256⟩⟩ := Covers.leaf _ ([⟨1,1,312⟩,⟨1,2,73⟩,⟨2,0,508⟩,⟨2,2,54⟩,⟨4,0,696⟩,⟨4,1,612⟩,⟨9,1,351⟩,⟨9,2,306⟩,⟨10,0,216⟩,⟨10,2,368⟩,⟨12,0,202⟩,⟨12,1,399⟩] : List Trial) (by decide +kernel)
theorem leaf364 : Covers ⟨⟨28160,28160,25088,16896⟩,⟨28928,27392,25856,16128⟩,⟨27904,27904,26368,16128⟩,⟨28672,28672,25600,15360⟩⟩ := Covers.leaf _ ([⟨1,1,101⟩,⟨1,2,164⟩,⟨2,0,126⟩,⟨2,2,35⟩,⟨4,0,7⟩,⟨4,1,133⟩,⟨9,1,3⟩,⟨9,2,160⟩,⟨10,0,30⟩,⟨10,2,147⟩,⟨12,0,80⟩,⟨12,1,40⟩] : List Trial) (by decide +kernel)
theorem leaf365 : Covers ⟨⟨28928,27392,25856,16128⟩,⟨28160,28160,25088,16896⟩,⟨27904,27904,26368,16128⟩,⟨28160,26624,26624,16896⟩⟩ := Covers.leaf _ ([⟨1,1,183⟩,⟨1,2,161⟩,⟨2,0,37⟩,⟨2,2,159⟩,⟨4,0,28⟩,⟨9,1,46⟩,⟨9,2,127⟩,⟨10,0,12⟩,⟨10,2,144⟩,⟨12,0,39⟩,⟨12,1,89⟩] : List Trial) (by decide +kernel)
theorem leaf366 : Covers ⟨⟨57600,54528,52992,31488⟩,⟨59392,53248,53248,30720⟩,⟨57856,54784,51712,32256⟩,⟨56320,53248,53248,33792⟩⟩ := Covers.leaf _ ([⟨1,1,268⟩,⟨1,2,735⟩,⟨2,0,414⟩,⟨2,2,518⟩,⟨4,0,89⟩,⟨4,1,303⟩,⟨9,1,499⟩,⟨10,0,538⟩,⟨10,2,24⟩,⟨12,0,462⟩,⟨12,1,246⟩] : List Trial) (by decide +kernel)
theorem leaf367 : Covers ⟨⟨55808,55808,52736,32256⟩,⟨57600,54528,52992,31488⟩,⟨57856,54784,51712,32256⟩,⟨56320,53248,53248,33792⟩⟩ := Covers.leaf _ ([⟨1,1,516⟩,⟨1,2,295⟩,⟨2,0,236⟩,⟨2,2,702⟩,⟨4,0,534⟩,⟨4,1,1⟩,⟨9,1,533⟩,⟨9,2,100⟩,⟨10,0,278⟩,⟨10,2,242⟩,⟨12,0,181⟩,⟨12,1,478⟩] : List Trial) (by decide +kernel)
theorem leaf368 : Covers ⟨⟨57600,54528,52992,31488⟩,⟨55808,55808,52736,32256⟩,⟨57344,54272,54272,30720⟩,⟨56320,53248,53248,33792⟩⟩ := Covers.leaf _ ([⟨1,1,132⟩,⟨1,2,218⟩,⟨2,0,58⟩,⟨2,2,167⟩,⟨9,1,129⟩,⟨9,2,35⟩,⟨10,0,58⟩,⟨10,2,66⟩,⟨12,0,27⟩,⟨12,1,133⟩] : List Trial) (by decide +kernel)
theorem leaf369 : Covers ⟨⟨59392,53248,53248,30720⟩,⟨57600,54528,52992,31488⟩,⟨57344,54272,54272,30720⟩,⟨56320,53248,53248,33792⟩⟩ := Covers.leaf _ ([⟨1,1,87⟩,⟨1,2,452⟩,⟨2,0,649⟩,⟨4,0,336⟩,⟨4,1,765⟩,⟨9,1,332⟩,⟨9,2,231⟩,⟨10,0,405⟩,⟨10,2,198⟩,⟨12,0,373⟩,⟨12,1,268⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf370 : Covers ⟨⟨27648,27648,27648,15360⟩,⟨28672,27136,27136,15360⟩,⟨27904,27904,26368,16128⟩,⟨28160,26624,26624,16896⟩⟩ := Covers.leaf _ ([⟨1,1,40⟩,⟨1,2,797⟩,⟨2,0,696⟩,⟨2,2,177⟩,⟨4,0,50⟩,⟨4,1,528⟩,⟨9,1,481⟩,⟨9,2,155⟩,⟨10,0,255⟩,⟨10,2,275⟩,⟨12,0,195⟩,⟨12,1,446⟩] : List Trial) (by decide +kernel)
theorem leaf371 : Covers ⟨⟨27904,27904,26368,16128⟩,⟨28160,28160,25088,16896⟩,⟨27136,27136,27136,16896⟩,⟨28160,26624,26624,16896⟩⟩ := Covers.leaf _ ([⟨1,1,366⟩,⟨1,2,630⟩,⟨2,0,502⟩,⟨2,2,259⟩,⟨4,0,71⟩,⟨4,1,424⟩,⟨9,1,51⟩,⟨9,2,611⟩,⟨10,0,116⟩,⟨10,2,568⟩,⟨12,0,276⟩,⟨12,1,223⟩] : List Trial) (by decide +kernel)
theorem leaf372 : Covers ⟨⟨55808,54272,54272,32256⟩,⟨56320,53248,53248,33792⟩,⟨55808,55808,52736,32256⟩,⟨54272,54272,54272,33792⟩⟩ := Covers.leaf _ ([⟨1,1,64⟩,⟨1,2,387⟩,⟨2,0,729⟩,⟨2,2,140⟩,⟨4,0,415⟩,⟨4,1,521⟩,⟨9,1,358⟩,⟨9,2,330⟩,⟨10,0,130⟩,⟨10,2,441⟩,⟨12,0,121⟩,⟨12,1,460⟩] : List Trial) (by decide +kernel)
theorem leaf373 : Covers ⟨⟨55296,55296,55296,30720⟩,⟨55808,54272,54272,32256⟩,⟨55808,55808,52736,32256⟩,⟨54272,54272,54272,33792⟩⟩ := Covers.leaf _ ([⟨1,1,52⟩,⟨1,2,185⟩,⟨2,0,132⟩,⟨2,2,121⟩,⟨4,1,84⟩,⟨9,1,68⟩,⟨9,2,66⟩,⟨10,0,116⟩,⟨10,2,41⟩,⟨12,0,111⟩,⟨12,1,49⟩] : List Trial) (by decide +kernel)
theorem leaf374 : Covers ⟨⟨13312,13312,13312,9216⟩,⟨13568,13568,13568,8448⟩,⟨14080,13312,13312,8448⟩,⟨14080,14080,12544,8448⟩⟩ := Covers.leaf _ ([⟨1,1,3⟩,⟨1,2,168⟩,⟨2,0,195⟩,⟨2,2,93⟩,⟨4,0,8⟩,⟨4,1,93⟩,⟨9,1,34⟩,⟨9,2,118⟩,⟨10,0,70⟩,⟨10,2,99⟩,⟨12,0,98⟩,⟨12,1,44⟩] : List Trial) (by decide +kernel)
theorem leaf375 : Covers ⟨⟨896,896,704,576⟩,⟨960,960,576,576⟩,⟨864,864,672,672⟩,⟨960,768,768,576⟩⟩ := Covers.leaf _ ([⟨1,1,217⟩,⟨1,2,179⟩,⟨2,0,1⟩,⟨2,2,88⟩,⟨4,0,4⟩,⟨4,1,88⟩,⟨9,1,77⟩,⟨9,2,57⟩,⟨10,0,124⟩,⟨10,2,29⟩,⟨12,0,116⟩,⟨12,1,42⟩] : List Trial) (by decide +kernel)
theorem leaf376 : Covers ⟨⟨7424,6656,5888,4608⟩,⟨7168,7168,5632,4608⟩,⟨7168,6400,6400,4608⟩,⟨6784,6784,6016,4992⟩⟩ := Covers.leaf _ ([⟨1,1,80⟩,⟨1,2,181⟩,⟨2,0,126⟩,⟨2,2,134⟩,⟨4,1,25⟩,⟨9,1,27⟩,⟨9,2,140⟩,⟨10,0,34⟩,⟨10,2,136⟩,⟨12,0,76⟩,⟨12,1,65⟩] : List Trial) (by decide +kernel)
theorem leaf377 : Covers ⟨⟨14464,12928,12160,9600⟩,⟨15360,12288,12288,9216⟩,⟨14848,13312,11776,9216⟩,⟨14336,12800,12800,9216⟩⟩ := Covers.leaf _ ([⟨1,1,13⟩,⟨1,2,41⟩,⟨2,0,35⟩,⟨2,2,3⟩,⟨4,0,9⟩,⟨4,1,36⟩,⟨9,1,13⟩,⟨9,2,26⟩,⟨10,0,17⟩,⟨10,2,24⟩,⟨12,0,22⟩,⟨12,1,16⟩] : List Trial) (by decide +kernel)
theorem leaf378 : Covers ⟨⟨13568,13568,12032,9984⟩,⟨14464,12928,12160,9600⟩,⟨14848,13312,11776,9216⟩,⟨14336,12800,12800,9216⟩⟩ := Covers.leaf _ ([⟨1,1,134⟩,⟨1,2,4⟩,⟨2,0,67⟩,⟨2,2,157⟩,⟨4,0,177⟩,⟨4,1,1⟩,⟨9,1,120⟩,⟨9,2,53⟩,⟨10,0,56⟩,⟨10,2,91⟩,⟨12,0,31⟩,⟨12,1,133⟩] : List Trial) (by decide +kernel)
theorem leaf379 : Covers ⟨⟨3328,3328,3328,2304⟩,⟨3584,3200,3200,2304⟩,⟨3392,3392,3008,2496⟩,⟨3584,3584,2816,2304⟩⟩ := Covers.leaf _ ([⟨1,1,57⟩,⟨1,2,160⟩,⟨2,0,139⟩,⟨2,2,84⟩,⟨4,0,22⟩,⟨4,1,84⟩,⟨9,1,53⟩,⟨9,2,109⟩,⟨10,0,60⟩,⟨10,2,105⟩,⟨12,0,81⟩,⟨12,1,70⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf380 : Covers ⟨⟨1728,1728,1344,1344⟩,⟨1696,1696,1504,1248⟩,⟨1792,1792,1408,1152⟩,⟨1920,1536,1536,1152⟩⟩ := Covers.leaf _ ([⟨1,1,91⟩,⟨1,2,157⟩,⟨2,0,114⟩,⟨4,0,38⟩,⟨4,1,142⟩,⟨9,1,94⟩,⟨9,2,76⟩,⟨10,0,53⟩,⟨10,2,101⟩,⟨12,0,46⟩,⟨12,1,112⟩] : List Trial) (by decide +kernel)
theorem leaf381 : Covers ⟨⟨3648,3264,2880,2496⟩,⟨3456,3456,2688,2688⟩,⟨3392,3392,3008,2496⟩,⟨3456,3072,3072,2688⟩⟩ := Covers.leaf _ ([⟨1,1,42⟩,⟨1,2,39⟩,⟨2,0,9⟩,⟨2,2,37⟩,⟨4,0,7⟩,⟨9,1,12⟩,⟨9,2,32⟩,⟨10,0,3⟩,⟨10,2,38⟩,⟨12,0,11⟩,⟨12,1,27⟩] : List Trial) (by decide +kernel)
theorem leaf382 : Covers ⟨⟨3840,3072,3072,2304⟩,⟨3648,3264,2880,2496⟩,⟨3392,3392,3008,2496⟩,⟨3456,3072,3072,2688⟩⟩ := Covers.leaf _ ([⟨1,1,89⟩,⟨1,2,76⟩,⟨2,0,102⟩,⟨2,2,29⟩,⟨4,0,119⟩,⟨4,1,125⟩,⟨9,1,165⟩,⟨10,0,95⟩,⟨10,2,48⟩,⟨12,0,43⟩,⟨12,1,133⟩] : List Trial) (by decide +kernel)
theorem leaf383 : Covers ⟨⟨3584,3200,3200,2304⟩,⟨3840,3072,3072,2304⟩,⟨3392,3392,3008,2496⟩,⟨3456,3072,3072,2688⟩⟩ := Covers.leaf _ ([⟨1,1,6379⟩,⟨4,0,5916⟩,⟨4,1,5139⟩,⟨9,1,4548⟩,⟨9,2,549⟩,⟨10,0,3351⟩,⟨10,2,1267⟩,⟨12,0,1852⟩,⟨12,1,3766⟩] : List Trial) (by decide +kernel)
theorem leaf384 : Covers ⟨⟨3328,3328,3328,2304⟩,⟨3584,3200,3200,2304⟩,⟨3392,3392,3008,2496⟩,⟨3456,3072,3072,2688⟩⟩ := Covers.leaf _ ([⟨1,1,19⟩,⟨1,2,179⟩,⟨2,0,165⟩,⟨2,2,37⟩,⟨4,0,17⟩,⟨4,1,132⟩,⟨9,1,108⟩,⟨9,2,55⟩,⟨10,0,76⟩,⟨10,2,75⟩,⟨12,0,62⟩,⟨12,1,101⟩] : List Trial) (by decide +kernel)
theorem leaf385 : Covers ⟨⟨768,768,768,768⟩,⟨864,768,768,672⟩,⟨864,864,672,672⟩,⟨832,832,832,576⟩⟩ := Covers.leaf _ ([⟨1,1,179⟩,⟨1,2,735⟩,⟨2,0,556⟩,⟨2,2,418⟩,⟨4,1,295⟩,⟨9,1,300⟩,⟨9,2,301⟩,⟨10,0,436⟩,⟨10,2,219⟩,⟨12,0,435⟩,⟨12,1,220⟩] : List Trial) (by decide +kernel)
theorem leaf386 : Covers ⟨⟨9,9,3,3⟩,⟨12,12,0,0⟩,⟨12,4,4,4⟩,⟨12,6,6,0⟩⟩ := Covers.leaf _ ([⟨1,1,10⟩,⟨1,2,2⟩,⟨1,3,7⟩,⟨2,0,2⟩,⟨4,0,3⟩,⟨6,0,2⟩,⟨6,3,1⟩,⟨8,0,2⟩,⟨10,0,2⟩,⟨12,1,2⟩] : List Trial) (by decide +kernel)
theorem leaf387 : Covers ⟨⟨18,12,12,6⟩,⟨24,12,12,0⟩,⟨18,18,6,6⟩,⟨24,8,8,8⟩⟩ := Covers.leaf _ ([⟨1,1,21⟩,⟨1,2,21⟩,⟨1,3,5⟩,⟨6,3,2⟩,⟨8,0,5⟩,⟨10,2,3⟩,⟨12,1,7⟩] : List Trial) (by decide +kernel)
theorem leaf388 : Covers ⟨⟨36,20,20,20⟩,⟨48,16,16,16⟩,⟨36,24,24,12⟩,⟨36,36,12,12⟩⟩ := Covers.leaf _ ([⟨1,1,9⟩,⟨1,2,9⟩,⟨1,3,9⟩,⟨10,2,2⟩,⟨12,1,3⟩] : List Trial) (by decide +kernel)
theorem leaf389 : Covers ⟨⟨288,240,144,96⟩,⟨288,288,96,96⟩,⟨288,224,128,128⟩,⟨240,240,144,144⟩⟩ := Covers.leaf _ ([⟨1,1,37⟩,⟨1,2,46⟩,⟨1,3,46⟩,⟨2,0,27⟩,⟨6,0,30⟩,⟨6,3,5⟩,⟨10,0,30⟩,⟨10,2,5⟩,⟨12,0,27⟩,⟨12,1,3⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf390 : Covers ⟨⟨288,192,192,96⟩,⟨288,240,144,96⟩,⟨288,224,128,128⟩,⟨240,240,144,144⟩⟩ := Covers.leaf _ ([⟨1,1,217⟩,⟨1,2,105⟩,⟨1,3,184⟩,⟨2,0,33⟩,⟨4,0,47⟩,⟨6,0,59⟩,⟨6,3,131⟩,⟨10,0,86⟩,⟨10,2,50⟩,⟨12,0,99⟩,⟨12,1,11⟩] : List Trial) (by decide +kernel)
theorem leaf391 : Covers ⟨⟨264,200,152,152⟩,⟨288,160,160,160⟩,⟨288,224,128,128⟩,⟨288,192,192,96⟩⟩ := Covers.leaf _ ([⟨1,1,8⟩,⟨1,2,8⟩,⟨1,3,8⟩,⟨6,3,3⟩,⟨10,2,3⟩,⟨12,1,3⟩] : List Trial) (by decide +kernel)
theorem leaf392 : Covers ⟨⟨528,432,336,240⟩,⟨576,384,384,192⟩,⟨528,400,304,304⟩,⟨576,448,256,256⟩⟩ := Covers.leaf _ ([⟨1,1,63⟩,⟨1,2,58⟩,⟨1,3,34⟩,⟨6,3,38⟩,⟨8,0,10⟩,⟨10,0,3⟩,⟨10,2,28⟩,⟨12,0,8⟩,⟨12,1,13⟩] : List Trial) (by decide +kernel)
theorem leaf393 : Covers ⟨⟨480,480,288,288⟩,⟨528,432,336,240⟩,⟨528,400,304,304⟩,⟨576,448,256,256⟩⟩ := Covers.leaf _ ([⟨1,1,154⟩,⟨1,2,36⟩,⟨1,3,85⟩,⟨2,0,100⟩,⟨4,0,122⟩,⟨6,3,160⟩,⟨8,0,92⟩,⟨10,2,160⟩,⟨12,0,22⟩,⟨12,1,93⟩] : List Trial) (by decide +kernel)
theorem leaf394 : Covers ⟨⟨528,432,336,240⟩,⟨480,480,288,288⟩,⟨528,400,304,304⟩,⟨480,384,384,288⟩⟩ := Covers.leaf _ ([⟨1,1,237⟩,⟨1,2,237⟩,⟨1,3,101⟩,⟨6,0,14⟩,⟨6,3,98⟩,⟨8,0,82⟩,⟨10,2,128⟩,⟨12,1,128⟩] : List Trial) (by decide +kernel)
theorem leaf395 : Covers ⟨⟨2112,1536,1536,960⟩,⟨2304,1536,1536,768⟩,⟨2208,1568,1376,992⟩,⟨2112,1728,1344,960⟩⟩ := Covers.leaf _ ([⟨1,1,8⟩,⟨1,2,8⟩,⟨1,3,3⟩,⟨6,3,3⟩,⟨8,0,2⟩,⟨10,2,3⟩,⟨12,1,3⟩] : List Trial) (by decide +kernel)
theorem leaf396 : Covers ⟨⟨1920,1536,1536,1152⟩,⟨2112,1536,1536,960⟩,⟨2208,1568,1376,992⟩,⟨2112,1728,1344,960⟩⟩ := Covers.leaf _ ([⟨1,1,226⟩,⟨1,2,205⟩,⟨1,3,205⟩,⟨6,3,162⟩,⟨10,2,162⟩,⟨12,0,63⟩,⟨12,1,1⟩] : List Trial) (by decide +kernel)
theorem leaf397 : Covers ⟨⟨1056,800,608,608⟩,⟨1104,784,688,496⟩,⟨1056,864,672,480⟩,⟨960,768,768,576⟩⟩ := Covers.leaf _ ([⟨1,1,226⟩,⟨1,2,205⟩,⟨1,3,205⟩,⟨6,3,162⟩,⟨10,2,162⟩,⟨12,0,63⟩,⟨12,1,1⟩] : List Trial) (by decide +kernel)
theorem leaf398 : Covers ⟨⟨2112,1472,1472,1088⟩,⟨2304,1408,1408,1024⟩,⟨2208,1568,1376,992⟩,⟨2112,1600,1216,1216⟩⟩ := Covers.leaf _ ([⟨1,1,8⟩,⟨1,2,8⟩,⟨1,3,8⟩,⟨6,3,3⟩,⟨10,2,3⟩,⟨12,1,3⟩] : List Trial) (by decide +kernel)
theorem leaf399 : Covers ⟨⟨1920,1536,1536,1152⟩,⟨2112,1472,1472,1088⟩,⟨2208,1568,1376,992⟩,⟨2112,1600,1216,1216⟩⟩ := Covers.leaf _ ([⟨1,1,241⟩,⟨1,2,209⟩,⟨1,3,132⟩,⟨4,0,7⟩,⟨6,0,37⟩,⟨6,3,93⟩,⟨8,0,52⟩,⟨10,2,174⟩,⟨12,0,69⟩,⟨12,1,11⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf400 : Covers ⟨⟨2112,1536,1536,960⟩,⟨2304,1536,1536,768⟩,⟨2208,1568,1376,992⟩,⟨2304,1408,1408,1024⟩⟩ := Covers.leaf _ ([⟨1,1,17⟩,⟨1,2,17⟩,⟨1,3,6⟩,⟨6,0,1⟩,⟨6,3,5⟩,⟨8,0,5⟩,⟨10,2,7⟩,⟨12,1,7⟩] : List Trial) (by decide +kernel)
theorem leaf401 : Covers ⟨⟨4224,2944,2944,2176⟩,⟨4608,2816,2816,2048⟩,⟨4224,3072,3072,1920⟩,⟨4416,3136,2752,1984⟩⟩ := Covers.leaf _ ([⟨1,1,16⟩,⟨1,2,16⟩,⟨1,3,12⟩,⟨6,0,2⟩,⟨8,0,2⟩,⟨10,2,7⟩,⟨12,1,7⟩] : List Trial) (by decide +kernel)
theorem leaf402 : Covers ⟨⟨3840,3072,3072,2304⟩,⟨4224,2944,2944,2176⟩,⟨4224,3072,3072,1920⟩,⟨4416,3136,2752,1984⟩⟩ := Covers.leaf _ ([⟨1,1,245⟩,⟨1,2,181⟩,⟨1,3,130⟩,⟨4,0,28⟩,⟨6,0,49⟩,⟨6,3,74⟩,⟨8,0,53⟩,⟨10,2,183⟩,⟨12,0,77⟩,⟨12,1,2⟩] : List Trial) (by decide +kernel)
theorem leaf403 : Covers ⟨⟨1056,704,704,608⟩,⟨1152,640,640,640⟩,⟨1152,704,704,512⟩,⟨1056,800,608,608⟩⟩ := Covers.leaf _ ([⟨1,1,8⟩,⟨1,2,8⟩,⟨1,3,8⟩,⟨6,3,3⟩,⟨10,2,3⟩,⟨12,1,3⟩] : List Trial) (by decide +kernel)
theorem leaf404 : Covers ⟨⟨2112,1472,1472,1088⟩,⟨2304,1408,1408,1024⟩,⟨2112,1408,1408,1216⟩,⟨2112,1600,1216,1216⟩⟩ := Covers.leaf _ ([⟨1,1,8⟩,⟨1,2,8⟩,⟨1,3,8⟩,⟨6,3,3⟩,⟨10,2,3⟩,⟨12,1,3⟩] : List Trial) (by decide +kernel)
theorem leaf405 : Covers ⟨⟨1920,1536,1536,1152⟩,⟨2112,1472,1472,1088⟩,⟨2112,1408,1408,1216⟩,⟨2112,1600,1216,1216⟩⟩ := Covers.leaf _ ([⟨1,1,16⟩,⟨1,2,16⟩,⟨1,3,4⟩,⟨6,0,4⟩,⟨8,0,7⟩,⟨10,2,9⟩,⟨12,1,9⟩] : List Trial) (by decide +kernel)
theorem leaf406 : Covers ⟨⟨528,400,304,304⟩,⟨480,480,288,288⟩,⟨480,352,352,352⟩,⟨480,384,384,288⟩⟩ := Covers.leaf _ ([⟨1,1,56⟩,⟨1,2,56⟩,⟨1,3,56⟩,⟨6,3,29⟩,⟨10,2,29⟩,⟨12,1,29⟩] : List Trial) (by decide +kernel)
theorem leaf407 : Covers ⟨⟨1056,704,704,608⟩,⟨960,768,768,576⟩,⟨1056,800,608,608⟩,⟨960,704,704,704⟩⟩ := Covers.leaf _ ([⟨1,1,56⟩,⟨1,2,56⟩,⟨1,3,56⟩,⟨6,3,29⟩,⟨10,2,29⟩,⟨12,1,29⟩] : List Trial) (by decide +kernel)
theorem leaf408 : Covers ⟨⟨2112,1344,1344,1344⟩,⟨2304,1280,1280,1280⟩,⟨2112,1408,1408,1216⟩,⟨2112,1600,1216,1216⟩⟩ := Covers.leaf _ ([⟨1,1,8⟩,⟨1,2,8⟩,⟨1,3,8⟩,⟨6,3,3⟩,⟨10,2,3⟩,⟨12,1,3⟩] : List Trial) (by decide +kernel)
theorem leaf409 : Covers ⟨⟨1920,1408,1408,1408⟩,⟨2112,1344,1344,1344⟩,⟨2112,1408,1408,1216⟩,⟨2112,1600,1216,1216⟩⟩ := Covers.leaf _ ([⟨1,1,56⟩,⟨1,2,56⟩,⟨1,3,56⟩,⟨6,3,29⟩,⟨10,2,29⟩,⟨12,1,29⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem leaf410 : Covers ⟨⟨432,432,336,336⟩,⟨480,480,288,288⟩,⟨480,352,352,352⟩,⟨480,384,384,288⟩⟩ := Covers.leaf _ ([⟨1,1,143⟩,⟨1,2,84⟩,⟨1,3,107⟩,⟨2,0,68⟩,⟨4,0,99⟩,⟨6,0,5⟩,⟨6,3,142⟩,⟨8,0,81⟩,⟨10,0,8⟩,⟨10,2,137⟩,⟨12,1,150⟩] : List Trial) (by decide +kernel)
theorem leaf411 : Covers ⟨⟨864,768,768,672⟩,⟨960,768,768,576⟩,⟨864,864,672,672⟩,⟨960,704,704,704⟩⟩ := Covers.leaf _ ([⟨1,1,3887⟩,⟨1,2,6723⟩,⟨1,3,3769⟩,⟨2,0,2288⟩,⟨6,0,991⟩,⟨6,3,3577⟩,⟨8,0,2126⟩,⟨10,0,1577⟩,⟨10,2,2600⟩,⟨12,1,5229⟩] : List Trial) (by decide +kernel)
theorem leaf412 : Covers ⟨⟨1728,1472,1472,1472⟩,⟨1920,1408,1408,1408⟩,⟨1728,1536,1536,1344⟩,⟨1728,1728,1344,1344⟩⟩ := Covers.leaf _ ([⟨1,1,422⟩,⟨1,2,422⟩,⟨1,3,815⟩,⟨2,0,327⟩,⟨4,0,327⟩,⟨6,0,306⟩,⟨6,3,145⟩,⟨8,0,21⟩,⟨10,2,655⟩,⟨12,1,655⟩] : List Trial) (by decide +kernel)
theorem leaf413 : Covers ⟨⟨1536,1536,1536,1536⟩,⟨1728,1472,1472,1472⟩,⟨1728,1536,1536,1344⟩,⟨1728,1728,1344,1344⟩⟩ := Covers.leaf _ ([⟨1,1,9⟩,⟨1,2,27⟩,⟨1,3,27⟩,⟨2,0,36⟩,⟨4,0,18⟩,⟨6,3,41⟩,⟨8,0,18⟩,⟨10,2,41⟩,⟨12,0,3⟩,⟨12,1,37⟩] : List Trial) (by decide +kernel)

end FourShore32

namespace FourShore32
theorem node000 : Covers ⟨⟨34,34,22,6⟩,⟨32,32,32,0⟩,⟨40,40,16,0⟩,⟨48,24,24,0⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf001 leaf002))))
theorem node001 : Covers ⟨⟨16,16,16,0⟩,⟨20,20,8,0⟩,⟨18,18,6,6⟩,⟨24,12,12,0⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node000 leaf003)))
theorem node002 : Covers ⟨⟨9,9,3,3⟩,⟨12,12,0,0⟩,⟨8,8,8,0⟩,⟨12,6,6,0⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf000 node001))))
theorem node003 : Covers ⟨⟨136,112,112,24⟩,⟨128,128,128,0⟩,⟨160,112,112,0⟩,⟨136,136,88,24⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf006 leaf007))))
theorem node004 : Covers ⟨⟨64,64,64,0⟩,⟨80,56,56,0⟩,⟨68,68,44,12⟩,⟨72,48,48,24⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node003 leaf008))))
theorem node005 : Covers ⟨⟨32,32,32,0⟩,⟨34,34,22,6⟩,⟨36,24,24,12⟩,⟨48,24,24,0⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf005 node004)))
theorem node006 : Covers ⟨⟨18,12,12,6⟩,⟨24,12,12,0⟩,⟨18,18,6,6⟩,⟨16,16,16,0⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf004 node005))))))
theorem node007 : Covers ⟨⟨1152,768,768,384⟩,⟨1088,896,704,384⟩,⟨1120,928,736,288⟩,⟨992,992,800,288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf011 leaf012))))
theorem node008 : Covers ⟨⟨560,464,368,144⟩,⟨576,384,384,192⟩,⟨496,496,400,144⟩,⟨512,512,320,192⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf010 node007))))
theorem node009 : Covers ⟨⟨248,248,200,72⟩,⟨272,272,176,48⟩,⟨256,256,160,96⟩,⟨288,192,192,96⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node008 leaf013))))
theorem node010 : Covers ⟨⟨1152,768,768,384⟩,⟨1088,896,704,384⟩,⟨1024,832,832,384⟩,⟨992,992,800,288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf015 leaf016))))
theorem node011 : Covers ⟨⟨512,416,416,192⟩,⟨576,384,384,192⟩,⟨496,496,400,144⟩,⟨512,512,320,192⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf014 node010))))
theorem node012 : Covers ⟨⟨2048,1664,1664,768⟩,⟨2048,1856,1472,768⟩,⟨1920,1920,1536,768⟩,⟨1984,1984,1600,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf018 leaf019))))
theorem node013 : Covers ⟨⟨960,960,768,384⟩,⟨1024,1024,640,384⟩,⟨1024,832,832,384⟩,⟨992,992,800,288⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf017 node012))))
theorem node014 : Covers ⟨⟨8192,6656,6656,3072⟩,⟨7936,7168,6400,3072⟩,⟨8064,7296,6528,2688⟩,⟨7552,7552,6784,2688⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf021 leaf022))))
theorem node015 : Covers ⟨⟨4032,3648,3264,1344⟩,⟨4096,3328,3328,1536⟩,⟨3776,3776,3392,1344⟩,⟨3840,3840,3072,1536⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf020 node014))))
theorem node016 : Covers ⟨⟨1888,1888,1696,672⟩,⟨1984,1984,1600,576⟩,⟨1920,1920,1536,768⟩,⟨2048,1664,1664,768⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node015 leaf023))))
theorem node017 : Covers ⟨⟨8192,6656,6656,3072⟩,⟨7936,7168,6400,3072⟩,⟨7680,6912,6912,3072⟩,⟨7552,7552,6784,2688⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf025 leaf026))))
theorem node018 : Covers ⟨⟨3840,3456,3456,1536⟩,⟨4096,3328,3328,1536⟩,⟨3776,3776,3392,1344⟩,⟨3840,3840,3072,1536⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf024 node017))))
theorem node019 : Covers ⟨⟨61440,55296,55296,24576⟩,⟨60416,57344,54272,24576⟩,⟨60928,57856,54784,23040⟩,⟨58880,58880,55808,23040⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf029 leaf030))))
theorem node020 : Covers ⟨⟨30464,28928,27392,11520⟩,⟨30720,27648,27648,12288⟩,⟨29440,29440,27904,11520⟩,⟨29696,29696,26624,12288⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf028 node019))))
theorem node021 : Covers ⟨⟨14720,14720,13952,5760⟩,⟨15104,15104,13568,5376⟩,⟨14848,14848,13312,6144⟩,⟨15360,13824,13824,6144⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node020 leaf031))))
theorem node022 : Covers ⟨⟨61440,55296,55296,24576⟩,⟨60416,57344,54272,24576⟩,⟨59392,56320,56320,24576⟩,⟨58880,58880,55808,23040⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf033 leaf034))))
theorem node023 : Covers ⟨⟨29696,28160,28160,12288⟩,⟨30720,27648,27648,12288⟩,⟨29440,29440,27904,11520⟩,⟨29696,29696,26624,12288⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf032 node022))))
theorem node024 : Covers ⟨⟨114688,114688,114688,49152⟩,⟨116224,116224,113152,47616⟩,⟨116736,116736,110592,49152⟩,⟨118784,112640,112640,49152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf037 leaf038)))
theorem node025 : Covers ⟨⟨57344,57344,57344,24576⟩,⟨58368,58368,55296,24576⟩,⟨59392,56320,56320,24576⟩,⟨58880,58880,55808,23040⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf036 node024)))
theorem node026 : Covers ⟨⟨28672,28672,28672,12288⟩,⟨29696,28160,28160,12288⟩,⟨29440,29440,27904,11520⟩,⟨29696,29696,26624,12288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf035 node025)))
theorem node027 : Covers ⟨⟨14336,14336,14336,6144⟩,⟨14720,14720,13952,5760⟩,⟨14848,14848,13312,6144⟩,⟨15360,13824,13824,6144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node023 node026)))
theorem node028 : Covers ⟨⟨7168,7168,7168,3072⟩,⟨7424,7424,6656,3072⟩,⟨7680,6912,6912,3072⟩,⟨7552,7552,6784,2688⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node021 node027)))
theorem node029 : Covers ⟨⟨3584,3584,3584,1536⟩,⟨3840,3456,3456,1536⟩,⟨3776,3776,3392,1344⟩,⟨3840,3840,3072,1536⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf027 node028)))
theorem node030 : Covers ⟨⟨1792,1792,1792,768⟩,⟨1888,1888,1696,672⟩,⟨1920,1920,1536,768⟩,⟨2048,1664,1664,768⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node018 node029)))
theorem node031 : Covers ⟨⟨896,896,896,384⟩,⟨960,960,768,384⟩,⟨1024,832,832,384⟩,⟨992,992,800,288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node016 node030)))
theorem node032 : Covers ⟨⟨448,448,448,192⟩,⟨512,416,416,192⟩,⟨496,496,400,144⟩,⟨512,512,320,192⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node013 node031)))
theorem node033 : Covers ⟨⟨224,224,224,96⟩,⟨248,248,200,72⟩,⟨256,256,160,96⟩,⟨288,192,192,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node011 node032)))
theorem node034 : Covers ⟨⟨112,112,112,48⟩,⟨128,128,80,48⟩,⟨136,136,88,24⟩,⟨144,96,96,48⟩⟩ := (Covers.s12 _ (Covers.split _ node009 node033))
theorem node035 : Covers ⟨⟨68,68,44,12⟩,⟨72,72,24,24⟩,⟨56,56,56,24⟩,⟨72,48,48,24⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf009 node034))))
theorem node036 : Covers ⟨⟨576,384,384,192⟩,⟨560,464,368,144⟩,⟨496,496,400,144⟩,⟨544,448,448,96⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf040 leaf041)))
theorem node037 : Covers ⟨⟨248,248,200,72⟩,⟨272,272,176,48⟩,⟨272,224,224,48⟩,⟨288,192,192,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf039 node036)))))
theorem node038 : Covers ⟨⟨512,416,416,192⟩,⟨576,384,384,192⟩,⟨496,496,400,144⟩,⟨544,448,448,96⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf042 leaf043)))
theorem node039 : Covers ⟨⟨7936,7168,7168,2304⟩,⟨7936,7552,6784,2304⟩,⟨8064,7296,6528,2688⟩,⟨7552,7552,6784,2688⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf046 leaf047))))
theorem node040 : Covers ⟨⟨4032,3648,3264,1344⟩,⟨3968,3968,3200,1152⟩,⟨3776,3776,3392,1344⟩,⟨3968,3584,3584,1152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf045 node039)))))
theorem node041 : Covers ⟨⟨7552,7552,6784,2688⟩,⟨7872,7104,6720,2880⟩,⟨8064,7296,6528,2688⟩,⟨7936,7168,7168,2304⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf049 leaf050)))
theorem node042 : Covers ⟨⟨4096,3328,3328,1536⟩,⟨4032,3648,3264,1344⟩,⟨3776,3776,3392,1344⟩,⟨3968,3584,3584,1152⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf048 node041)))
theorem node043 : Covers ⟨⟨1888,1888,1696,672⟩,⟨1984,1984,1600,576⟩,⟨1984,1792,1792,576⟩,⟨2048,1664,1664,768⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node040 node042)))))
theorem node044 : Covers ⟨⟨16128,13824,13824,5376⟩,⟨16384,13312,13312,6144⟩,⟨15744,14208,13440,5760⟩,⟨15360,13824,13824,6144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf052 leaf053)))))
theorem node045 : Covers ⟨⟨8192,6656,6656,3072⟩,⟨7872,7104,6720,2880⟩,⟨7680,6912,6912,3072⟩,⟨7936,7168,7168,2304⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node044 leaf054))))
theorem node046 : Covers ⟨⟨3840,3456,3456,1536⟩,⟨4096,3328,3328,1536⟩,⟨3776,3776,3392,1344⟩,⟨3968,3584,3584,1152⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf051 node045)))
theorem node047 : Covers ⟨⟨30720,27648,27648,12288⟩,⟨30464,28928,27392,11520⟩,⟨29440,29440,27904,11520⟩,⟨30208,28672,28672,10752⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf057 leaf058)))
theorem node048 : Covers ⟨⟨14720,14720,13952,5760⟩,⟨15104,15104,13568,5376⟩,⟨15104,14336,14336,5376⟩,⟨15360,13824,13824,6144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf056 node047)))))
theorem node049 : Covers ⟨⟨61440,55296,55296,24576⟩,⟨60160,57088,55552,23808⟩,⟨59392,56320,56320,24576⟩,⟨60416,57344,57344,21504⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf060 leaf061))))
theorem node050 : Covers ⟨⟨29696,28160,28160,12288⟩,⟨30720,27648,27648,12288⟩,⟨29440,29440,27904,11520⟩,⟨30208,28672,28672,10752⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf059 node049)))
theorem node051 : Covers ⟨⟨114688,114688,114688,49152⟩,⟨116224,116224,113152,47616⟩,⟨117760,114688,114688,46080⟩,⟨118784,112640,112640,49152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf064 leaf065)))
theorem node052 : Covers ⟨⟨57344,57344,57344,24576⟩,⟨58880,57344,57344,23040⟩,⟨59392,56320,56320,24576⟩,⟨58880,58880,55808,23040⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf063 node051)))
theorem node053 : Covers ⟨⟨28672,28672,28672,12288⟩,⟨29696,28160,28160,12288⟩,⟨29440,29440,27904,11520⟩,⟨30208,28672,28672,10752⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf062 node052)))
theorem node054 : Covers ⟨⟨14336,14336,14336,6144⟩,⟨14720,14720,13952,5760⟩,⟨15104,14336,14336,5376⟩,⟨15360,13824,13824,6144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node050 node053)))
theorem node055 : Covers ⟨⟨7168,7168,7168,3072⟩,⟨7552,7168,7168,2688⟩,⟨7680,6912,6912,3072⟩,⟨7552,7552,6784,2688⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node048 node054)))
theorem node056 : Covers ⟨⟨3584,3584,3584,1536⟩,⟨3840,3456,3456,1536⟩,⟨3776,3776,3392,1344⟩,⟨3968,3584,3584,1152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf055 node055)))
theorem node057 : Covers ⟨⟨1792,1792,1792,768⟩,⟨1888,1888,1696,672⟩,⟨1984,1792,1792,576⟩,⟨2048,1664,1664,768⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node046 node056)))
theorem node058 : Covers ⟨⟨896,896,896,384⟩,⟨992,896,896,288⟩,⟨1024,832,832,384⟩,⟨992,992,800,288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node043 node057)))
theorem node059 : Covers ⟨⟨448,448,448,192⟩,⟨512,416,416,192⟩,⟨496,496,400,144⟩,⟨544,448,448,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf044 node058)))
theorem node060 : Covers ⟨⟨224,224,224,96⟩,⟨248,248,200,72⟩,⟨272,224,224,48⟩,⟨288,192,192,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node038 node059)))
theorem node061 : Covers ⟨⟨136,112,112,24⟩,⟨144,96,96,48⟩,⟨136,136,88,24⟩,⟨112,112,112,48⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node037 node060))))))
theorem node062 : Covers ⟨⟨1920,1920,1920,384⟩,⟨2016,2016,1824,288⟩,⟨2048,2048,1664,384⟩,⟨2176,1792,1792,384⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf068 leaf069)))
theorem node063 : Covers ⟨⟨960,960,960,192⟩,⟨1024,1024,832,192⟩,⟨1056,1056,864,96⟩,⟨1088,896,896,192⟩⟩ := (Covers.s12 _ (Covers.split _ leaf067 node062))
theorem node064 : Covers ⟨⟨528,528,432,48⟩,⟨544,544,352,96⟩,⟨480,480,480,96⟩,⟨544,448,448,96⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf066 node063))))
theorem node065 : Covers ⟨⟨1920,1920,1920,384⟩,⟨2016,2016,1824,288⟩,⟨2112,1920,1920,192⟩,⟨2176,1792,1792,384⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf071 leaf072)))
theorem node066 : Covers ⟨⟨1056,960,960,96⟩,⟨1088,896,896,192⟩,⟨1056,1056,864,96⟩,⟨960,960,960,192⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf070 node065))))))
theorem node067 : Covers ⟨⟨512,512,512,0⟩,⟨528,528,432,48⟩,⟨480,480,480,96⟩,⟨544,448,448,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node066 leaf073)))
theorem node068 : Covers ⟨⟨240,240,240,48⟩,⟨256,256,256,0⟩,⟨272,224,224,48⟩,⟨272,272,176,48⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node064 node067))))
theorem node069 : Covers ⟨⟨1952,1952,1760,480⟩,⟨1920,1920,1920,384⟩,⟨2048,2048,1664,384⟩,⟨2176,1792,1792,384⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf075 leaf076))))
theorem node070 : Covers ⟨⟨960,960,960,192⟩,⟨1024,1024,832,192⟩,⟨992,992,800,288⟩,⟨1088,896,896,192⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node069 leaf077)))
theorem node071 : Covers ⟨⟨496,496,400,144⟩,⟨544,544,352,96⟩,⟨480,480,480,96⟩,⟨544,448,448,96⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf074 node070))))
theorem node072 : Covers ⟨⟨1952,1952,1760,480⟩,⟨1984,1984,1600,576⟩,⟨1984,1792,1792,576⟩,⟨2176,1792,1792,384⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf078 leaf079)))))
theorem node073 : Covers ⟨⟨1920,1920,1920,384⟩,⟨1952,1952,1760,480⟩,⟨1984,1792,1792,576⟩,⟨2176,1792,1792,384⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf080 leaf081)))
theorem node074 : Covers ⟨⟨992,896,896,288⟩,⟨1088,896,896,192⟩,⟨992,992,800,288⟩,⟨960,960,960,192⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node072 node073))))))
theorem node075 : Covers ⟨⟨14848,14848,14848,4608⟩,⟨15232,15232,14464,4224⟩,⟨15360,15360,13824,4608⟩,⟨15872,14336,14336,4608⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf084 leaf085)))
theorem node076 : Covers ⟨⟨7424,7424,7424,2304⟩,⟨7680,7680,6912,2304⟩,⟨7808,7808,7040,1920⟩,⟨7936,7168,7168,2304⟩⟩ := (Covers.s12 _ (Covers.split _ leaf083 node075))
theorem node077 : Covers ⟨⟨3904,3904,3520,960⟩,⟨3968,3968,3200,1152⟩,⟨3712,3712,3712,1152⟩,⟨3968,3584,3584,1152⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf082 node076))))
theorem node078 : Covers ⟨⟨14848,14848,14848,4608⟩,⟨15232,15232,14464,4224⟩,⟨15616,14848,14848,3840⟩,⟨15872,14336,14336,4608⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf087 leaf088)))
theorem node079 : Covers ⟨⟨7808,7424,7424,1920⟩,⟨7936,7168,7168,2304⟩,⟨7808,7808,7040,1920⟩,⟨7424,7424,7424,2304⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf086 node078))))))
theorem node080 : Covers ⟨⟨3840,3840,3840,768⟩,⟨3904,3904,3520,960⟩,⟨3712,3712,3712,1152⟩,⟨3968,3584,3584,1152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node079 leaf089)))
theorem node081 : Covers ⟨⟨1856,1856,1856,576⟩,⟨1920,1920,1920,384⟩,⟨1984,1792,1792,576⟩,⟨1984,1984,1600,576⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node077 node080))))
theorem node082 : Covers ⟨⟨14976,14976,14208,4992⟩,⟨14848,14848,14848,4608⟩,⟨15360,15360,13824,4608⟩,⟨15872,14336,14336,4608⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf091 leaf092))))
theorem node083 : Covers ⟨⟨7424,7424,7424,2304⟩,⟨7680,7680,6912,2304⟩,⟨7552,7552,6784,2688⟩,⟨7936,7168,7168,2304⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node082 leaf093)))
theorem node084 : Covers ⟨⟨3776,3776,3392,1344⟩,⟨3968,3968,3200,1152⟩,⟨3712,3712,3712,1152⟩,⟨3968,3584,3584,1152⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf090 node083))))
theorem node085 : Covers ⟨⟨31744,28672,28672,9216⟩,⟨30976,29440,27904,9984⟩,⟨29952,29952,28416,9984⟩,⟨30208,28672,28672,10752⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf095 leaf096)))
theorem node086 : Covers ⟨⟨14976,14976,14208,4992⟩,⟨15104,15104,13568,5376⟩,⟨15104,14336,14336,5376⟩,⟨15872,14336,14336,4608⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf094 node085)))))
theorem node087 : Covers ⟨⟨14848,14848,14848,4608⟩,⟨14976,14976,14208,4992⟩,⟨15104,14336,14336,5376⟩,⟨15872,14336,14336,4608⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf097 leaf098)))
theorem node088 : Covers ⟨⟨7552,7168,7168,2688⟩,⟨7936,7168,7168,2304⟩,⟨7552,7552,6784,2688⟩,⟨7424,7424,7424,2304⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node086 node087))))))
theorem node089 : Covers ⟨⟨29696,29696,29696,9216⟩,⟨29952,29952,28416,9984⟩,⟨29184,29184,29184,10752⟩,⟨30208,28672,28672,10752⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf100 leaf101)))
theorem node090 : Covers ⟨⟨14592,14592,14592,5376⟩,⟨14848,14848,14848,4608⟩,⟨15104,14336,14336,5376⟩,⟨15104,15104,13568,5376⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf099 node089))))
theorem node091 : Covers ⟨⟨28672,28672,28672,12288⟩,⟨29440,29440,27904,11520⟩,⟨29184,29184,29184,10752⟩,⟨30208,28672,28672,10752⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf103 leaf104)))
theorem node092 : Covers ⟨⟨14336,14336,14336,6144⟩,⟨14592,14592,14592,5376⟩,⟨15104,14336,14336,5376⟩,⟨15104,15104,13568,5376⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf102 node091)))
theorem node093 : Covers ⟨⟨7168,7168,7168,3072⟩,⟨7552,7168,7168,2688⟩,⟨7552,7552,6784,2688⟩,⟨7424,7424,7424,2304⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node090 node092)))
theorem node094 : Covers ⟨⟨3584,3584,3584,1536⟩,⟨3776,3776,3392,1344⟩,⟨3712,3712,3712,1152⟩,⟨3968,3584,3584,1152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node088 node093)))
theorem node095 : Covers ⟨⟨1792,1792,1792,768⟩,⟨1856,1856,1856,576⟩,⟨1984,1792,1792,576⟩,⟨1984,1984,1600,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node084 node094)))
theorem node096 : Covers ⟨⟨896,896,896,384⟩,⟨992,896,896,288⟩,⟨992,992,800,288⟩,⟨960,960,960,192⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node081 node095)))
theorem node097 : Covers ⟨⟨448,448,448,192⟩,⟨496,496,400,144⟩,⟨480,480,480,96⟩,⟨544,448,448,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node074 node096)))
theorem node098 : Covers ⟨⟨224,224,224,96⟩,⟨240,240,240,48⟩,⟨272,224,224,48⟩,⟨272,272,176,48⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node071 node097)))
theorem node099 : Covers ⟨⟨128,128,128,0⟩,⟨136,112,112,24⟩,⟨136,136,88,24⟩,⟨112,112,112,48⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node068 node098))))
theorem node100 : Covers ⟨⟨64,64,64,0⟩,⟨68,68,44,12⟩,⟨56,56,56,24⟩,⟨72,48,48,24⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node061 node099)))
theorem node101 : Covers ⟨⟨28,28,28,12⟩,⟨32,32,32,0⟩,⟨36,24,24,12⟩,⟨36,36,12,12⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node035 node100))))
theorem node102 : Covers ⟨⟨480,480,288,288⟩,⟨528,432,336,240⟩,⟨576,480,288,192⟩,⟨512,512,320,192⟩⟩ := (Covers.s12 _ (Covers.split _ leaf107 leaf108))
theorem node103 : Covers ⟨⟨288,192,192,96⟩,⟨288,240,144,96⟩,⟨256,256,160,96⟩,⟨240,240,144,144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf106 node102))))
theorem node104 : Covers ⟨⟨128,128,80,48⟩,⟨144,144,48,48⟩,⟨120,120,72,72⟩,⟨144,96,96,48⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf105 node103)))))
theorem node105 : Covers ⟨⟨2048,1856,1472,768⟩,⟨2048,2048,1280,768⟩,⟨2176,1792,1408,768⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf109 leaf110))))))
theorem node106 : Covers ⟨⟨7424,7424,5888,3840⟩,⟨8064,7296,5760,3456⟩,⟨7808,7040,6272,3456⟩,⟨8192,7424,5888,3072⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf113 leaf114)))
theorem node107 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨3904,3520,3136,1728⟩,⟨4096,3712,2944,1536⟩,⟨4352,3584,2816,1536⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf112 node106)))
theorem node108 : Covers ⟨⟨2048,1664,1664,768⟩,⟨2048,1856,1472,768⟩,⟨2176,1792,1408,768⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf111 node107))))
theorem node109 : Covers ⟨⟨1088,896,704,384⟩,⟨1024,1024,640,384⟩,⟨1024,832,832,384⟩,⟨928,928,736,480⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node105 node108))))
theorem node110 : Covers ⟨⟨7424,7424,5888,3840⟩,⟨8064,7296,5760,3456⟩,⟨7808,7040,6272,3456⟩,⟨8320,6784,6016,3456⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf118 leaf119)))
theorem node111 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨3904,3520,3136,1728⟩,⟨4160,3392,3008,1728⟩,⟨4352,3584,2816,1536⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf117 node110)))
theorem node112 : Covers ⟨⟨1856,1856,1472,960⟩,⟨2080,1696,1504,864⟩,⟨2176,1792,1408,768⟩,⟨2048,1664,1664,768⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf116 node111)))
theorem node113 : Covers ⟨⟨1152,768,768,384⟩,⟨1088,896,704,384⟩,⟨1024,832,832,384⟩,⟨928,928,736,480⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf115 node112))))
theorem node114 : Covers ⟨⟨512,416,416,192⟩,⟨576,384,384,192⟩,⟨464,464,368,240⟩,⟨512,512,320,192⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node109 node113))))
theorem node115 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨3904,3520,3136,1728⟩,⟨4096,3712,2944,1536⟩,⟨3840,3840,3072,1536⟩⟩ := (Covers.s12 _ (Covers.split _ leaf122 leaf123))
theorem node116 : Covers ⟨⟨2048,1664,1664,768⟩,⟨2048,1856,1472,768⟩,⟨1920,1920,1536,768⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf121 node115))))
theorem node117 : Covers ⟨⟨960,960,768,384⟩,⟨1024,1024,640,384⟩,⟨1024,832,832,384⟩,⟨928,928,736,480⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf120 node116))))
theorem node118 : Covers ⟨⟨15360,14592,13056,6144⟩,⟨15360,15360,12288,6144⟩,⟨15872,14336,12800,6144⟩,⟨14592,14592,13056,6912⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf124 leaf125))))))
theorem node119 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨29952,28416,26880,13056⟩,⟨30720,29184,26112,12288⟩,⟨31744,28672,25600,12288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf127 leaf128)))
theorem node120 : Covers ⟨⟨15360,13824,13824,6144⟩,⟨15360,14592,13056,6144⟩,⟨15872,14336,12800,6144⟩,⟨14592,14592,13056,6912⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf126 node119))))
theorem node121 : Covers ⟨⟨7936,7168,6400,3072⟩,⟨7680,7680,6144,3072⟩,⟨7680,6912,6912,3072⟩,⟨7296,7296,6528,3456⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node118 node120))))
theorem node122 : Covers ⟨⟨58368,58368,52224,27648⟩,⟨60928,57856,51712,26112⟩,⟨59904,56832,53760,26112⟩,⟨61952,55808,52736,26112⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf132 leaf133)))
theorem node123 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨29952,28416,26880,13056⟩,⟨30976,27904,26368,13056⟩,⟨31744,28672,25600,12288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf131 node122)))
theorem node124 : Covers ⟨⟨14592,14592,13056,6912⟩,⟨15488,13952,13184,6528⟩,⟨15872,14336,12800,6144⟩,⟨15360,13824,13824,6144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf130 node123)))
theorem node125 : Covers ⟨⟨8192,6656,6656,3072⟩,⟨7936,7168,6400,3072⟩,⟨7680,6912,6912,3072⟩,⟨7296,7296,6528,3456⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf129 node124))))
theorem node126 : Covers ⟨⟨3840,3456,3456,1536⟩,⟨4096,3328,3328,1536⟩,⟨3648,3648,3264,1728⟩,⟨3840,3840,3072,1536⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node121 node125))))
theorem node127 : Covers ⟨⟨15360,13824,13824,6144⟩,⟨15360,14592,13056,6144⟩,⟨14848,14848,13312,6144⟩,⟨14592,14592,13056,6912⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf135 leaf136))))
theorem node128 : Covers ⟨⟨7424,7424,6656,3072⟩,⟨7680,7680,6144,3072⟩,⟨7680,6912,6912,3072⟩,⟨7296,7296,6528,3456⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf134 node127))))
theorem node129 : Covers ⟨⟨118784,112640,112640,49152⟩,⟨118784,115712,109568,49152⟩,⟨120832,114688,108544,49152⟩,⟨115712,115712,109568,52224⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf138 leaf139))))
theorem node130 : Covers ⟨⟨60416,57344,54272,24576⟩,⟨59392,59392,53248,24576⟩,⟨59392,56320,56320,24576⟩,⟨57856,57856,54784,26112⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf137 node129))))
theorem node131 : Covers ⟨⟨115712,115712,109568,52224⟩,⟨119296,113152,110080,50688⟩,⟨120832,114688,108544,49152⟩,⟨118784,112640,112640,49152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf141 leaf142)))
theorem node132 : Covers ⟨⟨61440,55296,55296,24576⟩,⟨60416,57344,54272,24576⟩,⟨59392,56320,56320,24576⟩,⟨57856,57856,54784,26112⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf140 node131))))
theorem node133 : Covers ⟨⟨29696,28160,28160,12288⟩,⟨30720,27648,27648,12288⟩,⟨28928,28928,27392,13056⟩,⟨29696,29696,26624,12288⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node130 node132))))
theorem node134 : Covers ⟨⟨115200,115200,112128,50688⟩,⟨114688,114688,114688,49152⟩,⟨116736,116736,110592,49152⟩,⟨118784,112640,112640,49152⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf144 leaf145))))
theorem node135 : Covers ⟨⟨57344,57344,57344,24576⟩,⟨58368,58368,55296,24576⟩,⟨59392,56320,56320,24576⟩,⟨57856,57856,54784,26112⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node134 leaf146))))
theorem node136 : Covers ⟨⟨28672,28672,28672,12288⟩,⟨29696,28160,28160,12288⟩,⟨28928,28928,27392,13056⟩,⟨29696,29696,26624,12288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf143 node135)))
theorem node137 : Covers ⟨⟨14464,14464,13696,6528⟩,⟨14336,14336,14336,6144⟩,⟨14848,14848,13312,6144⟩,⟨15360,13824,13824,6144⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node133 node136))))
theorem node138 : Covers ⟨⟨61440,55296,55296,24576⟩,⟨60416,57344,54272,24576⟩,⟨59904,56832,53760,26112⟩,⟨57856,57856,54784,26112⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf148 leaf149))))
theorem node139 : Covers ⟨⟨29952,28416,26880,13056⟩,⟨30720,27648,27648,12288⟩,⟨28928,28928,27392,13056⟩,⟨29696,29696,26624,12288⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf147 node138))))
theorem node140 : Covers ⟨⟨14592,14592,13056,6912⟩,⟨14464,14464,13696,6528⟩,⟨14848,14848,13312,6144⟩,⟨15360,13824,13824,6144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node139 leaf150)))
theorem node141 : Covers ⟨⟨7168,7168,7168,3072⟩,⟨7424,7424,6656,3072⟩,⟨7680,6912,6912,3072⟩,⟨7296,7296,6528,3456⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node137 node140))))
theorem node142 : Covers ⟨⟨3584,3584,3584,1536⟩,⟨3840,3456,3456,1536⟩,⟨3648,3648,3264,1728⟩,⟨3840,3840,3072,1536⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node128 node141)))
theorem node143 : Covers ⟨⟨1824,1824,1632,864⟩,⟨1792,1792,1792,768⟩,⟨1920,1920,1536,768⟩,⟨2048,1664,1664,768⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node126 node142))))
theorem node144 : Covers ⟨⟨15488,14720,12416,6528⟩,⟨15360,15360,12288,6144⟩,⟨15872,14336,12800,6144⟩,⟨14592,14592,13056,6912⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf151 leaf152))))))
theorem node145 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨30464,28928,25856,13056⟩,⟨31232,28160,25088,13824⟩,⟨30976,29440,24832,13056⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf154 leaf155)))
theorem node146 : Covers ⟨⟨15616,14080,12544,6912⟩,⟨15488,14720,12416,6528⟩,⟨15872,14336,12800,6144⟩,⟨14592,14592,13056,6912⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf153 node145))))))
theorem node147 : Covers ⟨⟨7936,7168,6400,3072⟩,⟨7680,7680,6144,3072⟩,⟨7808,7040,6272,3456⟩,⟨7296,7296,6528,3456⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node144 node146))))
theorem node148 : Covers ⟨⟨60416,57344,51200,27648⟩,⟨58368,58368,52224,27648⟩,⟨60928,57856,51712,26112⟩,⟨61952,55808,52736,26112⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf158 leaf159))))
theorem node149 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨30464,28928,25856,13056⟩,⟨30976,27904,26368,13056⟩,⟨31232,28160,25088,13824⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node148 leaf160))))
theorem node150 : Covers ⟨⟨14592,14592,13056,6912⟩,⟨15488,13952,13184,6528⟩,⟨15872,14336,12800,6144⟩,⟨15616,14080,12544,6912⟩⟩ := (Covers.s12 _ (Covers.split _ leaf157 node149))
theorem node151 : Covers ⟨⟨8192,6656,6656,3072⟩,⟨7936,7168,6400,3072⟩,⟨7808,7040,6272,3456⟩,⟨7296,7296,6528,3456⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf156 node150))))
theorem node152 : Covers ⟨⟨3904,3520,3136,1728⟩,⟨4096,3328,3328,1536⟩,⟨3648,3648,3264,1728⟩,⟨3840,3840,3072,1536⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node147 node151))))
theorem node153 : Covers ⟨⟨29696,29696,25088,13824⟩,⟨29184,29184,26112,13824⟩,⟨29952,29952,25344,13056⟩,⟨31232,28160,25088,13824⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf162 leaf163))))
theorem node154 : Covers ⟨⟨14592,14592,13056,6912⟩,⟨14976,14976,12672,6528⟩,⟨15104,15104,12032,6912⟩,⟨15616,14080,12544,6912⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node153 leaf164)))
theorem node155 : Covers ⟨⟨7552,7552,6016,3456⟩,⟨7680,7680,6144,3072⟩,⟨7808,7040,6272,3456⟩,⟨7296,7296,6528,3456⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf161 node154)))))
theorem node156 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨3904,3520,3136,1728⟩,⟨3648,3648,3264,1728⟩,⟨3840,3840,3072,1536⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node155 leaf165)))
theorem node157 : Covers ⟨⟨1856,1856,1472,960⟩,⟨1824,1824,1632,864⟩,⟨1920,1920,1536,768⟩,⟨2048,1664,1664,768⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node152 node156)))
theorem node158 : Covers ⟨⟨896,896,896,384⟩,⟨960,960,768,384⟩,⟨1024,832,832,384⟩,⟨928,928,736,480⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node143 node157))))
theorem node159 : Covers ⟨⟨448,448,448,192⟩,⟨512,416,416,192⟩,⟨464,464,368,240⟩,⟨512,512,320,192⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node117 node158)))
theorem node160 : Covers ⟨⟨232,232,184,120⟩,⟨224,224,224,96⟩,⟨256,256,160,96⟩,⟨288,192,192,96⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node114 node159))))
theorem node161 : Covers ⟨⟨2080,1888,1312,864⟩,⟨2048,2048,1280,768⟩,⟨2176,1792,1408,768⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf166 leaf167))))))
theorem node162 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨4032,3648,2880,1728⟩,⟨4224,3456,2688,1920⟩,⟨4160,3776,2624,1728⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf169 leaf170)))
theorem node163 : Covers ⟨⟨2112,1728,1344,960⟩,⟨2080,1888,1312,864⟩,⟨2176,1792,1408,768⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf168 node162))))))
theorem node164 : Covers ⟨⟨1088,896,704,384⟩,⟨1024,1024,640,384⟩,⟨1056,864,672,480⟩,⟨928,928,736,480⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node161 node163))))
theorem node165 : Covers ⟨⟨7936,7168,5632,3840⟩,⟨7424,7424,5888,3840⟩,⟨8064,7296,5760,3456⟩,⟨8320,6784,6016,3456⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf173 leaf174))))
theorem node166 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨4032,3648,2880,1728⟩,⟨4160,3392,3008,1728⟩,⟨4224,3456,2688,1920⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node165 leaf175))))
theorem node167 : Covers ⟨⟨1856,1856,1472,960⟩,⟨2080,1696,1504,864⟩,⟨2176,1792,1408,768⟩,⟨2112,1728,1344,960⟩⟩ := (Covers.s12 _ (Covers.split _ leaf172 node166))
theorem node168 : Covers ⟨⟨1152,768,768,384⟩,⟨1088,896,704,384⟩,⟨1056,864,672,480⟩,⟨928,928,736,480⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf171 node167))))
theorem node169 : Covers ⟨⟨528,432,336,240⟩,⟨576,384,384,192⟩,⟨464,464,368,240⟩,⟨512,512,320,192⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node164 node168))))
theorem node170 : Covers ⟨⟨3840,3840,2688,1920⟩,⟨3712,3712,2944,1920⟩,⟨3904,3904,2752,1728⟩,⟨4224,3456,2688,1920⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf177 leaf178))))
theorem node171 : Covers ⟨⟨1856,1856,1472,960⟩,⟨1952,1952,1376,864⟩,⟨1984,1984,1216,960⟩,⟨2112,1728,1344,960⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node170 leaf179)))
theorem node172 : Covers ⟨⟨992,992,608,480⟩,⟨1024,1024,640,384⟩,⟨1056,864,672,480⟩,⟨928,928,736,480⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf176 node171)))))
theorem node173 : Covers ⟨⟨1888,1888,1312,1056⟩,⟨1856,1856,1472,960⟩,⟨1984,1984,1216,960⟩,⟨2112,1728,1344,960⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf180 leaf181))))
theorem node174 : Covers ⟨⟨960,960,576,576⟩,⟨992,992,608,480⟩,⟨1056,864,672,480⟩,⟨928,928,736,480⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node173 leaf182)))
theorem node175 : Covers ⟨⟨480,480,288,288⟩,⟨528,432,336,240⟩,⟨464,464,368,240⟩,⟨512,512,320,192⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node172 node174)))
theorem node176 : Covers ⟨⟨240,240,144,144⟩,⟨232,232,184,120⟩,⟨256,256,160,96⟩,⟨288,192,192,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node169 node175)))
theorem node177 : Covers ⟨⟨112,112,112,48⟩,⟨128,128,80,48⟩,⟨120,120,72,72⟩,⟨144,96,96,48⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node160 node176)))
theorem node178 : Covers ⟨⟨60,60,36,36⟩,⟨72,72,24,24⟩,⟨56,56,56,24⟩,⟨72,48,48,24⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node104 node177))))
theorem node179 : Covers ⟨⟨1856,1856,1472,960⟩,⟨1888,1888,1312,1056⟩,⟨1920,1728,1344,1152⟩,⟨2112,1728,1344,960⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf184 leaf185)))
theorem node180 : Covers ⟨⟨960,864,672,576⟩,⟨960,960,576,576⟩,⟨1056,864,672,480⟩,⟨928,928,736,480⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf183 node179)))))
theorem node181 : Covers ⟨⟨1888,1696,1504,1056⟩,⟨1856,1856,1472,960⟩,⟨1920,1728,1344,1152⟩,⟨2112,1728,1344,960⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf186 leaf187))))
theorem node182 : Covers ⟨⟨960,768,768,576⟩,⟨960,864,672,576⟩,⟨1056,864,672,480⟩,⟨928,928,736,480⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node181 leaf188)))
theorem node183 : Covers ⟨⟨528,432,336,240⟩,⟨480,480,288,288⟩,⟨464,464,368,240⟩,⟨480,384,384,288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node180 node182)))))
theorem node184 : Covers ⟨⟨1040,848,752,432⟩,⟨1152,768,768,384⟩,⟨1056,864,672,480⟩,⟨960,768,768,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf189 leaf190)))))
theorem node185 : Covers ⟨⟨7552,6784,6016,4224⟩,⟨8000,6848,5696,4032⟩,⟨7936,7168,5632,3840⟩,⟨8320,6784,6016,3456⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf192 leaf193)))
theorem node186 : Covers ⟨⟨3968,3584,2816,1920⟩,⟨4224,3456,2688,1920⟩,⟨3776,3392,3008,2112⟩,⟨4160,3392,3008,1728⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf191 node185))))
theorem node187 : Covers ⟨⟨7872,7104,5952,3648⟩,⟨8320,6784,6016,3456⟩,⟨7936,7168,5632,3840⟩,⟨7552,6784,6016,4224⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf194 leaf195)))))
theorem node188 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨3968,3584,2816,1920⟩,⟨3776,3392,3008,2112⟩,⟨4160,3392,3008,1728⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node187 leaf196)))
theorem node189 : Covers ⟨⟨1888,1696,1504,1056⟩,⟨1856,1856,1472,960⟩,⟨2080,1696,1504,864⟩,⟨2112,1728,1344,960⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node186 node188))))
theorem node190 : Covers ⟨⟨7552,6784,6016,4224⟩,⟨8000,6848,5696,4032⟩,⟨8064,6528,5760,4224⟩,⟨8320,6784,6016,3456⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf198 leaf199)))
theorem node191 : Covers ⟨⟨4032,3264,2880,2112⟩,⟨4224,3456,2688,1920⟩,⟨3776,3392,3008,2112⟩,⟨4160,3392,3008,1728⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf197 node190))))
theorem node192 : Covers ⟨⟨8000,6464,6080,4032⟩,⟨8320,6784,6016,3456⟩,⟨8064,6528,5760,4224⟩,⟨7552,6784,6016,4224⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf200 leaf201)))))
theorem node193 : Covers ⟨⟨3840,3072,3072,2304⟩,⟨4032,3264,2880,2112⟩,⟨3776,3392,3008,2112⟩,⟨4160,3392,3008,1728⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node192 leaf202)))
theorem node194 : Covers ⟨⟨1920,1536,1536,1152⟩,⟨1888,1696,1504,1056⟩,⟨2080,1696,1504,864⟩,⟨2112,1728,1344,960⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node191 node193)))
theorem node195 : Covers ⟨⟨928,928,736,480⟩,⟨1040,848,752,432⟩,⟨1056,864,672,480⟩,⟨960,768,768,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node189 node194))))
theorem node196 : Covers ⟨⟨576,384,384,192⟩,⟨528,432,336,240⟩,⟨464,464,368,240⟩,⟨480,384,384,288⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node184 node195)))
theorem node197 : Covers ⟨⟨232,232,184,120⟩,⟨240,240,144,144⟩,⟨240,192,192,144⟩,⟨288,192,192,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node183 node196)))))
theorem node198 : Covers ⟨⟨7680,6912,6144,3840⟩,⟨7424,7424,5888,3840⟩,⟨7808,7040,6272,3456⟩,⟨8320,6784,6016,3456⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf203 leaf204)))))
theorem node199 : Covers ⟨⟨3904,3520,3136,1728⟩,⟨3712,3712,2944,1920⟩,⟨3968,3200,3200,1920⟩,⟨4160,3392,3008,1728⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node198 leaf205))))
theorem node200 : Covers ⟨⟨1984,1600,1600,960⟩,⟨2048,1664,1664,768⟩,⟨2080,1696,1504,864⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node199 leaf206))))
theorem node201 : Covers ⟨⟨16640,13568,12032,6912⟩,⟨15744,14208,11904,7296⟩,⟨15360,13824,12288,7680⟩,⟨15104,13568,12032,8448⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf208 leaf209))))
theorem node202 : Covers ⟨⟨7680,6912,6144,3840⟩,⟨7424,7424,5888,3840⟩,⟨7552,6784,6016,4224⟩,⟨8320,6784,6016,3456⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf207 node201)))))
theorem node203 : Covers ⟨⟨7936,6400,6400,3840⟩,⟨7680,6912,6144,3840⟩,⟨7552,6784,6016,4224⟩,⟨8320,6784,6016,3456⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf210 leaf211)))))
theorem node204 : Covers ⟨⟨3776,3392,3008,2112⟩,⟨3712,3712,2944,1920⟩,⟨3968,3200,3200,1920⟩,⟨4160,3392,3008,1728⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node202 node203))))
theorem node205 : Covers ⟨⟨8000,6464,6080,4032⟩,⟨8320,6784,6016,3456⟩,⟨7552,6784,6016,4224⟩,⟨7936,6400,6400,3840⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf212 leaf213)))
theorem node206 : Covers ⟨⟨3840,3072,3072,2304⟩,⟨3776,3392,3008,2112⟩,⟨3968,3200,3200,1920⟩,⟨4160,3392,3008,1728⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node205 leaf214)))
theorem node207 : Covers ⟨⟨1920,1536,1536,1152⟩,⟨1984,1600,1600,960⟩,⟨2080,1696,1504,864⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node204 node206)))
theorem node208 : Covers ⟨⟨1040,848,752,432⟩,⟨928,928,736,480⟩,⟨1024,832,832,384⟩,⟨960,768,768,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node200 node207))))))
theorem node209 : Covers ⟨⟨1920,1536,1536,1152⟩,⟨2112,1536,1536,960⟩,⟨2080,1696,1504,864⟩,⟨2048,1664,1664,768⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf216 leaf217)))
theorem node210 : Covers ⟨⟨1152,768,768,384⟩,⟨1040,848,752,432⟩,⟨1024,832,832,384⟩,⟨960,768,768,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf215 node209))))
theorem node211 : Covers ⟨⟨512,416,416,192⟩,⟨576,384,384,192⟩,⟨464,464,368,240⟩,⟨480,384,384,288⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ node208 node210)))
theorem node212 : Covers ⟨⟨31232,28160,25088,13824⟩,⟨30464,28928,24320,14592⟩,⟨29440,29440,24832,14592⟩,⟨29696,28160,25088,15360⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf219 leaf220)))
theorem node213 : Covers ⟨⟨14720,14720,12416,7296⟩,⟨14848,14848,11776,7680⟩,⟨14848,14080,12544,7680⟩,⟨15616,14080,12544,6912⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf218 node212)))))
theorem node214 : Covers ⟨⟨30208,28672,25600,13824⟩,⟨31232,28160,25088,13824⟩,⟨29440,29440,24832,14592⟩,⟨29696,28160,25088,15360⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf221 leaf222)))
theorem node215 : Covers ⟨⟨14592,14592,13056,6912⟩,⟨14720,14720,12416,7296⟩,⟨14848,14080,12544,7680⟩,⟨15616,14080,12544,6912⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node214 leaf223)))
theorem node216 : Covers ⟨⟨7424,7040,6272,3840⟩,⟨7424,7424,5888,3840⟩,⟨7808,7040,6272,3456⟩,⟨7296,7296,6528,3456⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node213 node215)))))
theorem node217 : Covers ⟨⟨14720,13952,13184,7296⟩,⟨14592,14592,13056,6912⟩,⟨14848,14080,12544,7680⟩,⟨15616,14080,12544,6912⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf224 leaf225))))
theorem node218 : Covers ⟨⟨7424,6656,6656,3840⟩,⟨7424,7040,6272,3840⟩,⟨7808,7040,6272,3456⟩,⟨7296,7296,6528,3456⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node217 leaf226)))
theorem node219 : Covers ⟨⟨3904,3520,3136,1728⟩,⟨3712,3712,2944,1920⟩,⟨3648,3648,3264,1728⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node216 node218)))))
theorem node220 : Covers ⟨⟨7744,6976,6592,3264⟩,⟨8192,6656,6656,3072⟩,⟨7808,7040,6272,3456⟩,⟨7424,6656,6656,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf227 leaf228)))))
theorem node221 : Covers ⟨⟨29184,29184,26112,13824⟩,⟨30208,28672,25600,13824⟩,⟨29440,27904,26368,14592⟩,⟨30976,27904,26368,13056⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf230 leaf231)))
theorem node222 : Covers ⟨⟨14720,13952,13184,7296⟩,⟨14592,14592,13056,6912⟩,⟨15488,13952,13184,6528⟩,⟨15616,14080,12544,6912⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf229 node221))))
theorem node223 : Covers ⟨⟨29696,26624,26624,15360⟩,⟨30464,27392,25856,14592⟩,⟨29440,27904,26368,14592⟩,⟨30976,27904,26368,13056⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf233 leaf234)))
theorem node224 : Covers ⟨⟨14848,13312,13312,7680⟩,⟨14720,13952,13184,7296⟩,⟨15488,13952,13184,6528⟩,⟨15616,14080,12544,6912⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf232 node223)))
theorem node225 : Covers ⟨⟨7296,7296,6528,3456⟩,⟨7744,6976,6592,3264⟩,⟨7808,7040,6272,3456⟩,⟨7424,6656,6656,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node222 node224))))
theorem node226 : Covers ⟨⟨4096,3328,3328,1536⟩,⟨3904,3520,3136,1728⟩,⟨3648,3648,3264,1728⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node220 node225)))
theorem node227 : Covers ⟨⟨1824,1824,1632,864⟩,⟨1856,1856,1472,960⟩,⟨1856,1664,1664,960⟩,⟨2048,1664,1664,768⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node219 node226)))))
theorem node228 : Covers ⟨⟨59392,56320,53248,27648⟩,⟨58368,58368,52224,27648⟩,⟨59904,56832,53760,26112⟩,⟨61952,55808,52736,26112⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf235 leaf236)))))
theorem node229 : Covers ⟨⟨29952,28416,26880,13056⟩,⟨29184,29184,26112,13824⟩,⟨30208,27136,27136,13824⟩,⟨30976,27904,26368,13056⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node228 leaf237))))
theorem node230 : Covers ⟨⟨15104,13568,13568,6912⟩,⟨15360,13824,13824,6144⟩,⟨15488,13952,13184,6528⟩,⟨14592,14592,13056,6912⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node229 leaf238))))
theorem node231 : Covers ⟨⟨59392,56320,53248,27648⟩,⟨58368,58368,52224,27648⟩,⟨58880,55808,52736,29184⟩,⟨61952,55808,52736,26112⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf239 leaf240)))))
theorem node232 : Covers ⟨⟨60416,54272,54272,27648⟩,⟨59392,56320,53248,27648⟩,⟨58880,55808,52736,29184⟩,⟨61952,55808,52736,26112⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf241 leaf242)))))
theorem node233 : Covers ⟨⟨29440,27904,26368,14592⟩,⟨29184,29184,26112,13824⟩,⟨30208,27136,27136,13824⟩,⟨30976,27904,26368,13056⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node231 node232))))
theorem node234 : Covers ⟨⟨60672,54528,52992,28416⟩,⟨61952,55808,52736,26112⟩,⟨58880,55808,52736,29184⟩,⟨60416,54272,54272,27648⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf243 leaf244)))
theorem node235 : Covers ⟨⟨29696,26624,26624,15360⟩,⟨29440,27904,26368,14592⟩,⟨30208,27136,27136,13824⟩,⟨30976,27904,26368,13056⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node234 leaf245)))
theorem node236 : Covers ⟨⟨14848,13312,13312,7680⟩,⟨15104,13568,13568,6912⟩,⟨15488,13952,13184,6528⟩,⟨14592,14592,13056,6912⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node233 node235)))
theorem node237 : Covers ⟨⟨7744,6976,6592,3264⟩,⟨7296,7296,6528,3456⟩,⟨7680,6912,6912,3072⟩,⟨7424,6656,6656,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node230 node236))))))
theorem node238 : Covers ⟨⟨14848,13312,13312,7680⟩,⟨15616,13312,13312,6912⟩,⟨15488,13952,13184,6528⟩,⟨15360,13824,13824,6144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf247 leaf248)))
theorem node239 : Covers ⟨⟨8192,6656,6656,3072⟩,⟨7744,6976,6592,3264⟩,⟨7680,6912,6912,3072⟩,⟨7424,6656,6656,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf246 node238))))
theorem node240 : Covers ⟨⟨3840,3456,3456,1536⟩,⟨4096,3328,3328,1536⟩,⟨3648,3648,3264,1728⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ node237 node239)))
theorem node241 : Covers ⟨⟨59648,56576,55040,25344⟩,⟨61440,55296,55296,24576⟩,⟨59904,56832,53760,26112⟩,⟨58368,55296,55296,27648⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf250 leaf251)))))
theorem node242 : Covers ⟨⟨116224,113152,110080,53760⟩,⟨115712,115712,109568,52224⟩,⟨119296,113152,110080,50688⟩,⟨119808,113664,107520,52224⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf252 leaf253))))
theorem node243 : Covers ⟨⟨57856,57856,54784,26112⟩,⟨59648,56576,55040,25344⟩,⟨59904,56832,53760,26112⟩,⟨58368,55296,55296,27648⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node242 leaf254))))
theorem node244 : Covers ⟨⟨30720,27648,27648,12288⟩,⟨29952,28416,26880,13056⟩,⟨28928,28928,27392,13056⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node241 node243)))
theorem node245 : Covers ⟨⟨14464,14464,13696,6528⟩,⟨14592,14592,13056,6912⟩,⟨14592,13824,13824,6912⟩,⟨15360,13824,13824,6144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf249 node244)))))
theorem node246 : Covers ⟨⟨61440,55296,55296,24576⟩,⟨59648,56576,55040,25344⟩,⟨59392,56320,56320,24576⟩,⟨58368,55296,55296,27648⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf256 leaf257))))
theorem node247 : Covers ⟨⟨29696,28160,28160,12288⟩,⟨30720,27648,27648,12288⟩,⟨28928,28928,27392,13056⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf255 node246)))
theorem node248 : Covers ⟨⟨114688,114688,114688,49152⟩,⟨115200,115200,112128,50688⟩,⟨115712,112640,112640,52224⟩,⟨118784,112640,112640,49152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf259 leaf260)))
theorem node249 : Covers ⟨⟨57856,56320,56320,26112⟩,⟨57344,57344,57344,24576⟩,⟨59392,56320,56320,24576⟩,⟨57856,57856,54784,26112⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf258 node248))))
theorem node250 : Covers ⟨⟨28672,28672,28672,12288⟩,⟨29696,28160,28160,12288⟩,⟨28928,28928,27392,13056⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node249 leaf261))))
theorem node251 : Covers ⟨⟨14336,14336,14336,6144⟩,⟨14464,14464,13696,6528⟩,⟨14592,13824,13824,6912⟩,⟨15360,13824,13824,6144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node247 node250)))
theorem node252 : Covers ⟨⟨7296,6912,6912,3456⟩,⟨7168,7168,7168,3072⟩,⟨7680,6912,6912,3072⟩,⟨7296,7296,6528,3456⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node245 node251))))
theorem node253 : Covers ⟨⟨120832,108544,108544,55296⟩,⟨120320,111104,108032,53760⟩,⟨116736,110592,110592,55296⟩,⟨119808,110592,110592,52224⟩⟩ := (Covers.s12 _ (Covers.split _ leaf265 leaf266))
theorem node254 : Covers ⟨⟨58368,55296,55296,27648⟩,⟨59904,55296,55296,26112⟩,⟨59904,56832,53760,26112⟩,⟨60416,54272,54272,27648⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf264 node253))))))
theorem node255 : Covers ⟨⟨30720,27648,27648,12288⟩,⟨29952,28416,26880,13056⟩,⟨30208,27136,27136,13824⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf263 node254))))
theorem node256 : Covers ⟨⟨15104,13568,13568,6912⟩,⟨15360,13824,13824,6144⟩,⟨14592,13824,13824,6912⟩,⟨14592,14592,13056,6912⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf262 node255))))
theorem node257 : Covers ⟨⟨7424,6656,6656,3840⟩,⟨7296,6912,6912,3456⟩,⟨7680,6912,6912,3072⟩,⟨7296,7296,6528,3456⟩⟩ := (Covers.s12 _ (Covers.split _ node256 leaf267))
theorem node258 : Covers ⟨⟨3584,3584,3584,1536⟩,⟨3840,3456,3456,1536⟩,⟨3648,3648,3264,1728⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node252 node257))))
theorem node259 : Covers ⟨⟨1792,1792,1792,768⟩,⟨1824,1824,1632,864⟩,⟨1856,1664,1664,960⟩,⟨2048,1664,1664,768⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node240 node258)))
theorem node260 : Covers ⟨⟨928,832,832,480⟩,⟨896,896,896,384⟩,⟨1024,832,832,384⟩,⟨928,928,736,480⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node227 node259))))
theorem node261 : Covers ⟨⟨15872,12800,12800,7680⟩,⟨15744,13440,12672,7296⟩,⟨15360,13824,12288,7680⟩,⟨14848,13312,13312,7680⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf270 leaf271)))
theorem node262 : Covers ⟨⟨7936,6400,6400,3840⟩,⟨7680,6912,6144,3840⟩,⟨7808,7040,6272,3456⟩,⟨7424,6656,6656,3840⟩⟩ := (Covers.s12 _ (Covers.split _ leaf269 node261))
theorem node263 : Covers ⟨⟨3904,3520,3136,1728⟩,⟨3712,3712,2944,1920⟩,⟨3968,3200,3200,1920⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf268 node262))))
theorem node264 : Covers ⟨⟨15872,12800,12800,7680⟩,⟨15744,13440,12672,7296⟩,⟨14848,13312,13312,7680⟩,⟨15616,13312,13312,6912⟩⟩ := (Covers.s12 _ (Covers.split _ leaf274 leaf275))
theorem node265 : Covers ⟨⟨7424,6656,6656,3840⟩,⟨7808,6656,6656,3456⟩,⟨7808,7040,6272,3456⟩,⟨7936,6400,6400,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf273 node264))))))
theorem node266 : Covers ⟨⟨4096,3328,3328,1536⟩,⟨3904,3520,3136,1728⟩,⟨3968,3200,3200,1920⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf272 node265))))
theorem node267 : Covers ⟨⟨1984,1600,1600,960⟩,⟨2048,1664,1664,768⟩,⟨1856,1664,1664,960⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node263 node266))))
theorem node268 : Covers ⟨⟨960,768,768,576⟩,⟨928,832,832,480⟩,⟨1024,832,832,384⟩,⟨928,928,736,480⟩⟩ := (Covers.s12 _ (Covers.split _ node267 leaf276))
theorem node269 : Covers ⟨⟨448,448,448,192⟩,⟨512,416,416,192⟩,⟨464,464,368,240⟩,⟨480,384,384,288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node260 node268))))
theorem node270 : Covers ⟨⟨224,224,224,96⟩,⟨232,232,184,120⟩,⟨240,192,192,144⟩,⟨288,192,192,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node211 node269)))
theorem node271 : Covers ⟨⟨120,96,96,72⟩,⟨144,96,96,48⟩,⟨120,120,72,72⟩,⟨112,112,112,48⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node197 node270))))))
theorem node272 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨3776,3776,2624,2112⟩,⟨3840,3456,2688,2304⟩,⟨3584,3584,2816,2304⟩⟩ := (Covers.s12 _ (Covers.split _ leaf278 leaf279))
theorem node273 : Covers ⟨⟨1920,1728,1344,1152⟩,⟨1920,1920,1152,1152⟩,⟨1792,1792,1408,1152⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf277 node272)))))
theorem node274 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨3776,3392,3008,2112⟩,⟨3840,3456,2688,2304⟩,⟨3584,3584,2816,2304⟩⟩ := (Covers.s12 _ (Covers.split _ leaf281 leaf282))
theorem node275 : Covers ⟨⟨1920,1536,1536,1152⟩,⟨1920,1728,1344,1152⟩,⟨1792,1792,1408,1152⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf280 node274))))
theorem node276 : Covers ⟨⟨896,896,704,576⟩,⟨960,960,576,576⟩,⟨928,928,736,480⟩,⟨960,768,768,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node273 node275)))))
theorem node277 : Covers ⟨⟨3776,3392,3008,2112⟩,⟨3840,3072,3072,2304⟩,⟨3520,3520,3136,2112⟩,⟨3584,3584,2816,2304⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf283 leaf284))))
theorem node278 : Covers ⟨⟨7424,7424,5888,3840⟩,⟨7296,7296,5760,4224⟩,⟨7552,6784,6016,4224⟩,⟨7040,7040,6272,4224⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf286 leaf287))))
theorem node279 : Covers ⟨⟨3712,3712,2944,1920⟩,⟨3776,3392,3008,2112⟩,⟨3520,3520,3136,2112⟩,⟨3584,3584,2816,2304⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf285 node278)))
theorem node280 : Covers ⟨⟨1760,1760,1568,1056⟩,⟨1856,1856,1472,960⟩,⟨1792,1792,1408,1152⟩,⟨1920,1536,1536,1152⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node277 node279))))
theorem node281 : Covers ⟨⟨7680,6144,6144,4608⟩,⟨7424,6656,5888,4608⟩,⟨7168,6400,6400,4608⟩,⟨7040,7040,6272,4224⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf289 leaf290))))
theorem node282 : Covers ⟨⟨3584,3200,3200,2304⟩,⟨3840,3072,3072,2304⟩,⟨3520,3520,3136,2112⟩,⟨3584,3584,2816,2304⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf288 node281))))
theorem node283 : Covers ⟨⟨6656,6656,6656,4608⟩,⟨6912,6912,6144,4608⟩,⟨7168,6400,6400,4608⟩,⟨7040,7040,6272,4224⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf292 leaf293)))
theorem node284 : Covers ⟨⟨3328,3328,3328,2304⟩,⟨3584,3200,3200,2304⟩,⟨3520,3520,3136,2112⟩,⟨3584,3584,2816,2304⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf291 node283)))
theorem node285 : Covers ⟨⟨1664,1664,1664,1152⟩,⟨1760,1760,1568,1056⟩,⟨1792,1792,1408,1152⟩,⟨1920,1536,1536,1152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node282 node284)))
theorem node286 : Covers ⟨⟨832,832,832,576⟩,⟨896,896,704,576⟩,⟨928,928,736,480⟩,⟨960,768,768,576⟩⟩ := (Covers.s12 _ (Covers.split _ node280 node285))
theorem node287 : Covers ⟨⟨464,464,368,240⟩,⟨480,480,288,288⟩,⟨416,416,416,288⟩,⟨480,384,384,288⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node276 node286))))
theorem node288 : Covers ⟨⟨14080,14080,12544,8448⟩,⟨14464,14464,12160,8064⟩,⟨14848,14080,12544,7680⟩,⟨15104,13568,12032,8448⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf295 leaf296)))
theorem node289 : Covers ⟨⟨7424,7040,6272,3840⟩,⟨7424,7424,5888,3840⟩,⟨7552,6784,6016,4224⟩,⟨7040,7040,6272,4224⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf294 node288)))))
theorem node290 : Covers ⟨⟨14080,14080,12544,8448⟩,⟨14464,13696,12928,8064⟩,⟨14848,14080,12544,7680⟩,⟨15104,13568,12032,8448⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf298 leaf299)))
theorem node291 : Covers ⟨⟨7424,6656,6656,3840⟩,⟨7424,7040,6272,3840⟩,⟨7552,6784,6016,4224⟩,⟨7040,7040,6272,4224⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf297 node290))))
theorem node292 : Covers ⟨⟨3776,3392,3008,2112⟩,⟨3712,3712,2944,1920⟩,⟨3520,3520,3136,2112⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node289 node291)))))
theorem node293 : Covers ⟨⟨14080,14080,12544,8448⟩,⟨14464,13696,12928,8064⟩,⟨14720,13184,12416,8832⟩,⟨15104,13568,12032,8448⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf302 leaf303)))
theorem node294 : Covers ⟨⟨7040,7040,6272,4224⟩,⟨7360,6592,6208,4416⟩,⟨7552,6784,6016,4224⟩,⟨7424,6656,6656,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf301 node293)))
theorem node295 : Covers ⟨⟨3840,3072,3072,2304⟩,⟨3776,3392,3008,2112⟩,⟨3520,3520,3136,2112⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf300 node294)))
theorem node296 : Covers ⟨⟨1760,1760,1568,1056⟩,⟨1856,1856,1472,960⟩,⟨1856,1664,1664,960⟩,⟨1920,1536,1536,1152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node292 node295)))))
theorem node297 : Covers ⟨⟨7680,6144,6144,4608⟩,⟨7360,6592,6208,4416⟩,⟨7168,6400,6400,4608⟩,⟨7424,6656,6656,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf305 leaf306))))
theorem node298 : Covers ⟨⟨3584,3200,3200,2304⟩,⟨3840,3072,3072,2304⟩,⟨3520,3520,3136,2112⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf304 node297)))
theorem node299 : Covers ⟨⟨14848,13312,13312,7680⟩,⟨14592,13056,13056,8448⟩,⟨14080,13312,13312,8448⟩,⟨14080,14080,12544,8448⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf308 leaf309)))
theorem node300 : Covers ⟨⟨7040,6656,6656,4224⟩,⟨7424,6656,6656,3840⟩,⟨7168,6400,6400,4608⟩,⟨7040,7040,6272,4224⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf307 node299)))
theorem node301 : Covers ⟨⟨13312,13312,13312,9216⟩,⟨13696,13696,12928,8832⟩,⟨14080,13312,13312,8448⟩,⟨14336,12800,12800,9216⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf311 leaf312)))
theorem node302 : Covers ⟨⟨6656,6656,6656,4608⟩,⟨7040,6656,6656,4224⟩,⟨7168,6400,6400,4608⟩,⟨7040,7040,6272,4224⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf310 node301)))
theorem node303 : Covers ⟨⟨3328,3328,3328,2304⟩,⟨3584,3200,3200,2304⟩,⟨3520,3520,3136,2112⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node300 node302)))
theorem node304 : Covers ⟨⟨1664,1664,1664,1152⟩,⟨1760,1760,1568,1056⟩,⟨1856,1664,1664,960⟩,⟨1920,1536,1536,1152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node298 node303)))
theorem node305 : Covers ⟨⟨928,832,832,480⟩,⟨960,768,768,576⟩,⟨928,928,736,480⟩,⟨832,832,832,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node296 node304))))))
theorem node306 : Covers ⟨⟨14848,13312,13312,7680⟩,⟨14848,14080,12544,7680⟩,⟨14336,14336,12800,7680⟩,⟨14592,14592,13056,6912⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf314 leaf315))))
theorem node307 : Covers ⟨⟨7168,7168,6400,3840⟩,⟨7424,7424,5888,3840⟩,⟨7296,7296,6528,3456⟩,⟨7424,6656,6656,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf313 node306)))))
theorem node308 : Covers ⟨⟨59392,53248,53248,30720⟩,⟨58368,55296,52224,30720⟩,⟨58880,55808,52736,29184⟩,⟨56832,56832,53760,29184⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf317 leaf318))))
theorem node309 : Covers ⟨⟨29440,27904,26368,14592⟩,⟨29696,26624,26624,15360⟩,⟨28416,28416,26880,14592⟩,⟨28672,28672,25600,15360⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf316 node308))))
theorem node310 : Covers ⟨⟨14208,14208,13440,7296⟩,⟨14592,14592,13056,6912⟩,⟨14336,14336,12800,7680⟩,⟨14848,13312,13312,7680⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node309 leaf319))))
theorem node311 : Covers ⟨⟨59392,53248,53248,30720⟩,⟨58368,55296,52224,30720⟩,⟨57344,54272,54272,30720⟩,⟨56832,56832,53760,29184⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf321 leaf322))))
theorem node312 : Covers ⟨⟨28672,27136,27136,15360⟩,⟨29696,26624,26624,15360⟩,⟨28416,28416,26880,14592⟩,⟨28672,28672,25600,15360⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf320 node311))))
theorem node313 : Covers ⟨⟨55296,55296,55296,30720⟩,⟨56320,56320,53248,30720⟩,⟨57344,54272,54272,30720⟩,⟨56832,56832,53760,29184⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf324 leaf325)))
theorem node314 : Covers ⟨⟨27648,27648,27648,15360⟩,⟨28672,27136,27136,15360⟩,⟨28416,28416,26880,14592⟩,⟨28672,28672,25600,15360⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf323 node313)))
theorem node315 : Covers ⟨⟨13824,13824,13824,7680⟩,⟨14208,14208,13440,7296⟩,⟨14336,14336,12800,7680⟩,⟨14848,13312,13312,7680⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node312 node314)))
theorem node316 : Covers ⟨⟨6912,6912,6912,3840⟩,⟨7168,7168,6400,3840⟩,⟨7296,7296,6528,3456⟩,⟨7424,6656,6656,3840⟩⟩ := (Covers.s12 _ (Covers.split _ node310 node315))
theorem node317 : Covers ⟨⟨3648,3648,3264,1728⟩,⟨3712,3712,2944,1920⟩,⟨3456,3456,3456,1920⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node307 node316))))
theorem node318 : Covers ⟨⟨58368,55296,55296,27648⟩,⟨58368,56832,53760,27648⟩,⟨58880,55808,52736,29184⟩,⟨56832,56832,53760,29184⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf327 leaf328))))
theorem node319 : Covers ⟨⟨29440,27904,26368,14592⟩,⟨29184,29184,26112,13824⟩,⟨28416,28416,26880,14592⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf326 node318)))))
theorem node320 : Covers ⟨⟨29696,26624,26624,15360⟩,⟨29440,27904,26368,14592⟩,⟨28416,28416,26880,14592⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf329 leaf330)))
theorem node321 : Covers ⟨⟨14208,14208,13440,7296⟩,⟨14592,14592,13056,6912⟩,⟨14592,13824,13824,6912⟩,⟨14848,13312,13312,7680⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node319 node320)))))
theorem node322 : Covers ⟨⟨117760,108544,108544,58368⟩,⟨118784,106496,106496,61440⟩,⟨116224,110080,107008,59904⟩,⟨114688,108544,108544,61440⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf332 leaf333)))))
theorem node323 : Covers ⟨⟨59392,53248,53248,30720⟩,⟨58112,55040,53504,29952⟩,⟨57344,54272,54272,30720⟩,⟨58368,55296,55296,27648⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node322 leaf334))))
theorem node324 : Covers ⟨⟨28672,27136,27136,15360⟩,⟨29696,26624,26624,15360⟩,⟨28416,28416,26880,14592⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf331 node323)))
theorem node325 : Covers ⟨⟨110592,110592,110592,61440⟩,⟨112128,112128,109056,59904⟩,⟨113664,110592,110592,58368⟩,⟨114688,108544,108544,61440⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf337 leaf338)))
theorem node326 : Covers ⟨⟨55296,55296,55296,30720⟩,⟨56832,55296,55296,29184⟩,⟨57344,54272,54272,30720⟩,⟨56832,56832,53760,29184⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf336 node325)))
theorem node327 : Covers ⟨⟨27648,27648,27648,15360⟩,⟨28672,27136,27136,15360⟩,⟨28416,28416,26880,14592⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf335 node326)))
theorem node328 : Covers ⟨⟨13824,13824,13824,7680⟩,⟨14208,14208,13440,7296⟩,⟨14592,13824,13824,6912⟩,⟨14848,13312,13312,7680⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node324 node327)))
theorem node329 : Covers ⟨⟨7296,6912,6912,3456⟩,⟨7424,6656,6656,3840⟩,⟨7296,7296,6528,3456⟩,⟨6912,6912,6912,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node321 node328))))))
theorem node330 : Covers ⟨⟨112640,112640,112640,55296⟩,⟨114176,114176,111104,53760⟩,⟨114688,114688,108544,55296⟩,⟨116736,110592,110592,55296⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf341 leaf342)))
theorem node331 : Covers ⟨⟨56320,56320,56320,27648⟩,⟨57344,57344,54272,27648⟩,⟨57856,57856,54784,26112⟩,⟨58368,55296,55296,27648⟩⟩ := (Covers.s12 _ (Covers.split _ leaf340 node330))
theorem node332 : Covers ⟨⟨28928,28928,27392,13056⟩,⟨29184,29184,26112,13824⟩,⟨28160,28160,28160,13824⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf339 node331))))
theorem node333 : Covers ⟨⟨112640,112640,112640,55296⟩,⟨114176,114176,111104,53760⟩,⟨115712,112640,112640,52224⟩,⟨116736,110592,110592,55296⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf344 leaf345)))
theorem node334 : Covers ⟨⟨57856,56320,56320,26112⟩,⟨58368,55296,55296,27648⟩,⟨57856,57856,54784,26112⟩,⟨56320,56320,56320,27648⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf343 node333))))))
theorem node335 : Covers ⟨⟨28672,28672,28672,12288⟩,⟨28928,28928,27392,13056⟩,⟨28160,28160,28160,13824⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node334 leaf346)))
theorem node336 : Covers ⟨⟨14080,14080,14080,6912⟩,⟨14336,14336,14336,6144⟩,⟨14592,13824,13824,6912⟩,⟨14592,14592,13056,6912⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node332 node335))))
theorem node337 : Covers ⟨⟨113152,113152,110080,56832⟩,⟨112640,112640,112640,55296⟩,⟨114688,114688,108544,55296⟩,⟨116736,110592,110592,55296⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf348 leaf349))))
theorem node338 : Covers ⟨⟨56320,56320,56320,27648⟩,⟨57344,57344,54272,27648⟩,⟨56832,56832,53760,29184⟩,⟨58368,55296,55296,27648⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node337 leaf350)))
theorem node339 : Covers ⟨⟨28416,28416,26880,14592⟩,⟨29184,29184,26112,13824⟩,⟨28160,28160,28160,13824⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf347 node338))))
theorem node340 : Covers ⟨⟨112640,112640,112640,55296⟩,⟨113152,113152,110080,56832⟩,⟨113664,110592,110592,58368⟩,⟨116736,110592,110592,55296⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf352 leaf353)))
theorem node341 : Covers ⟨⟨56832,55296,55296,29184⟩,⟨58368,55296,55296,27648⟩,⟨56832,56832,53760,29184⟩,⟨56320,56320,56320,27648⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf351 node340))))))
theorem node342 : Covers ⟨⟨27648,27648,27648,15360⟩,⟨28416,28416,26880,14592⟩,⟨28160,28160,28160,13824⟩,⟨29184,27648,27648,13824⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node341 leaf354)))
theorem node343 : Covers ⟨⟨13824,13824,13824,7680⟩,⟨14080,14080,14080,6912⟩,⟨14592,13824,13824,6912⟩,⟨14592,14592,13056,6912⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node339 node342)))
theorem node344 : Covers ⟨⟨7168,7168,7168,3072⟩,⟨7296,6912,6912,3456⟩,⟨7296,7296,6528,3456⟩,⟨6912,6912,6912,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node336 node343))))
theorem node345 : Covers ⟨⟨3584,3584,3584,1536⟩,⟨3648,3648,3264,1728⟩,⟨3456,3456,3456,1920⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node329 node344)))
theorem node346 : Covers ⟨⟨1728,1728,1728,960⟩,⟨1792,1792,1792,768⟩,⟨1856,1664,1664,960⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node317 node345))))
theorem node347 : Covers ⟨⟨14848,13312,13312,7680⟩,⟨14848,14080,12544,7680⟩,⟨14336,14336,12800,7680⟩,⟨14080,14080,12544,8448⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf356 leaf357))))
theorem node348 : Covers ⟨⟨7168,7168,6400,3840⟩,⟨7424,7424,5888,3840⟩,⟨7040,7040,6272,4224⟩,⟨7424,6656,6656,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf355 node347)))))
theorem node349 : Covers ⟨⟨59392,53248,53248,30720⟩,⟨58368,55296,52224,30720⟩,⟨57344,54272,54272,30720⟩,⟨55808,55808,52736,32256⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf359 leaf360))))
theorem node350 : Covers ⟨⟨28672,27136,27136,15360⟩,⟨29696,26624,26624,15360⟩,⟨27904,27904,26368,16128⟩,⟨28672,28672,25600,15360⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf358 node349))))
theorem node351 : Covers ⟨⟨13952,13952,13184,8064⟩,⟨13824,13824,13824,7680⟩,⟨14336,14336,12800,7680⟩,⟨14848,13312,13312,7680⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node350 leaf361))))
theorem node352 : Covers ⟨⟨28928,27392,25856,16128⟩,⟨29696,26624,26624,15360⟩,⟨27904,27904,26368,16128⟩,⟨28672,28672,25600,15360⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf362 leaf363))))
theorem node353 : Covers ⟨⟨14080,14080,12544,8448⟩,⟨13952,13952,13184,8064⟩,⟨14336,14336,12800,7680⟩,⟨14848,13312,13312,7680⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node352 leaf364)))
theorem node354 : Covers ⟨⟨6912,6912,6912,3840⟩,⟨7168,7168,6400,3840⟩,⟨7040,7040,6272,4224⟩,⟨7424,6656,6656,3840⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node351 node353)))
theorem node355 : Covers ⟨⟨3520,3520,3136,2112⟩,⟨3712,3712,2944,1920⟩,⟨3456,3456,3456,1920⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node348 node354))))
theorem node356 : Covers ⟨⟨29696,26624,26624,15360⟩,⟨28928,27392,25856,16128⟩,⟨27904,27904,26368,16128⟩,⟨28160,26624,26624,16896⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf366 leaf367)))
theorem node357 : Covers ⟨⟨13952,13952,13184,8064⟩,⟨14080,14080,12544,8448⟩,⟨14080,13312,13312,8448⟩,⟨14848,13312,13312,7680⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf365 node356)))))
theorem node358 : Covers ⟨⟨28672,27136,27136,15360⟩,⟨29696,26624,26624,15360⟩,⟨27904,27904,26368,16128⟩,⟨28160,26624,26624,16896⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf368 leaf369)))
theorem node359 : Covers ⟨⟨13824,13824,13824,7680⟩,⟨13952,13952,13184,8064⟩,⟨14080,13312,13312,8448⟩,⟨14848,13312,13312,7680⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node358 leaf370)))
theorem node360 : Covers ⟨⟨7040,6656,6656,4224⟩,⟨7424,6656,6656,3840⟩,⟨7040,7040,6272,4224⟩,⟨6912,6912,6912,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node357 node359))))))
theorem node361 : Covers ⟨⟨27648,27648,27648,15360⟩,⟨27904,27904,26368,16128⟩,⟨27136,27136,27136,16896⟩,⟨28160,26624,26624,16896⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf372 leaf373)))
theorem node362 : Covers ⟨⟨13568,13568,13568,8448⟩,⟨13824,13824,13824,7680⟩,⟨14080,13312,13312,8448⟩,⟨14080,14080,12544,8448⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf371 node361))))
theorem node363 : Covers ⟨⟨6656,6656,6656,4608⟩,⟨7040,6656,6656,4224⟩,⟨7040,7040,6272,4224⟩,⟨6912,6912,6912,3840⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node362 leaf374)))
theorem node364 : Covers ⟨⟨3328,3328,3328,2304⟩,⟨3520,3520,3136,2112⟩,⟨3456,3456,3456,1920⟩,⟨3712,3328,3328,1920⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node360 node363)))
theorem node365 : Covers ⟨⟨1664,1664,1664,1152⟩,⟨1728,1728,1728,960⟩,⟨1856,1664,1664,960⟩,⟨1856,1856,1472,960⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node355 node364)))
theorem node366 : Covers ⟨⟨896,896,896,384⟩,⟨928,832,832,480⟩,⟨928,928,736,480⟩,⟨832,832,832,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ node346 node365))))
theorem node367 : Covers ⟨⟨448,448,448,192⟩,⟨464,464,368,240⟩,⟨416,416,416,288⟩,⟨480,384,384,288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node305 node366)))
theorem node368 : Covers ⟨⟨208,208,208,144⟩,⟨224,224,224,96⟩,⟨240,192,192,144⟩,⟨240,240,144,144⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node287 node367))))
theorem node369 : Covers ⟨⟨7680,6144,6144,4608⟩,⟨7424,6656,5888,4608⟩,⟨7168,6400,6400,4608⟩,⟨6784,6784,6016,4992⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf377 leaf378))))
theorem node370 : Covers ⟨⟨3584,3200,3200,2304⟩,⟨3840,3072,3072,2304⟩,⟨3392,3392,3008,2496⟩,⟨3584,3584,2816,2304⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf376 node369))))
theorem node371 : Covers ⟨⟨1696,1696,1504,1248⟩,⟨1664,1664,1664,1152⟩,⟨1792,1792,1408,1152⟩,⟨1920,1536,1536,1152⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node370 leaf379))))
theorem node372 : Covers ⟨⟨832,832,832,576⟩,⟨896,896,704,576⟩,⟨864,864,672,672⟩,⟨960,768,768,576⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node371 leaf380)))
theorem node373 : Covers ⟨⟨432,432,336,336⟩,⟨480,480,288,288⟩,⟨416,416,416,288⟩,⟨480,384,384,288⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf375 node372))))
theorem node374 : Covers ⟨⟨1696,1696,1504,1248⟩,⟨1728,1728,1344,1344⟩,⟨1728,1536,1536,1344⟩,⟨1920,1536,1536,1152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf381 leaf382)))))
theorem node375 : Covers ⟨⟨1664,1664,1664,1152⟩,⟨1696,1696,1504,1248⟩,⟨1728,1536,1536,1344⟩,⟨1920,1536,1536,1152⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf383 leaf384)))
theorem node376 : Covers ⟨⟨864,768,768,672⟩,⟨960,768,768,576⟩,⟨864,864,672,672⟩,⟨832,832,832,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node374 node375))))))
theorem node377 : Covers ⟨⟨384,384,384,384⟩,⟨432,432,336,336⟩,⟨416,416,416,288⟩,⟨480,384,384,288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node376 leaf385)))
theorem node378 : Covers ⟨⟨192,192,192,192⟩,⟨208,208,208,144⟩,⟨240,192,192,144⟩,⟨240,240,144,144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node373 node377)))
theorem node379 : Covers ⟨⟨96,96,96,96⟩,⟨120,96,96,72⟩,⟨120,120,72,72⟩,⟨112,112,112,48⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node368 node378)))
theorem node380 : Covers ⟨⟨48,48,48,48⟩,⟨60,60,36,36⟩,⟨56,56,56,24⟩,⟨72,48,48,24⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node271 node379)))
theorem node381 : Covers ⟨⟨24,24,24,24⟩,⟨28,28,28,12⟩,⟨36,24,24,12⟩,⟨36,36,12,12⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node178 node380)))
theorem node382 : Covers ⟨⟨12,12,12,12⟩,⟨18,12,12,6⟩,⟨18,18,6,6⟩,⟨16,16,16,0⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node101 node381)))
theorem node383 : Covers ⟨⟨6,6,6,6⟩,⟨9,9,3,3⟩,⟨8,8,8,0⟩,⟨12,6,6,0⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node006 node382)))
theorem node384 : Covers ⟨⟨3,3,3,3⟩,⟨4,4,4,0⟩,⟨6,3,3,0⟩,⟨6,6,0,0⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node002 node383)))
theorem node385 : Covers ⟨⟨144,112,64,64⟩,⟨144,144,48,48⟩,⟨120,120,72,72⟩,⟨144,96,96,48⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf389 leaf390)))))
theorem node386 : Covers ⟨⟨240,240,144,144⟩,⟨264,200,152,152⟩,⟨288,224,128,128⟩,⟨288,192,192,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf392 leaf393)))
theorem node387 : Covers ⟨⟨144,80,80,80⟩,⟨144,112,64,64⟩,⟨120,120,72,72⟩,⟨144,96,96,48⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf391 node386)))
theorem node388 : Covers ⟨⟨60,60,36,36⟩,⟨72,72,24,24⟩,⟨72,40,40,40⟩,⟨72,48,48,24⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ node385 node387))))
theorem node389 : Covers ⟨⟨1104,784,688,496⟩,⟨1152,768,768,384⟩,⟨1056,864,672,480⟩,⟨960,768,768,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf395 leaf396)))))
theorem node390 : Covers ⟨⟨576,384,384,192⟩,⟨528,432,336,240⟩,⟨528,400,304,304⟩,⟨480,384,384,288⟩⟩ := (Covers.s12 _ (Covers.s01 _ (Covers.split _ node389 leaf397)))
theorem node391 : Covers ⟨⟨264,200,152,152⟩,⟨240,240,144,144⟩,⟨240,192,192,144⟩,⟨288,192,192,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s12 _ (Covers.split _ leaf394 node390)))))
theorem node392 : Covers ⟨⟨1104,784,688,496⟩,⟨1056,800,608,608⟩,⟨1152,704,704,512⟩,⟨960,768,768,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf398 leaf399))))))
theorem node393 : Covers ⟨⟨1920,1536,1536,1152⟩,⟨2112,1536,1536,960⟩,⟨2208,1568,1376,992⟩,⟨2304,1408,1408,1024⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf401 leaf402)))
theorem node394 : Covers ⟨⟨1152,768,768,384⟩,⟨1104,784,688,496⟩,⟨1152,704,704,512⟩,⟨960,768,768,576⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf400 node393))))
theorem node395 : Covers ⟨⟨576,352,352,256⟩,⟨576,384,384,192⟩,⟨528,400,304,304⟩,⟨480,384,384,288⟩⟩ := (Covers.s01 _ (Covers.s12 _ (Covers.split _ node392 node394)))
theorem node396 : Covers ⟨⟨960,768,768,576⟩,⟨1056,704,704,608⟩,⟨1152,704,704,512⟩,⟨1056,800,608,608⟩⟩ := (Covers.s12 _ (Covers.split _ leaf404 leaf405))
theorem node397 : Covers ⟨⟨576,320,320,320⟩,⟨576,352,352,256⟩,⟨528,400,304,304⟩,⟨480,384,384,288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf403 node396))))
theorem node398 : Covers ⟨⟨288,160,160,160⟩,⟨264,200,152,152⟩,⟨240,192,192,144⟩,⟨288,192,192,96⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node395 node397)))
theorem node399 : Covers ⟨⟨120,96,96,72⟩,⟨144,96,96,48⟩,⟨120,120,72,72⟩,⟨144,80,80,80⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ node391 node398))))))
theorem node400 : Covers ⟨⟨1152,640,640,640⟩,⟨1056,704,704,608⟩,⟨1056,800,608,608⟩,⟨960,704,704,704⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.s01 _ (Covers.split _ leaf408 leaf409))))
theorem node401 : Covers ⟨⟨576,320,320,320⟩,⟨528,400,304,304⟩,⟨480,352,352,352⟩,⟨480,384,384,288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf407 node400)))
theorem node402 : Covers ⟨⟨240,176,176,176⟩,⟨288,160,160,160⟩,⟨240,192,192,144⟩,⟨240,240,144,144⟩⟩ := (Covers.s01 _ (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf406 node401))))
theorem node403 : Covers ⟨⟨768,768,768,768⟩,⟨864,768,768,672⟩,⟨864,864,672,672⟩,⟨960,704,704,704⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf412 leaf413)))
theorem node404 : Covers ⟨⟨384,384,384,384⟩,⟨432,432,336,336⟩,⟨480,352,352,352⟩,⟨480,384,384,288⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf411 node403)))
theorem node405 : Covers ⟨⟨192,192,192,192⟩,⟨240,176,176,176⟩,⟨240,192,192,144⟩,⟨240,240,144,144⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf410 node404)))
theorem node406 : Covers ⟨⟨96,96,96,96⟩,⟨120,96,96,72⟩,⟨120,120,72,72⟩,⟨144,80,80,80⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node402 node405)))
theorem node407 : Covers ⟨⟨48,48,48,48⟩,⟨60,60,36,36⟩,⟨72,40,40,40⟩,⟨72,48,48,24⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node399 node406)))
theorem node408 : Covers ⟨⟨24,24,24,24⟩,⟨36,20,20,20⟩,⟨36,24,24,12⟩,⟨36,36,12,12⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ node388 node407)))
theorem node409 : Covers ⟨⟨12,12,12,12⟩,⟨18,12,12,6⟩,⟨18,18,6,6⟩,⟨24,8,8,8⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf388 node408)))
theorem node410 : Covers ⟨⟨6,6,6,6⟩,⟨9,9,3,3⟩,⟨12,4,4,4⟩,⟨12,6,6,0⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf387 node409)))
theorem node411 : Covers ⟨⟨3,3,3,3⟩,⟨6,2,2,2⟩,⟨6,3,3,0⟩,⟨6,6,0,0⟩⟩ := (Covers.s23 _ (Covers.s12 _ (Covers.split _ leaf386 node410)))
theorem minusOK : Covers minus := node384
theorem plusOK : Covers plus := node411

end FourShore32

/- # A mixture of feasible exact half-size colour policies -/
namespace FourShore32
open Finset
theorem indices_mem (i:Fin 4):i∈indices:=by fin_cases i <;> decide
theorem pairDir (ts:List Trial){i j:Fin 4}(ij:i< j):pair ts i j∈directions ts:=by
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_flatMap.mpr;refine ⟨i,indices_mem _,?_⟩
  apply List.mem_map.mpr;refine ⟨j,?_,rfl⟩;simp[List.mem_filter,indices_mem,ij]
theorem positiveWeight (x:Q4){ts:List Trial}(h:PhysicalRows x ts)(pos:0< size x):
     0<∑a:Fin ts.length,weight x (ts.get a):=by
  have b:=h.2 _ (show sub (denom ts) ones∈directions ts from List.mem_cons_self ..)
  rw[evSub,evDen,evOnes]at b;linarith
theorem pairedLe (x:Q4){ts:List Trial}(h:PhysicalRows x ts){i j:Fin 4}(ij:i< j):
    50*(∑a:Fin ts.length,weight x (ts.get a)*occ x (ts.get a) i*occ x (ts.get a) j)
      ≤9*∑a:Fin ts.length,weight x (ts.get a):=by
  have b:=h.2 _ (pairDir ts ij)
  have terms:ev (collect (fun t=>numer t i j) ts) x =
      2*(∑a:Fin ts.length,weight x (ts.get a)*occ x (ts.get a) i*occ x (ts.get a) j):=by
    rw[evCollect,foldEq,Finset.mul_sum];apply sum_congr rfl;intro a _
    rw[evNumer x _ (safe x ts h (ts.get_mem a)) ij.ne];unfold weight;ring
  unfold pair at b;rw[evSub,evMul,evMul,evDen,terms]at b
  norm_num only [Int.cast_ofNat] at b;linarith only[b]
theorem distinctLe (x:Q4){ts:List Trial}(h:PhysicalRows x ts){i j:Fin 4}(ij:i≠j):
    50*(∑a:Fin ts.length,weight x (ts.get a)*occ x (ts.get a) i*occ x (ts.get a) j)
      ≤9*∑a:Fin ts.length,weight x (ts.get a):=by
  obtain lt|gt:=lt_or_gt_of_ne ij
  · exact pairedLe x h lt
  · have eq:∀a:Fin ts.length,weight x (ts.get a)*occ x (ts.get a) i*occ x (ts.get a) j=
            weight x (ts.get a)*occ x (ts.get a) j*occ x (ts.get a) i:=fun a=>by ring
    simp_rw[eq];exact pairedLe x h gt
theorem menu (x:Q4)(d:0≤ x.d)(c:x.d≤ x.c)(b:x.c≤ x.b)(a:x.b≤ x.a)(half:2*x.a≤ size x):
    ∃ts,PhysicalRows x ts:=
  (sortedCone x d c b a half).elim (coversSound minusOK) (coversSound plusOK)
end FourShore32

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

/- # Averaging an edgewise certificate in an arbitrary simple graph -/
namespace FourShore32
open Finset SimpleGraph
open scoped Classical
noncomputable section
theorem indicators {V:Type}[Fintype V](G:SimpleGraph V):
    (∑u:V,∑v:V,if G.Adj u v then (1:ℚ) else 0)=2*(G.edgeSet.ncard:ℚ):=by
  classical
  have row(u:V):(∑v:V,if G.Adj u v then (1:ℚ) else 0)=(G.degree u:ℚ):=by
    rw[←Finset.sum_filter];simp only[Finset.sum_const, nsmul_eq_mul,mul_one]
    rw[←G.card_neighborFinset_eq_degree]
    have eq:univ.filter (G.Adj u)=G.neighborFinset u:=by ext v;simp
    rw[eq]
  simp_rw[row]
  have same:G.edgeSet.ncard=G.edgeFinset.card:=by rw[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
  rw[same];exact_mod_cast G.sum_degrees_eq_twice_card_edges
theorem transpose {J V:Type}[Fintype J][Fintype V](g:J→ V→ V→ℚ):
    (∑j,∑u,∑v,g j u v)=∑u,∑v,∑j,g j u v:=by
  calc _ = ∑u,∑j,∑v,g j u v:=Finset.sum_comm
       _ = _ := by apply sum_congr rfl;intro u _;exact Finset.sum_comm
theorem chooseAverage {J:Type}[Fintype J](w cost:J→ℚ)(cap:ℚ)
    (wn:∀j,0≤ w j)(wp:0<∑j,w j)(fee:(∑j,w j*cost j)≤(∑j,w j)*cap):∃j,cost j≤ cap:=by
  classical
  by_contra! h
  have pos:∃j,0< w j:=by
    by_contra! z
    have e:∀j,w j=0:=fun j=>le_antisymm (z j) (wn j)
    simp[e]at wp
  obtain ⟨j,p⟩:=pos
  have lt:(∑i,w i*cap)<∑i,w i*cost i:=sum_lt_sum (fun i _=>mul_le_mul_of_nonneg_left (le_of_lt (h i)) (wn i))
       ⟨j,mem_univ _,mul_lt_mul_of_pos_left (h j) p⟩
  rw[←sum_mul]at lt;exact (not_lt_of_ge fee) lt
theorem edgeAverage {J V:Type}[Fintype J][Fintype V](G:SimpleGraph V)(w:J→ℚ)(f:J→ V→ℚ)
    (wn:∀j,0≤ w j)(wp:0<∑j,w j)
    (edge:∀u v,G.Adj u v→50*(∑j,w j*f j u*f j v)≤9*∑j,w j):
    ∃j,50*ComplementaryShore32.E G (f j)≤9*(G.edgeSet.ncard:ℚ):=by
  classical
  let W:=∑j,w j
  have each(u v:V):50*(∑j,w j*(if G.Adj u v then f j u*f j v else 0))≤
      9*W*(if G.Adj u v then (1:ℚ) else 0):=by
    by_cases a:G.Adj u v
    · simpa only[a,if_true,mul_one,mul_assoc,W] using edge u v a
    · simp [a]
  have bound:50*(∑j,w j*ComplementaryShore32.form G (f j) (f j))≤9*W*(2*(G.edgeSet.ncard:ℚ)):=by
    calc _ = ∑u:V,∑v:V,50*(∑j,w j*(if G.Adj u v then f j u*f j v else 0)):=by
             unfold ComplementaryShore32.form
             simp_rw[Finset.mul_sum];exact transpose _
         _ ≤ ∑u:V,∑v:V,9*W*(if G.Adj u v then (1:ℚ) else 0):=by
             apply sum_le_sum;intro u _;apply sum_le_sum;intro v _;exact each u v
         _ = _ :=by rw[←indicators G];simp_rw[Finset.mul_sum]
  apply chooseAverage w _ _ wn wp
  have eq:(∑i,w i*(50*ComplementaryShore32.E G (f i)))=
           25*(∑i,w i*ComplementaryShore32.form G (f i) (f i)):=by
     rw[Finset.mul_sum];apply sum_congr rfl;intro i _;unfold ComplementaryShore32.E;ring
  rw[eq];dsimp only [W]at bound;linarith
end
end FourShore32

/- # Sorting the four fibres of a genuine finite colouring -/
namespace FourShore32
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V:Type}[Fintype V]
private def cell (c:V→ Fin 4)(i:Fin 4):Finset V:=univ.filter (c ·=i)
private def capacity(c:V→ Fin 4):Q4:=Quad.mk4 (fun i=>(cell c i).card)
theorem atCap (c:V→ Fin 4)(i:Fin 4):(capacity c).at4 i=((cell c i).card:ℚ):=mkGet _ _
theorem sumCells (c:V→ Fin 4)(g:Fin 4→ℚ):
    (∑v:V,g (c v))=∑i:Fin 4,(capacity c).at4 i*g i:=by
  classical
  calc _ = ∑v:V,∑i:Fin 4,if c v=i then g i else 0:=by simp
       _ = ∑i:Fin 4,∑v:V,if c v=i then g i else 0:=Finset.sum_comm
       _ = _ :=by apply sum_congr rfl;intro i _;rw[←sum_filter,atCap];simp[cell,nsmul_eq_mul]
theorem capSize (c:V→ Fin 4):size (capacity c)=(Fintype.card V:ℚ):=by
  have s:=sumCells c (fun _=>1)
  change (capacity c).at4 0+(capacity c).at4 1+(capacity c).at4 2+(capacity c).at4 3=_
  simpa only[Finset.sum_const,card_univ,nsmul_eq_mul,mul_one,Fin.sum_univ_four] using s.symm
theorem sorting (f:V→ Fin 4):∃c:V→ Fin 4,(∀u v,f u≠f v→ c u≠c v) ∧
    ∀(i j:Fin 4),i≤ j→(cell c j).card≤(cell c i).card:=by
  classical
  let key:Fin 4→ℕᵒᵈ:=fun i=>OrderDual.toDual (cell f i).card
  let p:=Tuple.sort key
  let c:V→ Fin 4:=fun v=>p.symm (f v)
  have hc(i:Fin 4):cell c i=cell f (p i):=by ext v;simp[cell,c,Equiv.symm_apply_eq]
  refine ⟨c,fun u v h e=>h (p.symm.injective e),?_⟩
  intro i j ij;rw[hc,hc];exact Tuple.monotone_sort key ij
end
end FourShore32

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

/- # A four-colourable graph has a floor-half spanning at most 9m/50 edges
All a priori capacities and missing interclass edges are allowed. The
414 geometric leaves were checked in Lean's kernel on integer rays. -/
namespace FourShore32
open Finset SimpleGraph
open scoped Classical
noncomputable section
theorem four {V:Type}[Fintype V](G:SimpleGraph V)(col:G.Colorable 4):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧
      50*(G.induce (S:Set V)).edgeSet.ncard≤9*G.edgeSet.ncard:=by
  classical
  obtain ⟨col⟩:=col
  obtain ⟨c,injective,sorted⟩:=sorting (fun v=>col v)
  have legal {u v}(e:G.Adj u v):c u≠c v:=injective u v (col.valid e)
  by_cases large:Fintype.card V/2≤(cell c 0).card
  · have st:∀u∈cell c 0,∀v∈cell c 0,¬G.Adj u v:=by
      intro u hu v hv e
      have u0:c u=0:=(mem_filter.mp hu).2;have v0:c v=0:=(mem_filter.mp hv).2
      exact legal e (u0.trans v0.symm)
    obtain ⟨S,cs,ce⟩:=ComplementaryShore32.largeShore G _ st large
    exact ⟨S,cs,by rw[ce];simp⟩
  let x:=capacity c
  have coord(i:Fin 4):x.at4 i=((cell c i).card:ℚ):=atCap c i
  have dec(i j:Fin 4)(ij:i≤ j):x.at4 j≤ x.at4 i:=by rw[coord,coord];exact_mod_cast sorted i j ij
  have nn(i:Fin 4):0≤ x.at4 i:=by rw[coord];exact Nat.cast_nonneg _
  have half:2*x.a≤ size x:=by
    change 2*x.at4 0≤ size (capacity c);rw[coord,capSize]
    exact_mod_cast (show 2*(cell c 0).card≤ Fintype.card V by omega)
  obtain ⟨ts,rows⟩:=menu x (nn 3) (dec 2 3 (by decide)) (dec 1 2 (by decide)) (dec 0 1 (by decide)) half
  have pos:0< size x:=by
    change 0< size (capacity c);rw[capSize];exact_mod_cast (show 0< Fintype.card V by omega)
  let T:=Fin ts.length
  let w:T→ℚ:=fun a=>weight x (ts.get a)
  let f:T→ V→ℚ:=fun a v=>occ x (ts.get a) (c v)
  have wn(a:T):0≤ w a:=mul_nonneg (Nat.cast_nonneg _) (nn _)
  have e(u v:V)(ed:G.Adj u v):50*(∑a:T,w a*f a u*f a v)≤9*∑a:T,w a:=distinctLe x rows (legal ed)
  obtain ⟨a,fee⟩:=edgeAverage G w f wn (positiveWeight x rows pos) e
  have saf:=safe x ts rows (ts.get_mem a)
  have total:ComplementaryShore32.total (f a)=(Fintype.card V:ℚ)/2:=by
    unfold ComplementaryShore32.total
    change (∑v:V,occ x (ts.get a) (c v))=_
    rw[sumCells c];change (∑i:Fin 4,x.at4 i*occ x (ts.get a) i)=_
    rw[occHalf x _ saf,capSize]
  have hfc:((Fintype.card V/2:ℕ):ℚ)≤ ComplementaryShore32.total (f a):=by
    rw[total];apply (le_div_iff₀ (by norm_num)).mpr;exact_mod_cast Nat.div_mul_le_self (Fintype.card V) 2
  obtain ⟨S,sc,es⟩:=ComplementaryShore32.roundAtMost G (f a) (fun v=>occBox x _ saf _) _ hfc
  exact ⟨S,sc,by exact_mod_cast (show 50*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤9*(G.edgeSet.ncard:ℚ) by linarith only[fee,es])⟩
theorem sparse {V:Type}[Fintype V](G:SimpleGraph V)(col:G.Colorable 4)(cap:9*G.edgeSet.ncard≤(Fintype.card V)^2):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  obtain ⟨S,h,e⟩:=four G col;exact ⟨S,h,e.trans cap⟩
end
end FourShore32

/- # Edge-stable four-colour bound
A spanning four-colourable subgraph obtained by removing b edges gives
an actual floor-half satisfying 50 e(S) ≤ 9m+41b for the original graph.
The within-set loss lemma follows the merged Petersen edit transfer. -/
namespace FourShore32
open Finset SimpleGraph
open scoped Classical
noncomputable section
lemma induceLe {V:Type}[Fintype V](G:SimpleGraph V)(S:Finset V):(G.induce (S:Set V)).edgeSet.ncard≤ G.edgeSet.ncard:=by
 classical
 have e:=SeparatorRound32.two_mul_induce G S
 have q:(∑v∈S,(S.filter (G.Adj v)).card)≤∑v∈S,G.degree v:=by
  apply sum_le_sum;intro v hv
  rw[←SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card;intro w hw
  exact (SimpleGraph.mem_neighborFinset G v w).mpr (mem_filter.mp hw).2
 have r:(∑v∈S,G.degree v)≤∑v:V,G.degree v:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
 have z:=G.sum_degrees_eq_twice_card_edges
 have eq:G.edgeSet.ncard=G.edgeFinset.card:=by rw[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
 omega
lemma inducedDiff {V:Type}[Fintype V](G H:SimpleGraph V)(S:Finset V):
 (G.induce (S:Set V)).edgeSet.ncard≤(H.induce (S:Set V)).edgeSet.ncard+((G\H).induce (S:Set V)).edgeSet.ncard:=by
 have e:(G\H).induce (S:Set V)=(G.induce (S:Set V))\(H.induce (S:Set V)):=by ext;rfl
 rw[e,SimpleGraph.edgeSet_sdiff,add_comm]
 exact Set.ncard_le_ncard_sdiff_add_ncard _ _


theorem edited {V:Type}[Fintype V](G H:SimpleGraph V)(sub:H≤ G)(col:H.Colorable 4):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧
        50*(G.induce (S:Set V)).edgeSet.ncard≤9*G.edgeSet.ncard+41*(G\H).edgeSet.ncard:=by
  obtain ⟨S,cs,ce⟩:=four H col
  have d:=inducedDiff G H S
  have upper:=induceLe (G\H) S
  have m:(G\H).edgeSet.ncard+H.edgeSet.ncard=G.edgeSet.ncard:=by
    rw[SimpleGraph.edgeSet_sdiff];exact Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono sub)
  exact ⟨S,cs,by omega⟩
end
end FourShore32

/- # Reduction using the four-colour certificate -/
open Finset SimpleGraph
open scoped Classical
private def Sparse {V:Type}[Fintype V](G:SimpleGraph V):Prop:=∃S:Set V,
 2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
private def NearFour {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∃H:SimpleGraph V,H≤ G ∧ H.Colorable 4 ∧
 9*G.edgeSet.ncard+41*(G\H).edgeSet.ncard≤(Fintype.card V)^2
private theorem finish {V:Type}[Fintype V](G:SimpleGraph V)(S:Finset V)
 (c:S.card=Fintype.card V/2)(e:50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2):Sparse G:=by
  refine ⟨S,?_,e⟩;rw[Set.ncard_coe_finset,c];omega
/-- The remaining four-colourable case has more than n²/9 edges. -/
def H1 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 → G.Colorable 4 →
 (Fintype.card V)^2<9*G.edgeSet.ncard → Sparse G
/-- Higher chromatic number, and no sufficiently close spanning four-colourable model. -/
def H2 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 → ¬G.Colorable 4 →
 ¬NearFour G → Sparse G
theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
  intro four higher V inst G bad tri
  classical
  suffices s:Sparse G by obtain ⟨S,c,e⟩:=s;exact (not_lt_of_ge e) (bad S c)
  by_cases col:G.Colorable 4
  · by_cases cap:9*G.edgeSet.ncard≤(Fintype.card V)^2
    · obtain ⟨S,c,e⟩:=FourShore32.sparse G col cap;exact finish G S c e
    · exact four V G tri col (lt_of_not_ge cap)
  · by_cases near:NearFour G
    · obtain ⟨H,sub,col,fee⟩:=near
      obtain ⟨S,c,e⟩:=FourShore32.edited G H sub col;exact finish G S c (e.trans fee)
    · exact higher V G tri col near

end OMA.R_Erdos128_erdos_128_R40
