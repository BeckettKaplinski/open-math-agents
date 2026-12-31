import FormalConjectures.ErdosProblems.«128»
import Mathlib.Data.List.Infix
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Clique
/-!
# An edge-edit stable sparse half via balanced tree decompositions

Every triangle-free graph with a tree decomposition whose bags have order at
most n/5 has a floor-half avoiding a centroid bag and spanning at most
(2 floor(n/2))²/50 edges. The centroid and balanced complementary partition
are constructed from the tree; no balanced bag is assumed. The rooted
decomposition is encoded by finite prefix paths, a top bag and a connected
set of bags for each vertex, and ordinary edge coverage.

There is an actual edge-edit radius: if all bags have size at most n/6,
G can have up to 7n²/3600 edges not covered by the decomposition; arbitrary
missing edges cost nothing. More generally, suppose deleting at most n/6
vertices leaves a partition into pieces of order at most n/2 with C crossing
edges. An actual floor-half wholly on the retained shore has at most
13(2 floor(n/2))²/720 + C edges. This additive statement does not require
a tree decomposition. The proof uses the rational triangle-free local
density profile at 3/5 on the pieces, a sharp sum-of-squares bound under
the piece cap, and exact floor rounding. The one-fifth unedited bag
conclusion uses the full interval and the weighted centroid construction.

Credit: @damred for the independently formalized separator, centroid,
positive edit radius, and applications. The local-density ingredient is
Michael Krivelevich, On the edge distribution in triangle-free graphs
(1995), Theorem 4, with the classical Erdos-Faudree-Rousseau-Schelp
independent set argument. The finite rounding follows the already merged
@bigdegenenergy and @damred sparse-seed/pentagon-edit work. Every helper
is proved locally, with no pending imports. H1/H2 are residuals, not an
unrestricted solution. No claim of novelty for the centroid or the
published local density profile.
-/

namespace OMA.R_Erdos128_erdos_128_R38

namespace SeparatorTreeCentroid32
open Finset
open scoped Classical
noncomputable section
private abbrev Path := List ℕ
/-- Rooted bag subtrees encoded as ordinary prefix paths. Each vertex occurs
in one connected subtree, with its unique shallowest bag given by home. -/
private structure Model (V:Type) where
  home : V → Path
  bag : Path → Finset V
  own : ∀u, u ∈ bag (home u)
  top : ∀ u z, u ∈ bag z → home u <+: z
  interval : ∀ u c z, u ∈ bag z → home u <+: c → c <+: z → u ∈ bag c
variable {V:Type} [Fintype V]
private def load (home:V → Path)(c:Path) : Finset V := univ.filter (fun u => c <+: home u)
/-- Choose a deepest prefix containing a strict majority of homes; no
uniformity among child subtrees, degree bound, or bag size assumed. -/
theorem centroid (home:V → Path) :
    ∃ c:Path,Fintype.card V ≤ 2*(load home c).card ∧
       ∀ x:Path,c.length < x.length → 2*(load home x).card ≤ Fintype.card V := by
  classical
  by_cases z:Fintype.card V=0
  · refine ⟨[],by omega,?_⟩
    intro x _
    have h:=card_le_univ (load home x);omega
  let nodes : Finset Path := univ.biUnion (fun u:V => (home u).inits.toFinset)
  have covers (c:Path)(p:0<(load home c).card) : c∈nodes := by
    obtain ⟨u,hu⟩:=card_pos.mp p
    have hu':c <+: home u:=(mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨u,mem_univ _,List.mem_toFinset.mpr ((List.mem_inits _ _).mpr hu')⟩
  let heavy := nodes.filter (fun c => Fintype.card V < 2*(load home c).card)
  have rr:load home []=univ:=by ext;simp[load]
  have hroot:([]:Path)∈heavy:=by
    apply mem_filter.mpr
    constructor
    · apply covers;rw[rr,card_univ];omega
    · rw[rr,card_univ];omega
  obtain ⟨c,hc,maxc⟩:=exists_max_image heavy List.length ⟨[],hroot⟩
  refine ⟨c,(mem_filter.mp hc).2.le,?_⟩
  intro x hx
  by_contra! h
  have hp:0<(load home x).card:=by omega
  have mx:=maxc x (mem_filter.mpr ⟨covers x hp,h⟩);omega
private def branch (c z:Path):Option Path :=
  if c <+: z then some (z.take (c.length+1)) else none
lemma between {a b z:Path} (aa:a <+: z)(bb:b <+: z)(le:a.length ≤ b.length):a <+: b:=by
  have g:=List.take_prefix_take_left (l:=z) le
  rwa [← List.prefix_iff_eq_take.mp aa,← List.prefix_iff_eq_take.mp bb]at g
omit [Fintype V] in
lemma branch_eq (T:Model V)(u:V)(c z:Path)(no:u∉T.bag c)(ins:u∈T.bag z):
    branch c (T.home u)=branch c z:=by
  have hz:=T.top u z ins
  by_cases cz:c <+: z
  · have less:c.length < (T.home u).length:=by
      by_contra! le
      exact no (T.interval u c z ins (between hz cz le) cz)
    have ch:=between cz hz less.le
    simp only[branch,if_pos cz,if_pos ch,Option.some.injEq]
    obtain ⟨tail,et⟩:=hz
    rw[←et,List.take_append_of_le_length (by omega)]
  · have nh:¬ c <+: T.home u:=fun h=>cz (h.trans hz)
    simp only[branch,if_neg nh,if_neg cz]
private def labels (home:V→ Path)(c:Path):Finset (Option Path):=univ.image (fun u=>branch c (home u))
private def painter (T:Model V)(c:Path)(U:Finset V)(u:U):↥(labels T.home c):=
  ⟨branch c (T.home u),mem_image.mpr ⟨u,mem_univ _,rfl⟩⟩
theorem pieces (T:Model V) [DecidableEq V] :
    ∃c:Path,let U:Finset V:=(T.bag c)ᶜ
       (∀u v:U,(∃z:Path,u.1∈T.bag z ∧ v.1∈T.bag z)→ painter T c U u=painter T c U v) ∧
       (∀ h:↥(labels T.home c),
         2*(univ.filter (fun u:U=>painter T c U u=h)).card≤ Fintype.card V) := by
  classical
  obtain ⟨c,main,child⟩:=centroid T.home
  refine ⟨c,?_⟩
  let U:Finset V:=(T.bag c)ᶜ
  change (∀u v:U,_→_) ∧ _
  have no(u:U):u.1∉T.bag c:=mem_compl.mp u.2
  constructor
  · intro u v z;obtain ⟨z,h,j⟩:=z
    apply Subtype.ext;exact (branch_eq T u c z (no u) h).trans (branch_eq T v c z (no v) j).symm
  · intro h
    let B:=univ.filter (fun u:U=>painter T c U u=h)
    have eq (u:U)(hu:u∈B):branch c (T.home u)=h.1:=congrArg Subtype.val (mem_filter.mp hu).2
    have card (F:Finset V)(inc:∀u∈B,u.1∈F):B.card≤ F.card:=by
      have g:B.image Subtype.val⊆F:=by intro x hx;obtain ⟨u,hu,rfl⟩:=mem_image.mp hx;exact inc u hu
      have z:=card_le_card g;rwa[card_image_of_injective B Subtype.val_injective]at z
    change 2*B.card≤ Fintype.card V
    rcases hh:h.1 with _|x
    · have a:=card (load T.home c)ᶜ (by
        intro u hu;apply mem_compl.mpr;intro hud
        have pref: c <+: T.home u:=(mem_filter.mp hud).2
        have e:branch c (T.home u)=none:=(eq u hu).trans hh
        simp[branch,pref]at e)
      have dd:=card_add_card_compl (load T.home c);omega
    · by_cases emp:B.Nonempty
      · obtain ⟨u,hu⟩:=emp
        have facts (v:U)(hv:v∈B):c <+: T.home v ∧ (T.home v).take (c.length+1)=x:=by
          have t:branch c (T.home v)=some x:=(eq v hv).trans hh
          unfold branch at t;split at t
          next a=>exact ⟨a,Option.some.inj t⟩
          next=>contradiction
        obtain ⟨cv,ex⟩:=facts u hu
        have less:c.length < (T.home u).length:=by
          have le:=cv.length_le
          by_contra! w
          have e:=cv.eq_of_length (by omega)
          exact no u (e.symm ▸ T.own u)
        have xl:x.length=c.length+1:=by rw[←ex,List.length_take];omega
        have a:=card (load T.home x) (by
          intro v hv;obtain ⟨_,e⟩:=facts v hv
          exact mem_filter.mpr ⟨mem_univ _,e ▸ List.take_prefix _ _⟩)
        have w:=child x (by omega);omega
      · have :B=∅:=not_nonempty_iff_eq_empty.mp emp;simp[this]
end
end SeparatorTreeCentroid32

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

/- Finite rational adjacency forms for local density. All energies in this
file count each undirected edge once. -/
namespace KriveForm32
open Finset ShoreForm31
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private structure TF (V:Type) where
  adj : V→ V→ Prop
  sy : ∀i j, adj i j ↔ adj j i
  tri : ∀i j k, adj i j → adj i k → ¬adj j k
private abbrev M (f:W V):ℚ:=massU f
private def deg (A:TF V) (f:W V) (i:V):ℚ:=∑j,if A.adj i j then f j else 0
private def e (A:TF V) (f:W V):ℚ:=F A.adj f f / 2
private def Nn (f:W V):Prop:=∀i,0≤ f i
private def Box (w f:W V):Prop:=∀i,0≤ f i ∧ f i≤ w i
private def Stable (A:TF V)(f:W V):Prop:=∀i j,A.adj i j → f i=0 ∨ f j=0
private def Trial (A:TF V)(w:W V)(a b:ℚ):Prop:=∃f,Box w f ∧ M f=a ∧ e A f≤ b
private def supp (f:W V):Finset V:=univ.filter (fun i=>0< f i)
omit [Fintype V] in
lemma irr (A:TF V)(i:V):¬ A.adj i i:=fun h=>A.tri i i i h h h
lemma mAdd (f g:W V):M (f+g)=M f+M g:=Finset.sum_add_distrib
lemma mSub (f g:W V):M (f-g)=M f-M g:=Finset.sum_sub_distrib f g
lemma mSc (s:ℚ)(f:W V): M (fun i=>s*f i)=s*M f:=by unfold M massU;rw[Finset.mul_sum]
lemma mNn {f:W V}(nn:Nn f):0≤ M f:=sum_nonneg fun i _=>nn i
lemma mLe {f g:W V}(z:∀i,f i≤ g i):M f≤ M g:=sum_le_sum fun i _=>z i
lemma degAdd(A:TF V)(f g:W V)(i:V):deg A (f+g) i=deg A f i+deg A g i:=by
  unfold deg;rw[←sum_add_distrib];apply sum_congr rfl;intro j _;by_cases h:A.adj i j <;> simp[h]
lemma degSc(A:TF V)(s:ℚ)(f:W V)(i:V):deg A (fun j=>s*f j) i=s*deg A f i:=by
  unfold deg;rw[mul_sum];apply sum_congr rfl;intro j _;by_cases h:A.adj i j <;> simp[h]
lemma dNn(A:TF V){f:W V}(nn:Nn f)(i:V):0≤ deg A f i:=by
  unfold deg;apply sum_nonneg;intro j _;split <;> simp_all[Nn]
lemma dLe(A:TF V){f g:W V}(z:∀j,f j≤ g j)(i:V):deg A f i≤ deg A g i:=by
  unfold deg;apply sum_le_sum;intro j _;by_cases h:A.adj i j <;> simp[h,z]
lemma row (A:TF V)(f g:W V):F A.adj f g=∑i,f i*deg A g i:=by
  unfold F deg;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;by_cases h:A.adj i j <;> simp[h]
lemma crossBound (A:TF V){f g:W V}(fn:Nn f){z:ℚ}(bound:∀i,deg A g i≤ z):F A.adj f g≤ M f*z:=by
  rw[row];unfold M massU;rw[sum_mul];exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (bound i) (fn i)
lemma zeroE (A:TF V){f:W V}(st:Stable A f):e A f=0:=by
  unfold e;have Z:F A.adj f f=0:=by
    unfold F;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _;by_cases h:A.adj i j
    · rcases st i j h with t|t <;> simp[h,t]
    · simp[h]
  rw[Z];norm_num
lemma eAdd (A:TF V)(f g:W V):e A (f+g)=e A f+e A g+F A.adj f g:=by
  unfold e;change F A.adj (fun i=>f i+g i) (fun i=>f i+g i)/2=_
  rw[leftAdd,rightAdd A.adj A.sy,rightAdd A.adj A.sy,flip A.adj A.sy g f];ring
lemma eSc (A:TF V)(t:ℚ)(f:W V):e A (fun i=>t*f i)=t^2*e A f:=by
  unfold e;rw[leftScale,rightScale A.adj A.sy];ring
lemma eMixed (A:TF V)(f g:W V)(t:ℚ):e A (f+(fun i=>t*g i))=e A f+t^2*e A g+t*F A.adj f g:=by
  rw[eAdd,eSc,rightScale A.adj A.sy]
lemma crossLeftAdd (A:TF V)(f g h:W V):F A.adj (f+g) h=F A.adj f h+F A.adj g h:=leftAdd _ _ _ _
lemma crossRightAdd (A:TF V)(f g h:W V):F A.adj f (g+h)=F A.adj f g+F A.adj f h:=rightAdd _ A.sy _ _ _
private def dot (i:V)(v:ℚ):W V:=fun j=>if j=i then v else 0
lemma mDot(i:V)(v:ℚ):M (dot i v)=v:=by
  classical
  simp[dot,M,massU]
lemma degDot(A:TF V)(u i:V)(v:ℚ):deg A (dot i v) u=if A.adj u i then v else 0:=by
  classical
  unfold deg
  rw[sum_eq_single i]
  · simp[dot]
  · intro j _ h;by_cases h': A.adj u j <;> simp[dot,h',h]
  · simp
lemma pairDeg(A:TF V){i j:V}(ed:A.adj i j){v:ℚ}(nn:0≤ v)(u:V):
    deg A (dot i v+dot j v) u≤ v:=by
  rw[degAdd,degDot,degDot]
  by_cases a:A.adj u i <;> by_cases b:A.adj u j
  · exact False.elim (A.tri u i j a b ed)
  all_goals simp[*]
omit [Fintype V] in
lemma indicatorStable(A:TF V)(w:W V)(u:V):Stable A (fun i=>if A.adj u i then w i else 0):=by
  intro i j h
  by_cases a:A.adj u i
  · have b:¬A.adj u j:=fun v=>A.tri u i j a v h
    exact Or.inr (by simp[b])
  · exact Or.inl (by simp[a])
omit [Fintype V] in
lemma scStable(A:TF V){f:W V}(st:Stable A f)(t:ℚ):Stable A (fun i=>t*f i):=by
  intro i j h;rcases st i j h with v|v
  · left;simp[v]
  · right;simp[v]
omit [Fintype V] in
lemma nnSub {w f:W V}(box:Box w f):Nn (w-f):=fun i=>sub_nonneg.mpr (box i).2
omit [Fintype V] in
lemma scBox {w:W V}(nn:Nn w){t:ℚ}(tn:0≤ t)(tu:t≤1):Box w (fun i=>t*w i):=
 fun i=>⟨mul_nonneg tn (nn i),mul_le_of_le_one_left (nn i) tu⟩
end
end KriveForm32

/- Exact scalar core of the weighted Krivelevich local-density proof,
following Theorem 4 (1995). No floating-point positivity test is used. -/
namespace KriveScalar32
private def b(a:ℚ):ℚ:=(2*a-1)/4
private def k:ℚ:=5/18
theorem seed {a:ℚ}(lo:3/5≤ a)(hi:a≤2/3) : k*a^2≤2*b a := by
  have p:=mul_nonneg (sub_nonneg.mpr lo) (show 0≤3-a by linarith)
  unfold k b
  nlinarith only [p]
theorem boost {a:ℚ}(lo:3/5≤ a)(hi:a≤2/3) :
    a < 4*b a*(1-k)*(1/(a-k)+(1-a)/a^2) := by
  have ha : 0 < a := by linarith
  have hk : 0 < a-k := by unfold k;linarith
  have hc : 0 < 324*a^3+234*a^2-364*a+65 := by
    let h := a-3/5
    have hh : 0 ≤ h := sub_nonneg.mpr lo
    have h2 : 0≤ h^2:=sq_nonneg _
    have h3 : 0≤ h^3:=pow_nonneg hh _
    have eq : 324*a^3+234*a^2-364*a+65 = 324*h^3+(4086/5)*h^2+(6668/25)*h+103/125 := by unfold h;ring
    linarith only [eq,h2,h3,hh]
  have pos:=mul_pos (show 0<1-a by linarith) hc
  have eq : ((2*a-1)*13*(23*a-5)-324*a^3*(a-k)) =
    (1-a)*(324*a^3+234*a^2-364*a+65) := by unfold k;ring
  have q : a*((a-k)*a^2)<4*b a*(1-k)*(a^2+(1-a)*(a-k)) := by
    unfold b k at *;nlinarith only [eq,pos]
  apply (mul_lt_mul_iff_of_pos_right (mul_pos hk (sq_pos_of_pos ha))).mp
  have E : (4*b a*(1-k)*(1/(a-k)+(1-a)/a^2))*((a-k)*a^2) = 4*b a*(1-k)*(a^2+(1-a)*(a-k)) := by
    field_simp [hk.ne',ha.ne']
  rw[E]; exact q
theorem boostTrials {a e l:ℚ}(lo:3/5≤ a)(hi:a≤2/3)
    (u : b a < (a/(1-k))^2*e)
    (v : b a < (a-k)/(1-k)*(l-e)+((a-k)/(1-k))^2*e) : a<4*l := by
  have ha : 0< a := by linarith
  have hk : 0< a-k := by unfold k;linarith
  have dk : 0<(1-k) := by norm_num [k]
  have p : 0 < (a-k)/(1-k) := div_pos hk dk
  have inv : 0 < 1 / ((a-k)/(1-k)) := by positivity
  have hU := mul_lt_mul_of_pos_left u (div_pos (sq_pos_of_pos dk) (sq_pos_of_pos ha))
  have eq1 : ((1-k)^2/a^2)*((a/(1-k))^2*e)=e := by field_simp [dk.ne',ha.ne']
  rw [eq1] at hU
  have hV := mul_lt_mul_of_pos_left v inv
  have eq2 : (1 / ((a-k)/(1-k)))*((a-k)/(1-k)*(l-e)+((a-k)/(1-k))^2*e)=l-(1-a)/(1-k)*e := by
    field_simp [dk.ne',hk.ne']; ring
  rw [eq2] at hV
  have hU' := mul_lt_mul_of_pos_left hU (div_pos (show 0<1-a by linarith) dk)
  have eq3 : (1/((a-k)/(1-k)))*b a+(1-a)/(1-k)*(((1-k)^2/a^2)*b a)=b a*(1-k)*(1/(a-k)+(1-a)/a^2) := by
    field_simp [dk.ne',hk.ne',ha.ne']
  linarith only [boost lo hi,hV,hU',eq3]
theorem finalNonneg {a s:ℚ}(lo:3/5≤ a)(hi:a≤2/3)(un:s≤1) :
    0 ≤ 4*((2*(1-a)-s)*(b a*(4*(1-s)+s)-s*(2*a-s)/4)
          -(1-s)*(2*a-1)*((1-a)*(2*a-s)-4*b a)) := by
  let h:=a-3/5
  have hh : 0≤ h := sub_nonneg.mpr lo
  have c : 0≤16*a^3-24*a^2+17*a-5 := by
    have eq : 16*a^3-24*a^2+17*a-5=(2000*h^3+600*h^2+685*h+2)/125 := by unfold h;ring
    nlinarith only [eq,hh,sq_nonneg h,pow_nonneg hh 3]
  have p:=mul_nonneg (sub_nonneg.mpr un) (add_nonneg (sq_nonneg (s-(4*a^2-3*a+1))) (mul_nonneg (show 0≤1-a by linarith) c))
  unfold b; nlinarith only [p]
theorem eliminate {a s L:ℚ}(lo:3/5≤ a)(hi:a≤2/3)(h2:s<2*(1-a))
    (h1 : b a*(4*(1-s)+s)-s*(2*a-s)/4 < ((2*a-1)*(2*a-s)/(1-s))*L)
    (h0 : (2*(1-a)-s)*(2*a-s)*L < (1-s)^2*((1-a)*(2*a-s)-4*b a)) : False := by
  have p:0<1-s:=by linarith
  have q:0<2*a-1:=by linarith
  have t:=mul_lt_mul_of_pos_left h1 (mul_pos p (sub_pos.mpr h2))
  have v:=mul_lt_mul_of_pos_left h0 q
  have eq : ((1-s)*(2*(1-a)-s))*(((2*a-1)*(2*a-s)/(1-s))*L) = (2*a-1)*((2*(1-a)-s)*(2*a-s)*L) := by field_simp [p.ne']
  have h := (t.trans_eq eq).trans v
  have fact : ((1-s)*(2*(1-a)-s))*(b a*(4*(1-s)+s)-s*(2*a-s)/4) -
       (2*a-1)*((1-s)^2*((1-a)*(2*a-s)-4*b a))
      = (1-s)*(4*((2*(1-a)-s)*(b a*(4*(1-s)+s)-s*(2*a-s)/4)
          -(1-s)*(2*a-1)*((1-a)*(2*a-s)-4*b a)))/4 := by ring
  have P:=mul_nonneg p.le (finalNonneg lo hi (by linarith : s≤1))
  linarith only[h,fact,P]
theorem twoShore {x:ℚ}(l:2/5≤ x)(u:x≤1/2) :
    x^2/20+(4/5-x)*(2*(1/2-3*x/5)-(4/5-x))/4 ≤ 1/50 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
end KriveScalar32

/- An adjacent pair with large sum of weighted neighbourhoods, using only
weighted variance and triangle-free disjointness. -/
namespace KriveEdges32
open KriveForm32 ShoreForm31 Finset
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def hood(A:TF V)(w:W V)(v:V):W V:=fun i=>if A.adj v i then w i else 0
lemma hoodM(A:TF V)(w:W V)(i:V):M (hood A w i)=deg A w i:=rfl
omit [Fintype V] in
lemma hoodBox(A:TF V){w:W V}(nn:Nn w)(i:V):Box w (hood A w i):=by
  intro j;by_cases h:A.adj i j <;> simp[hood,h,nn j]
omit [Fintype V] in
lemma hoodDis(A:TF V){w:W V}(nn:Nn w){i j:V}(ed:A.adj i j):
    ∀u,hood A w i u+hood A w j u≤ w u:=by
  intro u;by_cases a:A.adj i u <;> by_cases b:A.adj j u
  · exact False.elim (A.tri i j u ed a b)
  all_goals simp[hood,a,b]
  exact nn u
lemma highVertex (A:TF V){w:W V}(nn:Nn w)(wm:M w=1) :
    ∃i,2*e A w≤ deg A w i:=by
  classical
  by_cases ne:(univ:Finset V).Nonempty
  · obtain ⟨u,_,maxi⟩:=univ.exists_max_image (deg A w) ne
    have H:=crossBound A nn (fun i=>maxi i (mem_univ i));rw[wm]at H
    exact ⟨u,by unfold e;linarith⟩
  · have eq:univ (α:=V)=∅:=not_nonempty_iff_eq_empty.mp ne
    unfold M massU at wm;rw[eq,sum_empty]at wm;norm_num at wm
lemma weightedVar {w d:W V}(nn:Nn w)(wm:M w=1){m:ℚ}(mean:∑i,w i*d i=m):
    m^2≤∑i,w i*d i^2:=by
  have P:0≤∑i,w i*(d i-m)^2:=sum_nonneg fun i _=>mul_nonneg (nn i) (sq_nonneg _)
  have E:(∑i,w i*(d i-m)^2)=(∑i,w i*(d i)^2)-2*m*(∑i,w i*d i)+m^2*M w:=by
    simp only [M,massU,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply sum_congr rfl;intro i _;ring
  rw[E,mean,wm]at P;nlinarith only[P]
lemma highEdge (A:TF V) {w:W V} (nn:Nn w)(wm:M w=1)(ep:0< e A w):
    ∃i j,A.adj i j ∧ 4*e A w≤ deg A w i+deg A w j ∧ deg A w j≤ deg A w i:=by
  classical
  let d:=deg A w
  let P:Finset (V×V):=univ.filter (fun p=>A.adj p.1 p.2)
  have nz:P.Nonempty:=by
    by_contra! h
    have none:∀i j,¬A.adj i j:=by
      intro i j ed;have hp:(i,j)∈P:=mem_filter.mpr ⟨mem_univ _,ed⟩
      rw[h]at hp;exact Finset.notMem_empty _ hp
    have z:e A w=0:=zeroE A (fun i j h=>(none i j h).elim)
    linarith
  obtain ⟨p,hp,maxi⟩:=P.exists_max_image (fun z=>d z.1+d z.2) nz
  let C:=d p.1+d p.2
  have mx(i j:V)(ed:A.adj i j):d i+d j≤ C:=
    maxi (i,j) (mem_filter.mpr ⟨mem_univ _,ed⟩)
  let T (i j:V):ℚ:=if A.adj i j then w i*w j else 0
  have ts (i j:V):T i j=T j i:=by
    unfold T;by_cases h:A.adj i j
    · simp[h,(A.sy i j).mp h,mul_comm]
    · simp[h,mt (A.sy i j).mpr h]
  have sums (i:V):(∑j,T i j)=w i*d i:=by
    unfold T d deg;rw[mul_sum];apply sum_congr rfl;intro j _;by_cases ed:A.adj i j <;> simp[ed]
  have Tot:(∑i,∑j,T i j)=2*e A w:=by unfold e T F;ring
  have mean:(∑i,w i*d i)=2*e A w:=by simpa only[sums]using Tot
  have left:(∑i,∑j,T i j*d i)=∑i,w i*(d i)^2:=by
    apply sum_congr rfl;intro i _;rw[←sum_mul,sums];ring
  have right:(∑i,∑j,T i j*d j)=∑i,w i*(d i)^2:=by
    rw[sum_comm];convert left using 2;rename_i i;apply sum_congr rfl;intro j _;rw[ts]
  have bound:(∑i,∑j,T i j*(d i+d j))≤(∑i,∑j,T i j)*C:=by
    rw[sum_mul];apply sum_le_sum;intro i _;rw[sum_mul];apply sum_le_sum;intro j _
    by_cases ed:A.adj i j
    · exact mul_le_mul_of_nonneg_left (mx i j ed) (by simp[T,ed,mul_nonneg (nn i) (nn j)])
    · simp[T,ed]
  simp_rw [mul_add,Finset.sum_add_distrib]at bound
  rw[left,right,Tot]at bound
  have var:=weightedVar nn wm mean
  have key:4*e A w≤ C:=by
    by_contra! h
    have h':=mul_lt_mul_of_pos_left h (show 0<2*e A w by linarith)
    nlinarith only [h',var,bound]
  have ed: A.adj p.1 p.2:=(mem_filter.mp hp).2
  by_cases o:d p.2≤ d p.1
  · exact ⟨p.1,p.2,ed,key,o⟩
  · exact ⟨p.2,p.1,(A.sy _ _).mp ed,by unfold C at key;dsimp only[d]at key;linarith, (not_le.mp o).le⟩
end
end KriveEdges32

/- Fractional matching saturation proof of the Erdős–Faudree–Rousseau–Schelp
large-independent-set branch in Krivelevich's local-density theorem. -/
namespace KriveMatching32
open KriveForm32 ShoreForm31 Finset
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def HasPlan (A:TF V)(q:W V)(c:ℚ):Prop:=∃ (m:W V) (z:ℚ),
  Box q m ∧ 0≤ z ∧ z≤ c ∧ M m=2*z ∧ (∀i,deg A m i≤ z) ∧ (z=c ∨ Stable A (q-m))
lemma saturation (A:TF V)(q:W V)(c:ℚ)(qn:Nn q)(cn:0≤ c):HasPlan A q c:=by
  classical
  suffices H:∀ n (q:W V) (c:ℚ), (supp q).card=n → Nn q → 0≤ c → HasPlan A q c by
    exact H _ q c rfl qn cn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q c hn qn cn
    by_cases stop:c=0 ∨ Stable A q
    · refine ⟨0,0,(fun i=>⟨by simp,by simpa using qn i⟩),le_rfl,cn,by simp[M,massU],(fun i=>by simp[deg]),?_⟩
      rcases stop with t|t
      · exact Or.inl t.symm
      · exact Or.inr (by simpa using t)
    have cp:0< c:=lt_of_le_of_ne cn (fun h=>stop (Or.inl h.symm))
    have no:¬Stable A q:=fun h=>stop (Or.inr h)
    unfold Stable at no;push Not at no
    obtain ⟨i,j,ed,qi,qj⟩:=no
    have ij:i≠j:=fun t=>by subst j;exact irr A i ed
    have ip:0< q i:=lt_of_le_of_ne (qn i) (Ne.symm qi)
    have jp:0< q j:=lt_of_le_of_ne (qn j) (Ne.symm qj)
    let t:=min c (min (q i) (q j))
    have tp:0< t:=lt_min cp (lt_min ip jp)
    have tc:t≤ c:=min_le_left _ _
    have tm:t≤ min (q i) (q j):=min_le_right _ _
    have ti:t≤ q i:=tm.trans (min_le_left _ _)
    have tj:t≤ q j:=tm.trans (min_le_right _ _)
    let u:W V:=dot i t+dot j t
    have U:Box q u:=by
      intro v;by_cases vi:v=i
      · subst v;simpa[u,dot,ij]using And.intro tp.le ti
      by_cases vj:v=j
      · subst v;simpa[u,dot,Ne.symm ij]using And.intro tp.le tj
      · simp[u,dot,vi,vj,qn v]
    have um:M u=2*t:=by unfold u;rw[mAdd,mDot,mDot];ring
    have ud:∀v,deg A u v≤ t:=pairDeg A ed tp.le
    by_cases full:t=c
    · exact ⟨u,t,U,tp.le,tc,um,ud,Or.inl full⟩
    let r:W V:=q-u
    have rn:Nn r:=nnSub U
    have sat:∃v,0< q v ∧ r v=0:=by
      have htc:t< c:=lt_of_le_of_ne tc full
      have mc: min (q i) (q j)< c :=by
        by_contra! h
        have h':t=c:=min_eq_left h
        exact full h'
      have eq:t=min (q i) (q j):=min_eq_right mc.le
      by_cases hij:q i≤ q j
      · have eq':t=q i:=eq.trans (min_eq_left hij)
        exact ⟨i,ip,by simp[r,u,dot,ij,eq']⟩
      · have eq':t=q j:=eq.trans (min_eq_right (not_le.mp hij).le)
        exact ⟨j,jp,by simp[r,u,dot,Ne.symm ij,eq']⟩
    have sub:supp r⊆supp q:=by
      intro v hv;have rp:= (mem_filter.mp hv).2
      have un:0≤ u v:=(U v).1
      change 0< q v-u v at rp
      exact mem_filter.mpr ⟨mem_univ _,by linarith⟩
    have lt:(supp r).card< n:=by
      rw[←hn];apply Finset.card_lt_card
      apply lt_of_le_of_ne sub
      intro eq; obtain ⟨v,qv,rv⟩:=sat
      have hv:v∈supp q:=mem_filter.mpr ⟨mem_univ _,qv⟩
      have hv':v∈supp r:=eq.symm ▸ hv
      have rp:= (mem_filter.mp hv').2
      change 0< r v at rp;linarith
    obtain ⟨m,z,Mb,zn,zc,mm,md,last⟩:=ih (supp r).card lt r (c-t) rfl rn (sub_nonneg.mpr tc)
    refine ⟨u+m,t+z,?_,add_nonneg tp.le zn,by linarith,?_,?_,?_⟩
    · intro v;have bb:=Mb v;have uu:=U v
      change 0≤ u v+m v ∧ u v+m v≤ q v
      change 0≤ m v ∧ m v≤ q v-u v at bb;constructor <;> linarith
    · rw[mAdd,um,mm];ring
    · intro v;rw[degAdd];exact add_le_add (ud v) (md v)
    · rcases last with l|l
      · left;linarith
      · right;have eq:q-(u+m)=r-m:=by funext v;change q v-(u v+m v)=q v-u v-m v;ring
        rw[eq];exact l
theorem large (A:TF V)(w I:W V){a:ℚ}
  (lo:3/5≤ a)(hi:a≤2/3)(whole:M w=1)(box:Box w I)
  (ind:Stable A I)(mi:M I=1-a) : Trial A w a (KriveScalar32.b a) :=by
  let q:=w-I
  have mq:M q=a:=by unfold q;rw[mSub,whole,mi];ring
  have nn:Nn q:=nnSub box
  let c:ℚ:=(2*a-1)/2
  have cn:0≤ c:=by unfold c;linarith
  obtain ⟨m,z,mb,zn,zc,mm,md,last⟩:=saturation A q c nn cn
  have mnn:Nn m:=fun i=>(mb i).1
  have em:e A m≤ z^2:=by
    have h:=crossBound A mnn md;rw[mm]at h;unfold e;nlinarith only[h]
  rcases last with h|h
  · refine ⟨I+m,?_,?_,?_⟩
    · intro i;have ib:=box i;have bb:=mb i
      change 0≤ m i ∧ m i≤ w i-I i at bb
      change 0≤ I i+m i ∧ I i+m i≤ w i;constructor <;> linarith
    · rw[mAdd,mi,mm,h];unfold c;ring
    · have cross:=crossBound A (show Nn I from fun i=>(box i).1) md;rw[mi]at cross
      rw[eAdd,zeroE A ind];unfold KriveScalar32.b
      subst z;unfold c at *;nlinarith only [cross,em]
  · let r:=q-m
    have rn:Nn r:=nnSub mb
    have rplus:r+m=q:=by funext i;change q i-m i+m i=q i;ring
    have mR:M r=a-2*z:=by unfold r;rw[mSub,mq,mm]
    have cross:=crossBound A rn md;rw[mR]at cross
    refine ⟨q,(fun i=>⟨nn i,by change w i-I i≤ w i;linarith only[(box i).1]⟩),mq,?_⟩
    rw[←rplus,eAdd,zeroE A h];unfold KriveScalar32.b
    have p:=mul_nonneg (sub_nonneg.mpr zc) (show 0≤ a-c-z by unfold c at *;linarith)
    unfold c at p;nlinarith only[p,em,cross]
end
end KriveMatching32

/- Reduction from failed local density to two large disjoint independent
reservoirs with an exact complementary capacity. -/
namespace KriveTrial32
open KriveForm32 ShoreForm31 KriveEdges32 KriveScalar32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def Bad (A:TF V)(w:W V)(a:ℚ):Prop:=∀f,Box w f → M f=a → b a< e A f
theorem noTrial (A:TF V)(w:W V)(a:ℚ)(h:¬ Trial A w a (b a)):Bad A w a:=
 fun f hb hm=>lt_of_not_ge (fun he=>h ⟨f,hb,hm,he⟩)
omit [Fintype V] in
lemma scBoxBelow {w f:W V}(bx:Box w f){t:ℚ}(tn:0≤ t)(tu:t≤1):Box w (fun i=>t*f i):=by
  intro i;exact ⟨mul_nonneg tn (bx i).1,(mul_le_of_le_one_left (bx i).1 tu).trans (bx i).2⟩
omit [Fintype V] in
lemma boxMix {w f g:W V}(fn:Nn f)(gn:Nn g)(fg:∀i,f i+g i≤ w i){t:ℚ}(tn:0≤ t)(tu:t≤1):
    Box w (f+(fun i=>t*g i)):=by
  intro i;exact ⟨add_nonneg (fn i) (mul_nonneg tn (gn i)),(add_le_add_right (mul_le_of_le_one_left (gn i) tu) (f i)).trans (fg i)⟩
lemma trim (w f:W V)(bx:Box w f){s:ℚ}(sp:0< s)(en:s≤ M f):
    ∃g,Box w g ∧ M g=s ∧ ∃t:ℚ, g=(fun i=>t*f i):=by
  have fp:0< M f:=sp.trans_le en
  let t:=s/M f
  have tn:0≤ t:=div_nonneg sp.le fp.le
  have tu:t≤1:=(div_le_one₀ fp).mpr en
  refine ⟨fun i=>t*f i,scBoxBelow bx tn tu,?_,t,rfl⟩
  rw[mSc];unfold t;field_simp
lemma degreeCap (A:TF V){w:W V}{a:ℚ}(lo:3/5≤ a)(hi:a≤2/3)(wm:M w=1)(wn:Nn w)(bad:Bad A w a):
    ∀i,deg A w i<1-a:=by
  intro i;by_contra! h
  obtain ⟨f,box,hm,t,eq⟩:=trim w (hood A w i) (hoodBox A wn i) (show 0<1-a by linarith) h
  have stable:Stable A f:=by rw[eq];exact scStable A (indicatorStable A w i) _
  obtain ⟨g,bx,mg,eg⟩:=KriveMatching32.large A w f lo hi wm box stable hm
  exact (bad g bx mg).not_ge eg
lemma boostActual(A:TF V){w:W V}{a:ℚ}(lo:3/5≤ a)(hi:a≤2/3)(wm:M w=1)(wn:Nn w)(bad:Bad A w a):
    a<4*e A w:=by
  have ap:0< a:=by linarith
  have kp:0< k:=by norm_num[k]
  have un:=bad (fun i=>a*w i) (scBox wn ap.le (by linarith)) (by rw[mSc,wm,mul_one])
  rw[eSc]at un
  have ks:k≤2*e A w:=by
    by_contra! h
    have p:=mul_lt_mul_of_pos_left h (sq_pos_of_pos ap)
    nlinarith only[p,un,seed lo hi]
  obtain ⟨i,hi'⟩:=highVertex A wn wm
  obtain ⟨X,xb,mx,t,eq⟩:=trim w (hood A w i) (hoodBox A wn i) kp (ks.trans hi')
  have stable:Stable A X:=by rw[eq];exact scStable A (indicatorStable A w i) _
  let Y:=w-X
  have yn:Nn Y:=nnSub xb
  have yb:Box w Y:=fun i=>⟨yn i,by change w i-X i≤ w i;linarith only[(xb i).1]⟩
  have my:M Y=1-k:=by unfold Y;rw[mSub,wm,mx]
  have sy:X+Y=w:=by funext i;change X i+(w i-X i)=w i;ring
  have dk:0<1-k:=by norm_num[k]
  have ak:0< a-k:=by unfold k;linarith
  have amax:a≤1-k:=by unfold k;linarith
  have smax:a-k≤1-k:=by linarith
  have U:=bad (fun i=>(a/(1-k))*Y i) (scBoxBelow yb (div_nonneg ap.le dk.le) ((div_le_one₀ dk).mpr amax))
     (by rw[mSc,my];field_simp)
  rw[eSc]at U
  have B:=boxMix (w:=w) (fun i=>(xb i).1) yn (fun i=>by change X i+(w i-X i)≤ w i;linarith)
          (div_nonneg ak.le dk.le) ((div_le_one₀ dk).mpr smax)
  have V':=bad _ B (by rw[mAdd,mx,mSc,my];field_simp [dk.ne'];ring)
  rw[eMixed,zeroE A stable,zero_add]at V'
  have cross:F A.adj X Y=e A w-e A Y:=by rw[←sy,eAdd,zeroE A stable];ring
  rw[cross]at V'
  apply boostTrials lo hi U
  linarith only[V']
private structure Parts (A:TF V)(w X Y Z:W V)(s r:ℚ):Prop where
  xn:Nn X
  yn:Nn Y
  zn:Nn Z
  total:X+Y+Z=w
  xst:Stable A X
  yst:Stable A Y
  sm:M X+M Y=s
  ord:M Y≤ M X
  xcap:M X< r
  ycap:M Y< r
lemma reservoirs(A:TF V){w:W V}{a:ℚ}(lo:3/5≤ a)(hi:a≤2/3)(wm:M w=1)(wn:Nn w)(bad:Bad A w a):
    ∃X Y Z,Parts A w X Y Z (4*e A w) (1-a):=by
  let s:=4*e A w
  have hboost:=boostActual A lo hi wm wn bad
  have sp:0< s:=by unfold s;linarith
  have ep:0< e A w:=by unfold s at sp;linarith
  obtain ⟨i,j,ed,lb,ord⟩:=highEdge A wn wm ep
  let h:=deg A w i+deg A w j
  have hp:0< h:=sp.trans_le lb
  let t:=s/h
  have tn:0≤ t:=div_nonneg sp.le hp.le
  have tu:t≤1:=(div_le_one₀ hp).mpr lb
  let X:W V:=fun u=>t*hood A w i u
  let Y:W V:=fun u=>t*hood A w j u
  let Z:=w-(X+Y)
  have xi:Nn X:=fun u=>mul_nonneg tn (hoodBox A wn i u).1
  have yi:Nn Y:=fun u=>mul_nonneg tn (hoodBox A wn j u).1
  have both:∀u,X u+Y u≤ w u:=by
    intro u;change t*hood A w i u+t*hood A w j u ≤ w u
    rw[←mul_add];exact (mul_le_of_le_one_left (add_nonneg (hoodBox A wn i u).1 (hoodBox A wn j u).1) tu).trans (hoodDis A wn ed u)
  have Mx:M X=t*deg A w i:=mSc _ _
  have My:M Y=t*deg A w j:=mSc _ _
  have cap:=degreeCap A lo hi wm wn bad
  refine ⟨X,Y,Z,xi,yi,(fun u=>sub_nonneg.mpr (both u)),?_,?_,?_,?_,?_,?_,?_⟩
  · funext u;change (X u+Y u)+(w u-(X u+Y u))=w u;ring
  · exact scStable A (indicatorStable A w i) t
  · exact scStable A (indicatorStable A w j) t
  · rw[Mx,My,←mul_add];change s/h*h=s;field_simp
  · rw[Mx,My];exact mul_le_mul_of_nonneg_left ord tn
  · rw[Mx];exact (mul_le_of_le_one_left (dNn A wn i) tu).trans_lt (cap i)
  · rw[My];exact (mul_le_of_le_one_left (dNn A wn j) tu).trans_lt (cap j)
end
end KriveTrial32

namespace KriveMixScalar32
open KriveScalar32
theorem combine {b p q z L A B:ℚ} (bn:0≤ b)(pp:0< p)(qp:0< q)(zp:0< z)
    (u:b<(p/z)^2*L+(p/z)*A)(v:b<(q/z)^2*L+(q/z)*B):
    4*b*z^2<(p+q)^2*L+(p+q)*z*(A+B):=by
  have hP:b*z^2<(p*L+z*A)*p:=by
    have H:=mul_lt_mul_of_pos_right u (sq_pos_of_pos zp)
    have eq:((p/z)^2*L+(p/z)*A)*z^2=(p*L+z*A)*p:=by field_simp [zp.ne']
    rwa[eq]at H
  have hQ:b*z^2<(q*L+z*B)*q:=by
    have H:=mul_lt_mul_of_pos_right v (sq_pos_of_pos zp)
    have eq:((q/z)^2*L+(q/z)*B)*z^2=(q*L+z*B)*q:=by field_simp [zp.ne']
    rwa[eq]at H
  have h1: b*z^2/p< p*L+z*A := (div_lt_iff₀ pp).mpr hP
  have h2: b*z^2/q< q*L+z*B := (div_lt_iff₀ qp).mpr hQ
  have pq:=add_pos pp qp
  have hm:4/(p+q)≤1/p+1/q:=by
    apply (div_le_iff₀ pq).mpr
    apply (mul_le_mul_iff_of_pos_right (mul_pos pp qp)).mp
    have eq:((1/p+1/q)*(p+q))*(p*q)=(p+q)^2:=by field_simp [pp.ne',qp.ne'];ring
    change 4*(p*q)≤((1/p+1/q)*(p+q))*(p*q)
    rw[eq];nlinarith only[sq_nonneg (p-q)]
  have he:=mul_le_mul_of_nonneg_left hm (mul_nonneg bn (sq_nonneg z))
  have a1:b*z^2*(4/(p+q))=4*b*z^2/(p+q):=by ring
  have a2:b*z^2*(1/p+1/q)=b*z^2/p+b*z^2/q:=by ring
  rw[a1,a2]at he
  have h : 4*b*z^2/(p+q)<(p+q)*L+z*(A+B):=by nlinarith only[he,h1,h2]
  have h':=(div_lt_iff₀ pq).mp h
  nlinarith only[h']
theorem exactProfile {a s x y L C A B:ℚ}(lo:3/5≤ a)(hi:a≤2/3)
    (sum:x+y=s)(ord:y≤ x)(su:a< s)(capx:x<1-a)(_capy:y<1-a)
    (total:C+L+A+B=s/4)(degree:2*L+A+B≤(1-a)*(1-s))
    (u:b a<((a-x)/(1-s))^2*L+(a-x)/(1-s)*A)
    (v:b a<((a-y)/(1-s))^2*L+(a-y)/(1-s)*B)
    (cross:b a<(a-x)/y*C):False:=by
  have yp:0< y:=by linarith
  have px:0< a-x:=by linarith
  have py:0< a-y:=by linarith
  have zp:0<1-s:=by linarith
  have dp:0<2*a-s:=by linarith
  have cp:0<2*(1-a)-s:=by linarith
  have bp:0< b a:=by unfold b;linarith
  have q:=combine bp.le px py zp u v
  have eq:(a-x)+(a-y)=2*a-s:=by linarith
  rw[eq]at q
  have fee:b a*y<(a-x)*C:=by
    have h:=mul_lt_mul_of_pos_right cross yp
    have eq:((a-x)/y*C)*y=(a-x)*C:=by field_simp
    rwa[eq]at h
  have ord':(a-x)*s≤ y*(2*a-s):=by
    have v:=mul_nonneg (sub_nonneg.mpr (le_of_lt su)) (sub_nonneg.mpr ord)
    rw[←sum]at v ⊢
    nlinarith only[v]
  have Cfee:b a*s<(2*a-s)*C:=by
    apply (mul_lt_mul_iff_of_pos_left px).mp
    have A':=mul_lt_mul_of_pos_left fee dp
    have B':=mul_le_mul_of_nonneg_left ord' bp.le
    nlinarith only[A',B']
  have Z:=mul_lt_mul_of_pos_left Cfee zp
  have D:=congrArg (fun u:ℚ=>(1-s)*(2*a-s)*u) total
  change (1-s)*(2*a-s)*(C+L+A+B)=(1-s)*(2*a-s)*(s/4) at D
  have left:(1-s)*(b a*(4*(1-s)+s)-s*(2*a-s)/4)<(2*a-1)*(2*a-s)*L:=by
    nlinarith only[q,Z,D]
  have upper:=mul_le_mul_of_nonneg_left degree (mul_nonneg zp.le dp.le)
  have right:(2*(1-a)-s)*(2*a-s)*L<(1-s)^2*((1-a)*(2*a-s)-4*b a):=by
    nlinarith only[q,upper]
  have ll:=mul_lt_mul_of_pos_left left cp
  have rr:=mul_lt_mul_of_pos_left right (show 0<2*a-1 by linarith)
  have nn:=mul_nonneg zp.le (finalNonneg lo hi (show s≤1 by linarith))
  nlinarith only[ll,rr,nn]
end KriveMixScalar32

/- Krivelevich (1995), Theorem 4, local-density profile restricted to
3/5 ≤ α ≤ 2/3, in exact rational capacities. -/
namespace KriveProfile32
open KriveForm32 ShoreForm31 KriveEdges32 KriveScalar32 KriveTrial32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem unit (A:TF V){w:W V}{a:ℚ}(wn:Nn w)(wm:M w=1)(lo:3/5≤ a)(hi:a≤2/3):
    Trial A w a (b a):=by
  by_contra no
  have B:=noTrial A w a no
  have su:=boostActual A lo hi wm wn B
  obtain ⟨X,Y,Z,p⟩:=reservoirs A lo hi wm wn B
  let s:=4*e A w
  let x:=M X
  let y:=M Y
  let l:=e A Z
  let c:=F A.adj X Y
  let A':=F A.adj X Z
  let B':=F A.adj Y Z
  have sm:x+y=s:=p.sm
  have xc:x<1-a:=p.xcap
  have yc:y<1-a:=p.ycap
  have u':a< s:=su
  have zp:0<1-s:=by linarith
  have yp:0< y:=by linarith
  have px:0< a-x:=by linarith
  have py:0< a-y:=by linarith
  have mz:M Z=1-s:=by
    have H:=congrArg (fun u:W V=>M u) p.total
    change M (X+Y+Z)=M w at H;rw[mAdd,mAdd,wm]at H;change M X+M Y=s at sm;linarith
  have pt(i:V):X i+Y i+Z i=w i:=congrFun p.total i
  have xl:e A X=0:=zeroE A p.xst
  have yl:e A Y=0:=zeroE A p.yst
  have total:c+l+A'+B'=s/4:=by
    unfold c l A' B' s;rw[←p.total,eAdd,eAdd,xl,yl,crossLeftAdd];ring
  have cap:=degreeCap A lo hi wm wn B
  have degree:2*l+A'+B'≤(1-a)*(1-s):=by
    have H:=crossBound A p.zn (fun i=>(cap i).le)
    rw[←p.total,crossRightAdd,crossRightAdd,flip A.adj A.sy Z X,flip A.adj A.sy Z Y,mz]at H
    unfold l A' B' e;linarith
  have bx1:=boxMix (w:=w) p.xn p.zn (fun i=>by linarith only[pt i,p.yn i]) (div_nonneg px.le zp.le)
      ((div_le_one₀ zp).mpr (by linarith : a-x≤1-s))
  have bx2:=boxMix (w:=w) p.yn p.zn (fun i=>by linarith only[pt i,p.xn i]) (div_nonneg py.le zp.le)
      ((div_le_one₀ zp).mpr (by linarith : a-y≤1-s))
  have bx3:=boxMix (w:=w) p.xn p.yn (fun i=>by linarith only[pt i,p.zn i]) (div_nonneg px.le yp.le)
      ((div_le_one₀ yp).mpr (by linarith : a-x≤ y))
  have u:=B _ bx1 (by rw[mAdd,mSc,mz];change x+(a-x)/(1-s)*(1-s)=a;field_simp;ring)
  have v:=B _ bx2 (by rw[mAdd,mSc,mz];change y+(a-y)/(1-s)*(1-s)=a;field_simp;ring)
  have cross:=B _ bx3 (by rw[mAdd,mSc];change x+(a-x)/y*y=a;field_simp;ring)
  rw[eMixed,xl,zero_add]at u
  rw[eMixed,yl,zero_add]at v
  rw[eMixed,xl,yl,mul_zero,zero_add,zero_add]at cross
  exact KriveMixScalar32.exactProfile lo hi sm p.ord u' xc yc total degree u v cross
theorem scaled (A:TF V)(w:W V){a:ℚ}(wn:Nn w)(lo:3/5≤ a)(hi:a≤2/3):
    Trial A w (a*M w) (b a*(M w)^2):=by
  by_cases z:M w=0
  · refine ⟨0,(fun i=>⟨by simp,by simpa using wn i⟩),?_,?_⟩
    · rw[z,mul_zero];simp[M,massU]
    · have f:e A 0=0:=zeroE A (fun _ _ _=>Or.inl rfl)
      simp[f,z]
  have mp:=lt_of_le_of_ne (mNn wn) (Ne.symm z)
  let g:W V:=fun i=>(M w)⁻¹*w i
  have gn:Nn g:=fun i=>mul_nonneg (inv_nonneg.mpr mp.le) (wn i)
  have gm:M g=1:=by unfold g;rw[mSc,inv_mul_cancel₀ z]
  obtain ⟨h,hb,hm,he⟩:=unit A gn gm lo hi
  refine ⟨fun i=>M w*h i,?_,?_,?_⟩
  · intro i
    have H:=mul_le_mul_of_nonneg_left (hb i).2 mp.le
    change M w*h i≤ M w*((M w)⁻¹*w i) at H
    rw[←mul_assoc,mul_inv_cancel₀ z,one_mul] at H
    exact ⟨mul_nonneg mp.le (hb i).1,H⟩
  · rw[mSc,hm,mul_comm]
  · rw[eSc,mul_comm (b a)];exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
end
end KriveProfile32

/- Exact independent local measures on anticomplete connected components.
The decomposition allows arbitrary finite labels, empty pieces, and zero or
nonuniform fractional capacities at vertices. -/
namespace SeparatorParts32
open KriveForm32 ShoreForm31 KriveScalar32 Finset
open scoped Classical
noncomputable section
variable {V K:Type} [Fintype V] [Fintype K]
private def part (p:V→ K)(w:W V)(h:K):W V:=fun i=>if p i=h then w i else 0
private def join (p:V→ K)(g:K→ W V):W V:=fun i=>g (p i) i
private def Separated (A:TF V)(p:V→ K)(w:W V):Prop:=∀i j,A.adj i j → p i=p j ∨ w i=0 ∨ w j=0
omit [Fintype V] [Fintype K] in
lemma partBox(p:V→ K){w:W V}(nn:Nn w)(h:K):Box w (part p w h):=by
  intro i;by_cases eq:p i=h <;> simp[part,eq,nn i]
omit [Fintype V] [Fintype K] in
lemma off {p:V→ K}{w f:W V}{h:K}(bx:Box (part p w h) f){i:V}(ne:p i≠h):f i=0:=by
  have H:=bx i;simp[part,ne]at H;exact le_antisymm H.2 H.1
lemma massJoin (p:V→ K){w:W V}{g:K→ W V}(bx:∀k,Box (part p w k) (g k)):
    M (join p g)=∑k,M (g k):=by
  classical
  unfold M massU join;rw[sum_comm];apply sum_congr rfl;intro i _
  symm;apply sum_eq_single (p i)
  · intro j _ h;exact off (bx j) (Ne.symm h)
  · simp
lemma massAll (p:V→ K){w:W V}(nn:Nn w): (∑k,M (part p w k))=M w:=by
  have B:∀k,Box (part p w k) (part p w k):=fun k i=>⟨(partBox p nn k i).1,le_rfl⟩
  have J:join p (part p w)=w:=by funext i;simp[join,part]
  rw[←massJoin p B,J]
lemma energyJoin (A:TF V)(p:V→ K){w:W V}{g:K→ W V}(_nn:Nn w)(sep:Separated A p w)
    (bx:∀k,Box (part p w k) (g k)): e A (join p g)=∑k,e A (g k):=by
  classical
  have eq(i j:V):
    (if A.adj i j then g (p i) i*g (p j) j else 0)
     =∑k,if A.adj i j then g k i*g k j else 0:=by
    by_cases ed:A.adj i j
    · simp only[ed,if_true]
      have one:(∑k,g k i*g k j)=g (p i) i*g (p i) j:=by
        apply sum_eq_single (p i)
        · intro k _ h;rw[off (bx k) (Ne.symm h),zero_mul]
        · simp
      rw[one]
      rcases sep i j ed with same|z|z
      · rw[same]
      · have go:g (p i) i=0:=by have t:=bx (p i) i;simp[part,z]at t;exact le_antisymm t.2 t.1
        rw[go,zero_mul,zero_mul]
      · have go:∀k,g k j=0:=by
          intro k;have t:=bx k j;by_cases s:p j=k <;> simp[part,s,z]at t <;> exact le_antisymm t.2 t.1
        simp only[go,mul_zero]
    · simp[ed]
  unfold e;simp only[div_eq_mul_inv,←Finset.sum_mul];unfold F join
  congr 1;calc
    (∑i,∑j,if A.adj i j then g (p i) i*g (p j) j else 0)
      =∑i,∑j,∑k,if A.adj i j then g k i*g k j else 0:= sum_congr rfl fun i _=>sum_congr rfl fun j _=>eq i j
    _ = ∑i,∑k,∑j,if A.adj i j then g k i*g k j else 0:=sum_congr rfl fun i _=>sum_comm
    _ = _ := sum_comm
lemma crossZero (A:TF V)(f g:W V)(z:∀i j,A.adj i j→ f i=0 ∨ g j=0):F A.adj f g=0:=by
  unfold F;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _;by_cases ed:A.adj i j
  · rcases z i j ed with u|u <;> simp[ed,u]
  · simp[ed]
lemma small (A:TF V)(p:V→ K){w:W V}(nn:Nn w)(wm:M w=4/5)(sep:Separated A p w)
    (cap:∀k,M (part p w k)≤2/5):Trial A w (1/2) (1/50):=by
  classical
  have S(k:K):=KriveProfile32.scaled A (part p w k) (fun i=>(partBox p nn k i).1)
        (a:=5/8) (by norm_num) (by norm_num)
  choose g box m fee using S
  refine ⟨join p g,(fun i=>⟨(box (p i) i).1, (box (p i) i).2.trans (partBox p nn _ i).2⟩),?_,?_⟩
  · rw[massJoin p box];simp_rw[m];rw[←mul_sum,massAll p nn,wm];norm_num
  · rw[energyJoin A p nn sep box]
    have U: (∑k,e A (g k)) ≤ ∑k,((1/16)*(2/5))*M (part p w k):=by
      apply sum_le_sum;intro k _;have v:=fee k
      have n:=mNn (fun i=>(partBox p nn k i).1)
      have h:=mul_le_mul_of_nonneg_right (cap k) n
      unfold b at v;nlinarith only[h,v]
    rw[←mul_sum,massAll p nn,wm]at U
    norm_num at U ⊢
    exact U
end
end SeparatorParts32

namespace SeparatorFifth32
open KriveForm32 ShoreForm31 KriveScalar32 SeparatorParts32 Finset
open scoped Classical
noncomputable section
variable {V K:Type} [Fintype V] [Fintype K]
omit [Fintype V] in
lemma atZero {w f:W V}(b:Box w f){i:V}(z:w i=0):f i=0:=le_antisymm (le_trans (b i).2 z.le) (b i).1
omit [Fintype K] in
lemma big (A:TF V)(p:V→ K){w:W V}(nn:Nn w)(wm:M w=4/5)(sep:Separated A p w)(h:K)
    (low:2/5≤ M (part p w h))(cap:M (part p w h)≤1/2):Trial A w (1/2) (1/50):=by
  let X:=part p w h
  let x:=M X
  let Y:=w-X
  let y:=M Y
  let t:=1/2-3*x/5
  have yb:y=4/5-x:=by unfold y Y;rw[mSub,wm]
  have xp:2/5≤ x:=low
  have xu:x≤1/2:=cap
  have yp:0< y:=by linarith
  have alphaL:3/5≤ t/y:=by apply (le_div_iff₀ yp).mpr;unfold t;linarith
  have alphaU:t/y≤2/3:=by apply (div_le_iff₀ yp).mpr;unfold t;linarith
  have xb:=partBox p nn h
  have yn:Nn Y:=fun i=>sub_nonneg.mpr (xb i).2
  obtain ⟨f,fb,mf,ef⟩:=KriveProfile32.scaled A X (fun i=>(xb i).1) (a:=3/5) (by norm_num) (by norm_num)
  obtain ⟨g,gb,mg,eg⟩:=KriveProfile32.scaled A Y yn alphaL alphaU
  have fq:Box w f:=fun i=>⟨(fb i).1,(fb i).2.trans (xb i).2⟩
  have gq:Box w g:=by
    intro i;refine ⟨(gb i).1,(gb i).2.trans ?_⟩
    change w i-X i≤ w i;linarith only[(xb i).1]
  have no:F A.adj f g=0:=by
    apply crossZero;intro i j edge
    by_cases pi:p i=h
    · by_cases pj:p j=h
      · right;apply atZero gb;change w j-(if p j=h then w j else 0)=0;simp[pj]
      · rcases sep i j edge with v|v|v
        · exact False.elim (pj (v.symm.trans pi))
        · exact Or.inl (atZero fq v)
        · exact Or.inr (atZero gq v)
    · exact Or.inl (off fb pi)
  refine ⟨f+g,?_,?_,?_⟩
  · intro i;change 0≤ f i+g i ∧ f i+g i≤ w i
    have H:=gb i;change 0≤ g i ∧ g i≤ w i-X i at H
    exact ⟨add_nonneg (fb i).1 H.1,by linarith only[H.2,(fb i).2]⟩
  · rw[mAdd,mf,mg];change (3/5)*x+(t/y)*y=1/2
    rw[div_mul_cancel₀ _ yp.ne'];unfold t;ring
  · rw[eAdd,no,add_zero]
    change e A g≤ b (t/y)*y^2 at eg
    have eq: b (t/y)*y^2 = (4/5-x)*(2*(1/2-3*x/5)-(4/5-x))/4:=by
      unfold b t;rw[←yb];field_simp [yp.ne']
    rw[eq]at eg;change e A f≤ b (3/5)*x^2 at ef;unfold b at ef
    linarith only[twoShore xp xu,ef,eg]
theorem weighted (A:TF V)(p:V→ K){w:W V}(nn:Nn w)(wm:M w=4/5)(sep:Separated A p w)
    (cap:∀i,M (part p w i)≤1/2):Trial A w (1/2) (1/50):=by
  classical
  by_cases sm:∀i,M (part p w i)≤2/5
  · exact small A p nn wm sep sm
  push Not at sm;obtain ⟨i,hi⟩:=sm
  exact big A p nn wm sep i hi.le (cap i)
end
end SeparatorFifth32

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

namespace SeparatorGraph32
open KriveForm32 ShoreForm31 SeparatorParts32 Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V K:Type} [Fintype V] [Fintype K]
private def pieceCard (p:V→ K)(h:K):ℕ:=(univ.filter (fun i=>p i=h)).card
private def shape (G:SimpleGraph V)(tri:G.CliqueFree 3):TF V where
  adj:=G.Adj
  sy:=G.adj_comm
  tri:= by
    classical
    intro i j k ij ik jk
    exact tri {i,j,k} (is3Clique_triple_iff.mpr ⟨ij,ik,jk⟩)
/-- The ambient budget N can exceed the number of retained vertices: only
the retained triangle-free graph and its anticomplete pieces are used. -/
theorem inside (G:SimpleGraph V)(tri:G.CliqueFree 3)(N:ℕ)(p:V→ K)
    (keep:4*N≤5*Fintype.card V)(sep:∀i j,G.Adj i j → p i=p j)
    (cap:∀h,2*pieceCard p h≤ N):
    ∃S:Finset V,S.card=N/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(2*(N/2))^2:=by
  classical
  by_cases zero:N=0
  · subst N;refine ⟨∅,rfl,?_⟩
    have H:=SeparatorRound32.two_mul_induce G (∅:Finset V)
    simp only[sum_empty]at H;omega
  let v:ℚ:=Fintype.card V
  have vp:0< v:=by unfold v;exact_mod_cast (show 0< Fintype.card V by omega)
  let r:ℚ:=4/(5*v)
  have rp:0< r:=by unfold r;positivity
  have kr:(4:ℚ)*N≤5*v:=by unfold v;exact_mod_cast keep
  have rN:r*(N:ℚ)≤1:=by
    unfold r;rw[div_mul_eq_mul_div];exact (div_le_one₀ (by positivity)).mpr kr
  let w:W V:=fun _=>r
  have wn:Nn w:=fun _=>rp.le
  have wm:M w=4/5:=by
    unfold w M massU;simp only[sum_const,card_univ,nsmul_eq_mul]
    change v*(4/(5*v))=4/5;field_simp [vp.ne']
  let A:=shape G tri
  have anti:Separated A p w:=fun i j h=>Or.inl (sep i j h)
  have each(h:K):M (part p w h)≤1/2:=by
    let B:=univ.filter (fun i=>p i=h)
    have sz:(2:ℚ)*(B.card:ℚ)≤ N:=by exact_mod_cast cap h
    have m:M (part p w h)=(B.card:ℚ)*r:=by
      unfold M massU part w;rw[←Finset.sum_filter];simp[B]
    rw[m];have z:=mul_le_mul_of_nonneg_left sz rp.le
    nlinarith only[z,rN]
  obtain ⟨f,box,mf,fee⟩:=SeparatorFifth32.weighted A p wn wm anti each
  let k:=N/2
  let c:ℚ:=2*(k:ℚ)
  have cp:0≤ c:=by unfold c;positivity
  have cN:c≤ N:=by unfold c k;exact_mod_cast Nat.mul_div_le N 2
  let y:W V:=fun i=>c*f i
  have yb:∀i,0≤ y i ∧ y i≤1:=by
    intro i;refine ⟨mul_nonneg cp (box i).1,?_⟩
    have t:=mul_le_mul_of_nonneg_left (box i).2 cp
    have u:=mul_le_mul_of_nonneg_left cN rp.le
    change c*f i≤1;change c*f i≤ c*r at t;nlinarith only[t,u,rN]
  have ym:(∑i,y i)=(k:ℚ):=by
    change M y=(k:ℚ);unfold y;rw[mSc,mf];unfold c;ring
  have ye:e A y≤ c^2/50:=by
    unfold y;rw[eSc];have z:=mul_le_mul_of_nonneg_left fee (sq_nonneg c);linarith
  obtain ⟨S,sk,ed⟩:=SeparatorRound32.exactK G k (Fintype.card V) y (card_le_univ _) yb ym
  have count:(2:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=((∑i∈S,(S.filter (G.Adj i)).card:ℕ):ℚ):=
    by exact_mod_cast SeparatorRound32.two_mul_induce G S
  change F G.Adj y y/2≤ c^2/50 at ye
  change _≤ F G.Adj y y at ed
  have H:50*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤((2:ℚ)*(k:ℚ))^2:=by
    change 50*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ c^2;linarith
  exact ⟨S,sk,by exact_mod_cast H⟩
/-- Returns an ambient vertex set contained in the retained shore U, with a
cost bounded using the even floor order 2 floor(n/2), also when n is odd. -/
theorem avoided (G:SimpleGraph V)(tri:G.CliqueFree 3)(U:Finset V)(p:U→ K)
    (keep:4*Fintype.card V≤5*U.card)
    (sep:∀i j:U,G.Adj i.1 j.1 → p i=p j)
    (cap:∀h,2*pieceCard p h≤ Fintype.card V):
    ∃S:Finset V,S⊆U ∧ S.card=Fintype.card V/2 ∧
        50*(G.induce (S:Set V)).edgeSet.ncard≤(2*(Fintype.card V/2))^2:=by
  classical
  let H:=G.induce (U:Set V)
  have ht:H.CliqueFree 3:=by
    exact SimpleGraph.CliqueFree.comap ⟨(SimpleGraph.Embedding.induce (U:Set V)).toCopy⟩ tri
  have kk:4*Fintype.card V≤5*Fintype.card U:=by simpa using keep
  obtain ⟨T,ts,fee⟩:=inside H ht (Fintype.card V) p kk sep cap
  let emb:U↪V:=Function.Embedding.subtype _
  let S:=T.map emb
  have sub:S⊆U:=by
    intro v hv;obtain ⟨a,_,rfl⟩:=mem_map.mp hv;exact a.2
  have ec:(G.induce (S:Set V)).edgeSet.ncard=(H.induce (T:Set U)).edgeSet.ncard:=by
    have E:2*(G.induce (S:Set V)).edgeSet.ncard=2*(H.induce (T:Set U)).edgeSet.ncard:=by
      rw[SeparatorRound32.two_mul_induce,SeparatorRound32.two_mul_induce]
      unfold S;rw[sum_map];apply sum_congr rfl;intro i _
      rw[filter_map,card_map];rfl
    omega
  exact ⟨S,sub,(card_map _).trans ts,by rwa[ec]⟩
end
end SeparatorGraph32

namespace SeparatorRobustWeight32
open KriveForm32 ShoreForm31 SeparatorParts32 KriveScalar32 Finset
open scoped Classical
noncomputable section
lemma squares {K:Type} [Fintype K](f:K→ℚ)(nn:∀i,0≤ f i)(mass:(∑i,f i)=1)
    (cap:∀i,f i≤3/5): (∑i,f i^2)≤13/25:=by
  classical
  by_cases sm:∀i,f i≤1/2
  · have H:(∑i,f i^2)≤∑i,(1/2)*f i:=by
      apply sum_le_sum;intro i _;have t:=mul_le_mul_of_nonneg_right (sm i) (nn i);nlinarith only[t]
    rw[←mul_sum,mass,mul_one]at H;linarith
  push Not at sm;obtain ⟨j,hi⟩:=sm
  let T:=univ.erase j
  have rest:(∑i∈T,f i)=1-f j:=by
    have H:=sum_erase_add (s:=univ) f (mem_univ j)
    change (∑i∈T,f i)+f j= _ at H;rw[mass]at H;linarith
  have H:(∑i∈T,f i^2)≤∑i∈T,(1-f j)*f i:=by
    apply sum_le_sum;intro i h
    have v:=single_le_sum (fun x (_:x∈T)=>nn x) h
    rw[rest]at v;have t:=mul_le_mul_of_nonneg_right v (nn i);nlinarith only[t]
  rw[←mul_sum,rest]at H
  have allv:=sum_erase_add (s:=univ) (fun i=>f i^2) (mem_univ j)
  change (∑i∈T,f i^2)+f j^2= _ at allv
  have n:=mul_nonneg (sub_nonneg.mpr (cap j)) (show 0≤ f j-2/5 by linarith)
  nlinarith only[H,allv,n]
theorem weighted {V K:Type} [Fintype V] [Fintype K](A:TF V)(p:V→ K){w:W V}
    (nn:Nn w)(wm:M w=1)(sep:Separated A p w)(cap:∀i,M (part p w i)≤3/5):
    Trial A w (3/5) (13/500):=by
  classical
  have S(i:K):=KriveProfile32.scaled A (part p w i) (fun j=>(partBox p nn i j).1) (a:=3/5) (by norm_num) (by norm_num)
  choose g box m fee using S
  refine ⟨join p g,(fun i=>⟨(box (p i) i).1, (box (p i) i).2.trans (partBox p nn _ i).2⟩),?_,?_⟩
  · rw[massJoin p box];simp_rw[m];rw[←mul_sum,massAll p nn,wm,mul_one]
  · rw[energyJoin A p nn sep box]
    have H:(∑i,e A (g i))≤ ∑i,((1/20):ℚ)*(M (part p w i))^2:=by
      apply sum_le_sum;intro i _;have eq:b (3/5)=(1/20:ℚ):=by norm_num[b]
      simpa only[eq] using fee i
    rw[←mul_sum]at H
    have bound:=squares (fun i=>M (part p w i)) (fun i=>mNn (fun j=>(partBox p nn i j).1))
       ((massAll p nn).trans wm) cap
    linarith only[bound,H]
end
end SeparatorRobustWeight32

namespace SeparatorRobustGraph32
open KriveForm32 ShoreForm31 SeparatorParts32 SeparatorGraph32 Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V K:Type} [Fintype V] [Fintype K]
theorem inside (G:SimpleGraph V)(tri:G.CliqueFree 3)(N:ℕ)(p:V→ K)
    (keep:5*N≤6*Fintype.card V)(sep:∀i j,G.Adj i j → p i=p j)
    (cap:∀h,2*pieceCard p h≤ N):
    ∃S:Finset V,S.card=N/2 ∧ 720*(G.induce (S:Set V)).edgeSet.ncard≤13*(2*(N/2))^2:=by
  classical
  by_cases zero:N=0
  · subst N;refine ⟨∅,rfl,?_⟩
    have H:=SeparatorRound32.two_mul_induce G (∅:Finset V)
    simp only[sum_empty]at H;omega
  let v:ℚ:=Fintype.card V
  have vp:0< v:=by unfold v;exact_mod_cast (show 0< Fintype.card V by omega)
  let r:ℚ:=v⁻¹
  have rp:0< r:=inv_pos.mpr vp
  have kr:(5:ℚ)*N≤6*v:=by unfold v;exact_mod_cast keep
  have vr:v*r=1:=mul_inv_cancel₀ vp.ne'
  let w:W V:=fun _=>r
  have wn:Nn w:=fun _=>rp.le
  have wm:M w=1:=by unfold w M massU;simp only[sum_const,card_univ,nsmul_eq_mul];exact vr
  let A:=shape G tri
  have anti:Separated A p w:=fun i j h=>Or.inl (sep i j h)
  have each(h:K):M (part p w h)≤3/5:=by
    let B:=univ.filter (fun i=>p i=h)
    have sz:(2:ℚ)*(B.card:ℚ)≤ N:=by exact_mod_cast cap h
    have m:M (part p w h)=(B.card:ℚ)*r:=by
      unfold M massU part w;rw[←Finset.sum_filter];simp[B]
    rw[m];have z:=mul_le_mul_of_nonneg_right (show 5*(B.card:ℚ)≤3*v by linarith) rp.le
    nlinarith only[z,vr]
  obtain ⟨f,box,mf,fee⟩:=SeparatorRobustWeight32.weighted A p wn wm anti each
  let k:=N/2
  let c:ℚ:=5*(k:ℚ)/3
  have cp:0≤ c:=by unfold c;positivity
  have kN:(2:ℚ)*(k:ℚ)≤ N:=by unfold k;exact_mod_cast Nat.mul_div_le N 2
  have cv:c≤ v:=by unfold c;linarith
  let y:W V:=fun i=>c*f i
  have yb:∀i,0≤ y i ∧ y i≤1:=by
    intro i;refine ⟨mul_nonneg cp (box i).1,?_⟩
    have t:=mul_le_mul_of_nonneg_left (box i).2 cp
    have u:=mul_le_mul_of_nonneg_right cv rp.le
    change c*f i≤1;change c*f i≤ c*r at t;linarith
  have ym:(∑i,y i)=(k:ℚ):=by change M y=_;unfold y;rw[mSc,mf];unfold c;ring
  have ye:e A y≤13*c^2/500:=by
    unfold y;rw[eSc];have z:=mul_le_mul_of_nonneg_left fee (sq_nonneg c);linarith
  obtain ⟨S,sk,ed⟩:=SeparatorRound32.exactK G k (Fintype.card V) y (card_le_univ _) yb ym
  have count:(2:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=((∑i∈S,(S.filter (G.Adj i)).card:ℕ):ℚ):=
    by exact_mod_cast SeparatorRound32.two_mul_induce G S
  change F G.Adj y y/2≤13*c^2/500 at ye
  change _≤ F G.Adj y y at ed
  have H:720*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤13*((2:ℚ)*(k:ℚ))^2:=by
    unfold c at ye;nlinarith only[ed,count,ye]
  exact ⟨S,sk,by exact_mod_cast H⟩
private def within (G:SimpleGraph V)(p:V→ K):SimpleGraph V where
  Adj i j:=G.Adj i j ∧ p i=p j
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
  loopless:=⟨fun i h=>G.loopless.irrefl i h.1⟩
private def defects (G:SimpleGraph V)(U:Finset V)(p:U→ K):ℕ:=
   ((G.induce (U:Set V)) \ within (G.induce (U:Set V)) p).edgeSet.ncard
/- Edge additions can only contribute once. Adapted from the merged Petersen edit transfer. -/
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


theorem edit (G:SimpleGraph V)(tri:G.CliqueFree 3)(U:Finset V)(p:U→ K)
    (keep:5*Fintype.card V ≤ 6*U.card)(cap:∀h,2*pieceCard p h≤ Fintype.card V):
    ∃S:Finset V,S⊆U ∧ S.card=Fintype.card V/2 ∧
        720*(G.induce (S:Set V)).edgeSet.ncard≤13*(2*(Fintype.card V/2))^2+720*defects G U p:=by
  classical
  let H:=G.induce (U:Set V)
  let J:=within H p
  have ht:H.CliqueFree 3:=SimpleGraph.CliqueFree.comap ⟨(SimpleGraph.Embedding.induce (U:Set V)).toCopy⟩ tri
  have jt:J.CliqueFree 3:=ht.anti (fun _ _ h=>h.1)
  have kk:5*Fintype.card V≤6*Fintype.card U:=by simpa using keep
  obtain ⟨T,ts,fee⟩:=inside J jt (Fintype.card V) p kk (fun _ _ ed=>ed.2) cap
  let emb:U↪V:=Function.Embedding.subtype _
  let S:=T.map emb
  have sub:S⊆U:=by intro v hv;obtain ⟨a,_,rfl⟩:=mem_map.mp hv;exact a.2
  have ec:(G.induce (S:Set V)).edgeSet.ncard=(H.induce (T:Set U)).edgeSet.ncard:=by
    have E:2*(G.induce (S:Set V)).edgeSet.ncard=2*(H.induce (T:Set U)).edgeSet.ncard:=by
      rw[SeparatorRound32.two_mul_induce,SeparatorRound32.two_mul_induce]
      unfold S;rw[sum_map];apply sum_congr rfl;intro i _
      rw[filter_map,card_map];rfl
    omega
  have pair:=inducedDiff H J T
  have mono:=induceLe (H\J) T
  change ((H\J).induce (T:Set U)).edgeSet.ncard≤ defects G U p at mono
  exact ⟨S,sub,(card_map _).trans ts,by rw[ec];omega⟩
theorem sparse (G:SimpleGraph V)(tri:G.CliqueFree 3)(U:Finset V)(p:U→ K)
    (keep:5*Fintype.card V≤6*U.card)(cap:∀h,2*pieceCard p h≤ Fintype.card V)
    (few:3600*defects G U p≤7*(Fintype.card V)^2):
    ∃S:Finset V,S⊆U ∧ S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  obtain ⟨S,sub,sz,fee⟩:=edit G tri U p keep cap
  have n:=Nat.pow_le_pow_left (Nat.mul_div_le (Fintype.card V) 2) 2
  exact ⟨S,sub,sz,by omega⟩
end
end SeparatorRobustGraph32

namespace SeparatorTreeActual32
open Finset SimpleGraph SeparatorTreeCentroid32 SeparatorGraph32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
/-- Standard edge coverage axiom for a rooted tree decomposition. The
subtree axiom is the interval/top property in Model. -/
private def covers (T:Model V)(G:SimpleGraph V):Prop:=∀u v,G.Adj u v → ∃z:Path,u∈T.bag z ∧ v∈T.bag z
/-- The selected floor-half avoids the entire centroid bag. -/
theorem smallBags (T:Model V)(G:SimpleGraph V)(tri:G.CliqueFree 3)
    (edges:covers T G)(width:∀c,5*(T.bag c).card≤ Fintype.card V):
    ∃c S,S⊆(T.bag c)ᶜ ∧ S.card=Fintype.card V/2 ∧
        50*(G.induce (S:Set V)).edgeSet.ncard≤(2*(Fintype.card V/2))^2:=by
  obtain ⟨c,sep,cap⟩:=pieces T
  let U:Finset V:=(T.bag c)ᶜ
  let p:=painter T c U
  have kk:4*Fintype.card V≤5*U.card:=by
    have e:=Finset.card_add_card_compl (T.bag c);have h:=width c;unfold U;omega
  have caps (h:↥(labels T.home c)):2*pieceCard p h≤ Fintype.card V:=by
    have e:pieceCard p h=(univ.filter (fun u:↥((T.bag c)ᶜ)=>painter T c (T.bag c)ᶜ u=h)).card:=by
      unfold pieceCard;congr 1;ext u;simp only[mem_filter,mem_univ,true_and];rfl
    rw[e];exact cap h
  obtain ⟨S,sub,sz,fee⟩:=avoided G tri U p kk
    (fun u v hv=>sep u v (edges u v hv)) caps
  exact ⟨c,S,sub,sz,fee⟩
/-- A few edges not covered by the decomposition count as additive edits.
No triangle-freeness of the bag intersection graph or torso is needed. -/
theorem edit (T:Model V)(G H:SimpleGraph V)(tri:G.CliqueFree 3)
    (edges:covers T H)(width:∀c,6*(T.bag c).card≤ Fintype.card V):
    ∃c S,S⊆(T.bag c)ᶜ ∧ S.card=Fintype.card V/2 ∧
        720*(G.induce (S:Set V)).edgeSet.ncard≤13*(2*(Fintype.card V/2))^2+720*(G\H).edgeSet.ncard:=by
  classical
  obtain ⟨c,sep,cap⟩:=pieces T
  let U:Finset V:=(T.bag c)ᶜ
  let p:=painter T c U
  have kk:5*Fintype.card V≤6*U.card:=by
    have e:=Finset.card_add_card_compl (T.bag c);have h:=width c;unfold U;omega
  have caps (h:↥(labels T.home c)):2*pieceCard p h≤ Fintype.card V:=by
    have e:pieceCard p h=(univ.filter (fun u:↥((T.bag c)ᶜ)=>painter T c (T.bag c)ᶜ u=h)).card:=by
      unfold pieceCard;congr 1;ext u;simp only[mem_filter,mem_univ,true_and];rfl
    rw[e];exact cap h
  obtain ⟨S,sub,sz,fee⟩:=SeparatorRobustGraph32.edit G tri U p kk caps
  let A:=G.induce (U:Set V)
  let B:=SeparatorRobustGraph32.within A p
  have inc:A\B≤(G\H).induce (U:Set V):=by
    intro u v huv
    refine ⟨huv.1,?_⟩;intro he;exact huv.2 ⟨huv.1,sep u v (edges u v he)⟩
  have t:=SeparatorRobustGraph32.induceLe (G\H) U
  have s:(A\B).edgeSet.ncard≤((G\H).induce (U:Set V)).edgeSet.ncard:=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono inc)
  change 720*(G.induce (S:Set V)).edgeSet.ncard≤13*(2*(Fintype.card V/2))^2+720*(A\B).edgeSet.ncard at fee
  exact ⟨c,S,sub,sz,by omega⟩
theorem robust (T:Model V)(G H:SimpleGraph V)(tri:G.CliqueFree 3)
    (edges:covers T H)(width:∀c,6*(T.bag c).card≤ Fintype.card V)
    (few:3600*(G\H).edgeSet.ncard≤7*(Fintype.card V)^2):
    ∃c S,S⊆(T.bag c)ᶜ ∧ S.card=Fintype.card V/2 ∧
        50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  obtain ⟨c,S,sub,sz,fee⟩:=edit T G H tri edges width
  have n:=Nat.pow_le_pow_left (Nat.mul_div_le (Fintype.card V) 2) 2
  exact ⟨c,S,sub,sz,by omega⟩
end
end SeparatorTreeActual32

/- An actual tree-decomposition and edit-stability reduction. -/
open Finset SimpleGraph
open scoped Classical
noncomputable section
private def Sparse {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=∃S:Set V,
 2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
private def BalancedEdit {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∃(U:Finset V)(k:ℕ)(p:U→ Fin k),5*Fintype.card V≤6*U.card ∧
 (∀h,2*SeparatorGraph32.pieceCard p h≤ Fintype.card V) ∧
 3600*SeparatorRobustGraph32.defects G U p≤7*(Fintype.card V)^2
/-- The deletion distance uses only edges of G absent from the model graph.
The model need not itself be triangle-free, nor need it be a subgraph. -/
private def TreeEdit {V:Type} [Fintype V](G:SimpleGraph V)(a:ℕ):Prop:=
 ∃(T:SeparatorTreeCentroid32.Model V)(J:SimpleGraph V),
 SeparatorTreeActual32.covers T J ∧ (∀c,a*(T.bag c).card≤ Fintype.card V) ∧
 3600*(G\J).edgeSet.ncard≤7*(Fintype.card V)^2
private def ExactTree {V:Type} [Fintype V](G:SimpleGraph V):Prop:=
 ∃T:SeparatorTreeCentroid32.Model V,SeparatorTreeActual32.covers T G ∧
 (∀c,5*(T.bag c).card≤ Fintype.card V)
private def Done {V:Type} [Fintype V](G:SimpleGraph V):Prop:=
 BalancedEdit G ∨ ExactTree G ∨ TreeEdit G 6
private theorem finish {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
    (cert:Done G):Sparse G:=by
  classical
  have work (S:Finset V)(sz:S.card=Fintype.card V/2)
      (fee:50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2):Sparse G:=by
    exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,sz];omega,fee⟩
  rcases cert with ⟨U,k,p,cap,h,few⟩|⟨T,eq,sz⟩|⟨T,J,cov,sz,few⟩
  · obtain ⟨S,_,s,f⟩:=SeparatorRobustGraph32.sparse G tri U p cap h few
    exact work S s f
  · obtain ⟨c,S,_,s,f⟩:=SeparatorTreeActual32.smallBags T G tri eq sz
    exact work S s (f.trans (Nat.pow_le_pow_left (Nat.mul_div_le (Fintype.card V) 2) 2))
  · obtain ⟨c,S,_,s,f⟩:=SeparatorTreeActual32.robust T G J tri cov sz few
    exact work S s f
/-- The remaining graphs close in edges to a decomposition with bags of
order at most one quarter, but not already covered by the proved cases. -/
def H1 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 →
 TreeEdit G 4 → ¬Done G → Sparse G
/-- The remaining graphs far from every such quarter-order decomposition. -/
def H2 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 →
 ¬TreeEdit G 4 → ¬Done G → Sparse G
theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
  intro near far V inst G bad tri
  classical
  suffices s:Sparse G by obtain ⟨T,b,e⟩:=s;exact (not_lt_of_ge e) (bad T b)
  by_cases out:Done G
  · exact finish G tri out
  by_cases q:TreeEdit G 4
  · exact near V G tri q out
  · exact far V G tri q out
end

end OMA.R_Erdos128_erdos_128_R38
