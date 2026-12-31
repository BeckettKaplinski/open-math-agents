import OMAStatements.S_mo_242171

/-!
# A negative answer to MathOverflow 242171

We argue by contradiction. We use the hypothesis only on finite sets, in
family. The ultrafilters serve two distinct purposes.

* First, localize finds a patch where any finite number of strict input
  tests can be inverted with arbitrarily small image diameters. To get it,
  take limits of the two translated images of each pair of vertically
  separated points. Baire gives a set dense in a ball on which these
  limits have small oscillation. Perturbing finitely many strict tests
  into this set preserves all their signs.
* Second, transfer takes germs over finite sets of labels and precision
  levels. It gives two infinitesimal clusters in the ordered field K.
  Here S x r means that x is finite and its standard part is r.

A tag prescribes two leading coordinates and two perturbations. Away
from incidences its comparison is the sign of a + b + x t. The extra
labels with arbitrary real coordinates calibrate horizontal spacings
using alternating six-cycles. This makes it possible to read a geometric
correction at incidences even if one image cluster is much smaller
than the other.

The identity expand controls the correction for unit circles. The
source uses equal scales. For the target, we treat all scale ratios at
once. Correcting its coordinates gives strict line comparisons. Nine
Pappus triples force determinant signs incompatible with twelve
Grassmann-Plücker identities. These nine triples are the final
obstruction inside the calibrated configuration.
-/

open OMA.S_mo_242171
open Filter ArchimedeanClass Topology
open scoped Classical
noncomputable section
namespace Cap

structure Tag where
  x : ℝ
  a : ℝ
  u : ℝ
  v : ℝ

def pt (x a : ℝ) : Tag := ⟨x,a,0,0⟩
def o := pt 0 0
def e := pt 1 0
def lin (i j : Tag) := i.a + j.a + i.x * j.x
def corr (i j : Tag) := i.v + j.v + i.u * j.x + i.x * j.u -
  3/32 * (i.x ^ 4 * j.x ^ 2 + i.x ^ 2 * j.x ^ 4)
def Wins (i j : Tag) := 0 < lin i j ∨ lin i j = 0 ∧ 0 < corr i j
def Loses (i j : Tag) := lin i j < 0 ∨ lin i j = 0 ∧ corr i j < 0

abbrev Idx := Finset Tag × ℕ
def U : Ultrafilter Idx := Ultrafilter.of atTop
def K := Germ (U : Filter Idx) ℝ
instance : Field K := inferInstanceAs (Field (Germ (U : Filter Idx) ℝ))
instance : LinearOrder K := inferInstanceAs (LinearOrder (Germ (U : Filter Idx) ℝ))
instance : IsStrictOrderedRing K := inferInstanceAs (IsStrictOrderedRing (Germ (U : Filter Idx) ℝ))

def seq (f : Idx → ℝ) : K := (↑f : Germ (U : Filter Idx) ℝ)
def E : ℝ →+*o K where
  toFun r := seq (fun _ => r)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  monotone' _ _ := Germ.const_le_iff.2

theorem seq_lt {f g : Idx → ℝ} : seq f < seq g ↔ ∀ᶠ n in (U : Filter Idx), f n < g n :=
  Germ.coe_lt
theorem seq_le {f g : Idx → ℝ} : seq f ≤ seq g ↔ ∀ᶠ n in (U : Filter Idx), f n ≤ g n :=
  Germ.coe_le
theorem seq_surj : Function.Surjective seq := Quot.exists_rep
theorem Ut : (U : Filter Idx) ≤ atTop := Ultrafilter.of_le (atTop : Filter Idx)
theorem EL {r s : ℝ} : E r < E s ↔ r < s := Germ.const_lt_iff
theorem EP {r : ℝ} : 0 < E r ↔ 0 < r := EL (r := 0)

structure S (x : K) (r : ℝ) : Prop where
  fin : 0 ≤ mk x
  val : stdPart x = r

variable {x y z : K} {r s t : ℝ}

theorem se (r : ℝ) : S (E r) r :=
  ⟨mk_map_nonneg_of_archimedean E r, stdPart_map_real E r⟩
theorem sz : S 0 0 := se 0
theorem so : S 1 1 := se 1
theorem sn (n : ℕ) [n.AtLeastTwo] : S (ofNat(n)) (ofNat(n)) := by
  exact ⟨mk_natCast_nonneg n, stdPart_ofNat n⟩
theorem S.add (h : S x r) (g : S y s) : S (x+y) (r+s) :=
  ⟨(le_min h.fin g.fin).trans (min_le_mk_add ..), (stdPart_add h.fin g.fin).trans (by rw [h.val,g.val])⟩
theorem S.sub (h : S x r) (g : S y s) : S (x-y) (r-s) :=
  ⟨(le_min h.fin g.fin).trans (min_le_mk_sub ..), (stdPart_sub h.fin g.fin).trans (by rw [h.val,g.val])⟩
theorem S.neg (h : S x r) : S (-x) (-r) := by
  simpa using sz.sub h
theorem S.mul (h : S x r) (g : S y s) : S (x*y) (r*s) :=
  ⟨by rw [mk_mul]; exact add_nonneg h.fin g.fin, (stdPart_mul h.fin g.fin).trans (by rw [h.val,g.val])⟩
theorem S.pow (h : S x r) (n : ℕ) : S (x^n) (r^n) := by
  induction n with
  | zero => simpa using so
  | succ n ih => simpa only [pow_succ] using ih.mul h
theorem S.div (h : S x r) (g : S y s) (hs : s ≠ 0) : S (x/y) (r/s) := by
  have hg : ArchimedeanClass.mk y = 0 := by
    by_contra hn
    exact hs (g.val.symm.trans (stdPart_eq_zero.mpr hn))
  simpa only [div_eq_mul_inv] using h.mul
    (show S y⁻¹ s⁻¹ from ⟨by simp [mk_inv,hg], by rw [stdPart_inv,g.val]⟩)
theorem S.le (h : S x r) (g : S y s) (hxy : x ≤ y) : r ≤ s := by
  rw [← h.val, ← g.val]
  exact stdPart_monotoneOn h.fin g.fin hxy
theorem S.lt (h : S x r) (g : S y s) (hrs : r < s) : x < y :=
  lt_of_not_ge fun hy => hrs.not_ge (g.le h hy)
theorem S.pos (h : S x r) (hr : 0 < r) : 0 < x := sz.lt h hr
theorem S.negv (h : S x r) (hr : r < 0) : x < 0 := h.lt sz hr
theorem S.uniq (h : S x r) (g : S x s) : r = s := h.val.symm.trans g.val
theorem S.eq (h : S x r) (he : r = s) : S x s := he ▸ h
theorem S.congr (h : S x r) (he : x = y) : S y r := he ▸ h
theorem sBound (a : S x r) (b : S z t) (h : x ≤ y) (k : y ≤ z) : S y (stdPart y) :=
  ⟨mk_nonneg_of_le_of_le_of_archimedean E
     (((se (r-1)).lt a (by linarith)).le.trans h)
     (k.trans (b.lt (se (t+1)) (by linarith)).le), rfl⟩
theorem squeeze (a : S x r) (b : S z r) (h : x ≤ y) (k : y ≤ z) : S y r := by
  have g := sBound a b h k
  exact g.eq (le_antisymm (g.le b k) (a.le g h))
theorem sBy (hl : ∀ s < r, E s ≤ x) (hr : ∀ s > r, x ≤ E s) : S x r :=
  ⟨mk_nonneg_of_le_of_le_of_archimedean E (hl (r-1) (by linarith)) (hr (r+1) (by linarith)),
   stdPart_eq E hl hr⟩
theorem sAbs (h : S x 0) : S |x| 0 := by
  rcases le_total 0 x with k|k
  · rwa [abs_of_nonneg k]
  · rw [abs_of_nonpos k]
    simpa using h.neg
theorem sSmall (h : ∀ r : ℝ, 0 < r → |x| ≤ E r) : S x 0 := by
  apply sBy
  · intro s hs
    simpa using (abs_le.mp (h (-s) (by linarith))).1
  · exact fun r hr => (abs_le.mp (h r hr)).2

def score {F : Type} [Field F] (x h t k : F) := (1 - (x-t)^2 - (1-h-k)^2) / 2

structure Picture where
  x : Tag → K
  a : Tag → K
  t : Tag → K
  b : Tag → K
  sx : ∀ i, S (x i) 0
  sa : ∀ i, S (a i) 0
  st : ∀ i, S (t i) 0
  sb : ∀ i, S (b i) 0
  xo : x o = 0
  to' : t o = 0
  ao : a o = 0
  win : ∀ i j, Wins i j → score (x i) (a i) (t j) (b j) < 0
  lose : ∀ i j, Loses i j → 0 ≤ score (x i) (a i) (t j) (b j)

structure Side where
  x : Tag → K
  a : Tag → K
  sx : ∀ i, S (x i) 0
  sa : ∀ i, S (a i) 0
  xo : x o = 0

def V (A B : Side) (i j : Tag) := -score (A.x i) (A.a i) (-B.x j) (B.a j)
structure Match (A B : Side) : Prop where
  win : ∀ i j, Wins i j → 0 < V A B i j
  lose : ∀ i j, Loses i j → V A B i j ≤ 0

variable {A B : Side}
theorem Match.flip (h : Match A B) : Match B A := by
  have eq : ∀ i j, V B A i j = V A B j i := by intro i j; unfold V score; ring
  have l : ∀ i j, lin i j = lin j i := by intro i j; unfold lin; ring
  have c : ∀ i j, corr i j = corr j i := by intro i j; unfold corr; ring
  constructor
  · intro i j hij
    rw [eq]
    exact h.win _ _ (by rwa [Wins,l,c] at hij)
  · intro i j hij
    rw [eq]
    exact h.lose _ _ (by rwa [Loses,l,c] at hij)

-- Two opposite cuts witness the order of a pair and of any enclosing pair.
theorem cut {i k p q : Tag} (h : i.x < k.x) (hp : p.x ≤ i.x) (hq : k.x ≤ q.x) :
    ∃ j l : Tag, j.x < l.x ∧ 0 < lin i j ∧ lin k j < 0 ∧ lin i l < 0 ∧ 0 < lin k l ∧
       0 < lin p j ∧ lin q j < 0 ∧ lin p l < 0 ∧ 0 < lin q l := by
  let r := (|i.a|+|k.a|+|p.a|+|q.a|+1) * 2 / (k.x-i.x)
  have rp : 0 < r := div_pos (by positivity) (sub_pos.mpr h)
  have eq : r * (k.x-i.x) = (|i.a|+|k.a|+|p.a|+|q.a|+1) * 2 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
  refine ⟨pt (-r) ((i.x+k.x)*r/2),pt r (-((i.x+k.x)*r/2)),?_⟩
  have hi := abs_le.mp (le_refl |i.a|)
  have hk := abs_le.mp (le_refl |k.a|)
  have hj := abs_le.mp (le_refl |p.a|)
  have hl := abs_le.mp (le_refl |q.a|)
  have h1 := mul_le_mul_of_nonneg_right hp rp.le
  have h2 := mul_le_mul_of_nonneg_right hq rp.le
  dsimp only [pt,lin]
  refine ⟨by linarith, ?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

def slope (A : Side) (i k : Tag) := (A.a k-A.a i)/(A.x k-A.x i)
def bd (A B : Side) (i k j : Tag) :=
  ((A.x k+A.x i)/2+B.x j) / (1-(A.a k+A.a i)/2-B.a j)

theorem bdS (A B : Side) (i k j : Tag) : S (bd A B i k j) 0 := by
  have g := ((((A.sx k).add (A.sx i)).div (sn 2) (by norm_num)).add (B.sx j)).div
    ((so.sub (((A.sa k).add (A.sa i)).div (sn 2) (by norm_num))).sub (B.sa j)) (by norm_num)
  exact g.eq (by norm_num)

theorem compareBd (A B : Side) (i k j : Tag) :
    V A B i j < V A B k j ↔ A.a k-A.a i < (A.x k-A.x i)*bd A B i k j := by
  have h := ((so.sub (((A.sa k).add (A.sa i)).div (sn 2) (by norm_num))).sub (B.sa j)).pos
    (by norm_num)
  unfold bd
  rw [← mul_div_assoc,lt_div_iff₀ h]
  unfold V score
  constructor <;> intro H <;> linarith only [H]

theorem Match.steep (h : Match A B) {i k : Tag} (hik : i.x < k.x) :
    A.x i ≠ A.x k ∧ S (slope A i k) 0 := by
  obtain ⟨j,l,_,ji,jk,li,lk,_⟩ := cut hik le_rfl le_rfl
  have h1 := (compareBd A B k i j).mp ((h.lose k j (.inl jk)).trans_lt (h.win i j (.inl ji)))
  have h2 := (compareBd A B i k l).mp ((h.lose i l (.inl li)).trans_lt (h.win k l (.inl lk)))
  have h3 : (A.x k-A.x i)*bd A B k i j < A.a k-A.a i := by linarith only [h1]
  unfold slope
  rcases lt_trichotomy (A.x i) (A.x k) with H|H|H
  · exact ⟨H.ne,squeeze (bdS A B k i j) (bdS A B i k l)
      ((lt_div_iff₀ (sub_pos.mpr H)).mpr (by rwa [mul_comm])).le
      ((div_lt_iff₀ (sub_pos.mpr H)).mpr (by rwa [mul_comm])).le⟩
  · rw [H] at h2 h3
    simp only [sub_self,zero_mul] at h2 h3
    exact (h2.not_ge h3.le).elim
  · exact ⟨H.ne',squeeze (bdS A B i k l) (bdS A B k i j)
      ((lt_div_iff_of_neg (sub_neg.mpr H)).mpr (by rwa [mul_comm])).le
      ((div_lt_iff_of_neg (sub_neg.mpr H)).mpr (by rwa [mul_comm])).le⟩

def err (A B : Side) (i k j l : Tag) := 1 + slope A i k * slope B j l
theorem Match.errS (h : Match A B) {i k j l : Tag} (hik : i.x < k.x) (hjl : j.x < l.x) :
    S (err A B i k j l) 1 :=
  (so.add ((h.steep hik).2.mul (h.flip.steep hjl).2)).eq (by norm_num)
theorem Match.mix (h : Match A B) {i k j l : Tag} (hik : i.x < k.x) (hjl : j.x < l.x) :
    (A.x k-A.x i)*(B.x l-B.x j)*err A B i k j l =
    V A B i j + V A B k l - V A B i l - V A B k j := by
  have ha := sub_ne_zero.mpr (h.steep hik).1.symm
  have hb := sub_ne_zero.mpr (h.flip.steep hjl).1.symm
  unfold err slope
  rw [mul_add,mul_one,mul_mul_mul_comm (A.x k-A.x i) (B.x l-B.x j),
    mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb]
  unfold V score
  ring

theorem Match.agree (h : Match A B) {i k j l : Tag} (hik : i.x < k.x) (hjl : j.x < l.x)
    (ji : 0 < lin i j) (jk : lin k j < 0) (li : lin i l < 0) (lk : 0 < lin k l) :
    A.x i < A.x k ↔ B.x j < B.x l := by
  have p : 0 < (A.x k-A.x i)*(B.x l-B.x j)*err A B i k j l := by
    rw [h.mix hik hjl]
    linarith only [h.win _ _ (.inl ji),h.win _ _ (.inl lk),h.lose _ _ (.inl li),h.lose _ _ (.inl jk)]
  have q := pos_of_mul_pos_left p ((h.errS hik hjl).pos zero_lt_one).le
  rw [← sub_pos (a := A.x k), ← sub_pos (a := B.x l)]
  exact ⟨fun g => pos_of_mul_pos_right q g.le, fun g => pos_of_mul_pos_left q g.le⟩

theorem Match.direction (h : Match A B) {i k : Tag} (hik : i.x < k.x) :
    A.x i < A.x k ↔ A.x o < A.x e := by
  let p := pt (min i.x 0) 0
  let q := pt (max k.x 1) 0
  have go : ∀ u v : Tag, u.x < v.x → p.x ≤ u.x → v.x ≤ q.x →
      (A.x u < A.x v ↔ A.x p < A.x q) := by
    intro u v huv h1 h2
    obtain ⟨j,l,hjl,a,b,c,d,f,g,m,n⟩ := cut huv h1 h2
    exact (h.agree huv hjl a b c d).trans (h.agree (lt_of_le_of_lt h1 (huv.trans_le h2)) hjl f g m n).symm
  exact (go i k hik (min_le_left ..) (le_max_left ..)).trans
    (go o e zero_lt_one (min_le_right ..) (le_max_right ..)).symm

def Inc (f : Tag → K) := ∀ ⦃i k : Tag⦄, i.x < k.x → f i < f k
def Link (f g : Tag → K) := ∀ (i k m j l n : Tag), i.x < k.x → k.x < m.x →
  j.x < l.x → l.x < n.x → (m.x-k.x)*(l.x-j.x) < (k.x-i.x)*(n.x-l.x) →
  ∀ q : ℝ, 1 < q →
    (f m-f k)*(g l-g j) ≤ E q * ((f k-f i)*(g n-g l))

-- The six signed entries cancel the row and column heights. The remaining
-- inequality compares the ratios of consecutive gaps on the two axes.
theorem six {x y z a b c : ℝ} (h : (z-y)*(b-a) < (y-x)*(c-b)) :
    ∃ u v w p q r : ℝ,
      0 < lin (pt x u) (pt b q) ∧ 0 < lin (pt y v) (pt c r) ∧ 0 < lin (pt z w) (pt a p) ∧
      lin (pt x u) (pt c r) < 0 ∧ lin (pt y v) (pt a p) < 0 ∧ lin (pt z w) (pt b q) < 0 := by
  let d := ((y-x)*(c-b) - (z-y)*(b-a))/6
  let r := -d-x*c
  let v := d-r-y*c
  let p := -d-v-y*a
  refine ⟨0,v,d-p-z*a,p,d-x*b,r,?_⟩
  dsimp only [lin,pt,p,v,r,d]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem wiggle {x y z a b c : ℝ} (xy : x < y) (bc : b < c)
    (h : (z-y)*(b-a) < (y-x)*(c-b)) :
    ∃ d : ℝ, 0 < d ∧ x+d < y-d ∧ b+d < c-d ∧
      (z+d-(y-d))*(b+d-(a-d)) < (y-d-(x+d))*(c-d-(b+d)) := by
  have p : ∀ᶠ d : ℝ in 𝓝 0, x+d < y-d := by
    apply ContinuousAt.eventually_lt <;> first | fun_prop | simpa using xy
  have q : ∀ᶠ d : ℝ in 𝓝 0, b+d < c-d := by
    apply ContinuousAt.eventually_lt <;> first | fun_prop | simpa using bc
  have r : ∀ᶠ d : ℝ in 𝓝 0, (z+d-(y-d))*(b+d-(a-d)) < (y-d-(x+d))*(c-d-(b+d)) := by
    apply ContinuousAt.eventually_lt <;> first | fun_prop | simpa using h
  exact (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d)
    ((p.and (q.and r)).filter_mono nhdsWithin_le_nhds)).exists

theorem Match.link (h : Match A B) (ha : Inc A.x) (hb : Inc B.x) : Link A.x B.x := by
  intro i k m j l n hik hkm hjl hln hcmp s hs
  obtain ⟨d,hd,a,b,c⟩ := wiggle hik hln hcmp
  obtain ⟨u,v,w,p,q,r,j1,j2,j3,j4,j5,j6⟩ := six c
  let I := pt (i.x+d) u
  let M := pt (m.x+d) w
  let Y := pt (k.x-d) v
  let J := pt (j.x-d) p
  let L := pt (l.x+d) q
  let N := pt (n.x-d) r
  have ii : i.x < I.x := lt_add_of_pos_right _ hd
  have yy : Y.x < k.x := sub_lt_self _ hd
  have mm : m.x < M.x := lt_add_of_pos_right _ hd
  have jj : J.x < j.x := sub_lt_self _ hd
  have ll : l.x < L.x := lt_add_of_pos_right _ hd
  have nn : N.x < n.x := sub_lt_self _ hd
  have iy : I.x < Y.x := a
  have ym := yy.trans (hkm.trans mm)
  have jl := jj.trans (hjl.trans ll)
  have ln : L.x < N.x := b
  have t : (A.x M-A.x Y)*(B.x L-B.x J)*err A B Y M J L <
      (A.x Y-A.x I)*(B.x N-B.x L)*err A B I Y L N := by
    rw [h.mix ym jl, h.mix iy ln]
    linarith only [h.win I L (.inl j1), h.win Y N (.inl j2), h.win M J (.inl j3),
      h.lose I N (.inl j4),h.lose Y J (.inl j5),h.lose M L (.inl j6)]
  have g := (h.errS iy ln).lt ((se s).mul (h.errS ym jl)) (by simpa using hs)
  have s0 := EP.mpr (zero_lt_one.trans hs)
  calc
    _ ≤ (A.x M-A.x Y)*(B.x L-B.x J) :=
      mul_le_mul (sub_le_sub (ha mm).le (ha yy).le) (sub_le_sub (hb ll).le (hb jj).le)
        (sub_nonneg.mpr (hb hjl).le) (sub_nonneg.mpr (ha ym).le)
    _ ≤ E s * ((A.x Y-A.x I)*(B.x N-B.x L)) := by
      apply le_of_mul_le_mul_right _ ((h.errS ym jl).pos zero_lt_one)
      refine t.le.trans ?_
      rw [mul_assoc (E s),mul_left_comm (E s)]
      exact mul_le_mul_of_nonneg_left g.le
        (mul_nonneg (sub_nonneg.mpr (ha iy).le) (sub_nonneg.mpr (hb ln).le))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (sub_le_sub (ha yy).le (ha ii).le) (sub_le_sub (hb nn).le (hb ll).le)
        (sub_nonneg.mpr (hb ln).le) (sub_nonneg.mpr (ha hik).le)) s0.le

variable {f g : Tag → K}
def Strong (f : Tag → K) (L : K) :=
  ∀ i k m : Tag, i.x < k.x → k.x < m.x → m.x-k.x < k.x-i.x →
    L*(f m-f k) ≤ f k-f i

-- Split the two gaps into four decreasing gaps. A uniform lower bound
-- on each of the adjacent ratios then squares on the original pair.
theorem Strong.square {L : K} (h : Strong f L) (hp : 0 ≤ L) : Strong f (L*L) := by
  intro i k m a b c
  obtain ⟨d,hd,h1,h2⟩ : ∃ d : ℝ, 0 < d ∧ 4*d < k.x-i.x-(m.x-k.x) ∧ 2*d < m.x-k.x := by
    obtain ⟨d,hd,hd'⟩ := exists_between
      (show 0 < min ((k.x-i.x-(m.x-k.x))/4) ((m.x-k.x)/2) from lt_min (by linarith) (by linarith))
    exact ⟨d,hd,by linarith [(lt_min_iff.mp hd').1],by linarith [(lt_min_iff.mp hd').2]⟩
  let p := pt ((i.x+k.x)/2+d) 0
  let q := pt ((k.x+m.x)/2+d) 0
  have ip : i.x < p.x := by dsimp [p,pt]; linarith
  have pk : p.x < k.x := by dsimp [p,pt]; linarith
  have kq : k.x < q.x := by dsimp [q,pt]; linarith
  have qm : q.x < m.x := by dsimp [q,pt]; linarith
  have h3 := h i p k ip pk (by dsimp [p,pt]; linarith)
  have h4 := h p k q pk kq (by dsimp [p,q,pt]; linarith)
  have h5 := h k q m kq qm (by dsimp [q,pt]; linarith)
  linarith only [h3,h4,mul_le_mul_of_nonneg_left h4 hp,mul_le_mul_of_nonneg_left h5 hp]

-- A visibly distorted midpoint would give a growing family of lower
-- bounds. The fixed quadruple 0,4,7,9 gives the opposite inequality.
theorem mid_up (F : Inc f) (G : Inc g) (u : Link f g) (v : Link g f)
    {j l n : Tag} (a : j.x < l.x) (b : l.x < n.x) (c : l.x-j.x = n.x-l.x)
    (r : ℝ) (hr : 1 < r) : g l-g j ≤ E r * (g n-g l) := by
  obtain ⟨q,hq,hqr⟩ : ∃ q : ℝ, 1 < q ∧ q*q < r :=
    (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < q)
      (show ∀ᶠ q : ℝ in 𝓝[>] 1, q*q < r from
        (show ContinuousAt (fun x : ℝ => x*x) 1 by fun_prop).eventually_lt continuousAt_const
          (by simpa using hr) |>.filter_mono nhdsWithin_le_nhds)).exists
  have q1 : 1 < E q := EL.mpr hq
  have qp := zero_lt_one.trans q1
  have ga := sub_pos.mpr (G a)
  have gb := sub_pos.mpr (G b)
  let L := (g l-g j)/(E q*(g n-g l))
  have lp : 0 < L := div_pos ga (mul_pos qp gb)
  by_contra! wrong
  have lq : E q < L := by
    apply (lt_div_iff₀ (mul_pos qp gb)).mpr
    rw [← mul_assoc,← map_mul]
    exact (mul_lt_mul_of_pos_right (EL.mpr hqr) gb).trans wrong
  have hh : Strong f L := by
    intro i k m ik km cmp
    rw [show L = _ from (rfl : L = (g l-g j)/(E q*(g n-g l))),div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos qp gb)]
    have H := u i k m j l n ik km a b (by rw [c]; exact mul_lt_mul_of_pos_right cmp (sub_pos.mpr b)) q hq
    linarith only [H]
  have iter : ∀ z : ℕ, Strong f (E q ^ z * L) := by
    intro z
    induction z with
    | zero => simpa using hh
    | succ z ih =>
      have p := mul_pos (pow_pos qp z) lp
      have pq : E q ≤ E q ^ z * L := lq.le.trans (le_mul_of_one_le_left lp.le (one_le_pow₀ q1.le))
      intro i k m a' b' c'
      apply le_trans _ (ih.square p.le i k m a' b' c')
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (F b').le)
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_right pq p.le
  let i := pt 0 0
  let k := pt 4 0
  let m := pt 7 0
  let w := pt 9 0
  have ik : i.x < k.x := by norm_num [i,k,pt]
  have km : k.x < m.x := by norm_num [k,m,pt]
  have mw : m.x < w.x := by norm_num [m,w,pt]
  have hmw : f w-f m ≤ f m-f k :=
    (le_mul_of_one_le_left (sub_nonneg.mpr (F mw).le) (q1.le.trans lq.le)).trans
      (hh k m w km mw (by norm_num [k,m,w,pt]))
  have H := v j l n i k w a b ik (km.trans mw)
    (by rw [c]
        exact mul_lt_mul_of_pos_left (by norm_num [i,k,w,pt]) (sub_pos.mpr b)) q hq
  obtain ⟨z,hz⟩ := pow_unbounded_of_one_lt (2*q*q) hq
  have hz' : 2*E q*E q < E q ^ z := by simpa only [map_mul,map_ofNat,map_pow] using EL.mpr hz
  have hl := iter z i k m ik km (by norm_num [i,k,m,pt])
  have eq : L * (E q*(g n-g l)) = g l-g j := div_mul_cancel₀ _ (mul_pos qp gb).ne'
  have hb : E q ^ z * L * (f m-f k) ≤ E q * (E q * L) * (2 * (f m-f k)) := by
    apply hl.trans
    apply le_of_mul_le_mul_left _ gb
    apply H.trans
    rw [← eq]
    linarith only [mul_le_mul_of_nonneg_left hmw (mul_pos qp (mul_pos lp (mul_pos qp gb))).le]
  exact (not_lt_of_ge hb) (by
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hz' lp) (sub_pos.mpr (F km))])

def rev (i : Tag) : Tag := ⟨-i.x,i.a,i.u,i.v⟩
def flipX (f : Tag → K) (i : Tag) := -f (rev i)
theorem Inc.rev (h : Inc f) : Inc (flipX f) := by
  intro i k a
  exact neg_lt_neg (h (show (Cap.rev k).x < (Cap.rev i).x from neg_lt_neg a))
theorem Link.rev (h : Link g f) : Link (flipX f) (flipX g) := by
  intro i k m j l n a b c d e' q hq
  have H := h (Cap.rev n) (Cap.rev l) (Cap.rev j) (Cap.rev m) (Cap.rev k) (Cap.rev i)
    (neg_lt_neg d) (neg_lt_neg c) (neg_lt_neg b) (neg_lt_neg a)
    (by dsimp [Cap.rev]; linarith only [e']) q hq
  unfold flipX
  linarith only [H]
theorem midpoint (F : Inc f) (G : Inc g) (u : Link f g) (v : Link g f)
    {j l n : Tag} (a : j.x < l.x) (b : l.x < n.x) (c : l.x-j.x = n.x-l.x) :
    S ((g l-g j)/(g n-g l)) 1 := by
  have pg := sub_pos.mpr (G b)
  apply sBy
  · intro s hs
    by_cases h : s ≤ 0
    · exact (show E s ≤ 0 by simpa using E.monotone' h).trans (div_pos (sub_pos.mpr (G a)) pg).le
    have hp := lt_of_not_ge h
    have H := mid_up F.rev G.rev v.rev u.rev (j:=rev n) (l:=rev l) (n:=rev j)
      (neg_lt_neg b) (neg_lt_neg a) (by dsimp [rev]; linarith only [c]) s⁻¹ ((one_lt_inv₀ hp).mpr hs)
    have rr : ∀ i, rev (rev i) = i := by intro i; simp [rev]
    simp only [flipX,rr] at H
    change -g l - -g n ≤ E s⁻¹ * (-g j - -g l) at H
    change -g l - -g n ≤ (E s)⁻¹ * (-g j - -g l) at H
    rw [← div_eq_inv_mul,le_div_iff₀ (EP.mpr hp)] at H
    rw [le_div_iff₀ pg]
    linarith only [H]
  · intro s hs
    exact (div_le_iff₀ pg).mpr (mid_up F G u v a b c s hs)

def axis (x : ℝ) := pt x 0
theorem steps (F : Inc f) (G : Inc g) (u : Link f g) (v : Link g f) (g0 : g o = 0)
    (d : ℝ) (hd : 0 < d) (n : ℕ) : S (g (axis (n*d)) / g (axis d)) n := by
  have hp : 0 < g (axis d) := g0 ▸ G (show o.x < (axis d).x from hd)
  let p (k : ℕ) := axis (k*d)
  have inc : ∀ k : ℕ, (p k).x < (p (k+1)).x := by
    intro k
    dsimp [p,axis,pt]
    push_cast
    linarith
  have d0 : g (p 0) = 0 := by simpa [p,axis] using (show g (axis 0) = 0 from g0)
  have d1 : g (p 1) = g (axis d) := by simp [p]
  have step : ∀ k : ℕ, S ((g (p (k+1))-g (p k))/g (axis d)) 1 := by
    intro k
    induction k with
    | zero => simpa only [zero_add,d0,d1,sub_zero,div_self hp.ne'] using so
    | succ k ih =>
      have z := midpoint F G u v (inc k) (inc (k+1)) (by
        dsimp [p,axis,pt]
        push_cast
        ring)
      have h1 := sub_ne_zero.mpr (G (inc k)).ne'
      have h2 := sub_ne_zero.mpr (G (inc (k+1))).ne'
      exact ((ih.div z one_ne_zero).eq (by norm_num : (1:ℝ)/1 = 1)).congr (by field_simp)
  change S (g (p n) / g (axis d)) n
  induction n with
  | zero => rw [d0,zero_div,Nat.cast_zero]; exact sz
  | succ n ih =>
    exact ((ih.add (step n)).eq (Nat.cast_succ n).symm).congr (by ring)

theorem stepsZ (F : Inc f) (G : Inc g) (u : Link f g) (v : Link g f) (g0 : g o = 0)
    (d : ℝ) (hd : 0 < d) (n : ℤ) : S (g (axis (n*d)) / g (axis d)) n := by
  rcases n with n|n
  · simpa using steps F G u v g0 d hd n
  have pg : 0 < g (axis d) := g0 ▸ G (show o.x < (axis d).x from hd)
  have h := midpoint F G u v (j:=axis (-d)) (l:=o) (n:=axis d)
    (by change -d < 0; linarith) hd (by change 0 - -d = d - 0; ring)
  rw [g0,zero_sub,sub_zero,neg_div] at h
  have hn : g (axis (-d)) < 0 := g0 ▸ G (show (axis (-d)).x < o.x from neg_lt_zero.mpr hd)
  have t := steps F.rev G.rev v.rev u.rev (by simpa [flipX,rev,o,pt] using g0) d hd (n+1)
  have a : ∀ r, flipX g (axis r) = -g (axis (-r)) := by intro r; rfl
  simp only [a,neg_div_neg_eq] at t
  have j := t.mul h.neg
  rw [neg_neg,div_mul_div_cancel₀ hn.ne] at j
  simp [Int.cast_negSucc] at j ⊢
  rw [show ((-1 + -(n:ℝ)) * d) = -(((n:ℝ) + 1)*d) by ring]
  exact j

-- Equal steps determine the standard parts at rational coordinates.
-- Order then determines the standard part for every label.
theorem calibrate (F : Inc f) (G : Inc g) (u : Link f g) (v : Link g f) (g0 : g o = 0)
    (i : Tag) : S (g i / g e) i.x := by
  have gp : 0 < g e := g0 ▸ G (show o.x < e.x from zero_lt_one)
  have rat : ∀ q : ℚ, S (g (axis q) / g e) q := by
    intro q
    have hd : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
    have a := stepsZ F G u v g0 _ (inv_pos.mpr hd) q.num
    have b := steps F G u v g0 _ (inv_pos.mpr hd) q.den
    have t := a.div b hd.ne'
    have p : 0 < g (axis (q.den:ℝ)⁻¹) :=
      g0 ▸ G (show o.x < (axis (q.den:ℝ)⁻¹).x from inv_pos.mpr hd)
    rw [mul_inv_cancel₀ hd.ne',div_div_div_cancel_right₀ p.ne',← div_eq_mul_inv,← Rat.cast_def] at t
    exact t
  apply sBy
  · intro r hr
    obtain ⟨q,hq,hqi⟩ := exists_rat_btwn hr
    exact ((se r).lt (rat q) hq).le.trans (div_le_div_of_nonneg_right
      (G (show (axis q).x < i.x from hqi)).le gp.le)
  · intro r hr
    obtain ⟨q,hq,hqi⟩ := exists_rat_btwn hr
    exact (div_le_div_of_nonneg_right (G (show i.x < (axis q).x from hq)).le gp.le).trans
      ((rat q).lt (se r) hqi).le

theorem Vsym (A B : Side) (i j : Tag) : V A B i j = V B A j i := by
  unfold V score
  ring

structure Fit (A B : Side) : Prop extends Match A B where
  p : 0 < A.x e
  q : 0 < B.x e
  xa : ∀ i, S (A.x i / A.x e) i.x
  xb : ∀ i, S (B.x i / B.x e) i.x

theorem Match.fit (h : Match A B) (p : A.x o < A.x e) : Fit A B := by
  have F : Inc A.x := fun _ _ hik => (h.direction hik).mpr p
  obtain ⟨j,l,hjl,a,b,c,d,_⟩ := cut (show o.x < e.x from zero_lt_one) le_rfl le_rfl
  have q := (h.flip.direction hjl).mp ((h.agree zero_lt_one hjl a b c d).mp p)
  have G : Inc B.x := fun _ _ hik => (h.flip.direction hik).mpr q
  exact ⟨h,A.xo ▸ p,B.xo ▸ q,
    calibrate G F (h.flip.link G F) (h.link F G) A.xo,
    calibrate F G (h.link F G) (h.flip.link G F) B.xo⟩

theorem Fit.swap (h : Fit A B) : Fit B A := ⟨h.toMatch.flip,h.q,h.p,h.xb,h.xa⟩

theorem Fit.shallow (h : Fit A B) (i : Tag) : S ((A.a i-A.a o) / A.x e) 0 := by
  have aux : ∀ j k : Tag, j.x ≠ k.x → S ((A.a k-A.a j) / A.x e) 0 := by
    have aux' : ∀ j k : Tag, j.x < k.x → S ((A.a k-A.a j) / A.x e) 0 := by
      intro j k hj
      have t := h.toMatch.steep hj
      have d := t.2.mul ((h.xa k).sub (h.xa j))
      rw [slope,← sub_div,div_mul_div_cancel₀ (sub_ne_zero.mpr t.1.symm),zero_mul] at d
      exact d
    intro j k hj
    rcases lt_or_gt_of_ne hj with g|g
    · exact aux' _ _ g
    · exact ((aux' _ _ g).neg.eq neg_zero).congr (by ring)
  by_cases j : i.x = o.x
  · have a := aux o e zero_lt_one.ne
    have b := aux i e (by rw [j]; exact zero_lt_one.ne)
    have t := a.sub b
    exact (t.eq (sub_zero _)).congr (by ring)
  · exact aux o i (Ne.symm j)

def den (A B : Side) := A.x e * B.x e
def Q (A B : Side) (i j : Tag) := V A B i j / den A B

theorem Fit.mixS (h : Fit A B) (i j : Tag) :
    S (Q A B i j - Q A B i o - Q A B o j + Q A B o o) (i.x*j.x) := by
  have u := ((h.xa i).mul (h.xb j)).add
    ((h.shallow i).mul (h.swap.shallow j))
  apply (u.eq (by ring : i.x*j.x+0*0 = i.x*j.x)).congr
  unfold Q V score den
  rw [A.xo,B.xo]
  ring

theorem Fit.diff (h : Fit A B) {i k : Tag} (hik : i.x ≠ k.x) :
    S (Q A B i o - Q A B k o) (i.a-k.a) := by
  have dd := mul_pos h.p h.q
  have aux : ∀ r : ℝ, ∃ j : Tag, lin i j = (i.a-k.a-r)/2 ∧ lin k j = -(i.a-k.a-r)/2 ∧
      S (Q A B i o - Q A B k o - (Q A B i j-Q A B k j)) r := by
    intro r
    let t := -r/(i.x-k.x)
    have ht : (i.x-k.x)*t = -r := mul_div_cancel₀ _ (sub_ne_zero.mpr hik)
    let j := pt t (-(i.a+k.a+(i.x+k.x)*t)/2)
    refine ⟨j,by dsimp [lin,j,pt]; linarith, by dsimp [lin,j,pt]; linarith,?_⟩
    exact (((h.mixS k j).sub (h.mixS i j)).eq (by change k.x*t-i.x*t = r; linarith)).congr (by ring)
  apply sBy
  · intro r hr
    obtain ⟨s,hs,hst⟩ := exists_between hr
    obtain ⟨j,hi,hk,g⟩ := aux s
    have a : 0 < Q A B i j := div_pos (h.win _ _ (.inl (by linarith))) dd
    have b : Q A B k j ≤ 0 := div_nonpos_of_nonpos_of_nonneg (h.lose _ _ (.inl (by linarith))) dd.le
    linarith only [a,b,(se r).lt g hs]
  · intro r hr
    obtain ⟨s,hs,hst⟩ := exists_between hr
    obtain ⟨j,hi,hk,g⟩ := aux s
    have a : 0 < Q A B k j := div_pos (h.win _ _ (.inl (by linarith))) dd
    have b : Q A B i j ≤ 0 := div_nonpos_of_nonpos_of_nonneg (h.lose _ _ (.inl (by linarith))) dd.le
    linarith only [a,b,g.lt (se r) hst]

theorem Fit.axisS (h : Fit A B) (i : Tag) : S (Q A B i o-Q A B o o) i.a := by
  by_cases u : i.x = o.x
  · have a := h.diff (i:=i) (k:=e) (by rw [u]; exact zero_lt_one.ne)
    have b := h.diff (i:=o) (k:=e) zero_lt_one.ne
    exact ((a.sub b).eq (by change i.a-0-(0-0) = _; ring)).congr (by ring)
  · exact (h.diff u).eq (sub_zero _)

theorem Fit.center (h : Fit A B) : S (Q A B o o) 0 := by
  have dd := mul_pos h.p h.q
  apply sBy
  · intro r hr
    have a := h.axisS (pt 0 (-r/2))
    have b : 0 < Q A B (pt 0 (-r/2)) o := div_pos
      (h.win _ _ (.inl (by dsimp [lin,pt,o]; linarith))) dd
    have c := a.lt (se (-r)) (by change -r/2 < -r; linarith)
    rw [map_neg] at c
    linarith only [b,c]
  · intro r hr
    have a := h.axisS (pt 0 (-r/2))
    have b : Q A B (pt 0 (-r/2)) o ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (h.lose _ _ (.inl (by dsimp [lin,pt,o]; linarith))) dd.le
    have c := (se (-r)).lt a (by change -r < -r/2; linarith)
    rw [map_neg] at c
    linarith only [b,c]

theorem Fit.allS (h : Fit A B) (i j : Tag) : S (Q A B i j) (lin i j) := by
  have t := h.swap.axisS j
  unfold Q den at t
  rw [Vsym B A j o,Vsym B A o o,mul_comm (B.x e)] at t
  change S (Q A B o j - Q A B o o) j.a at t
  exact (((((h.mixS i j).add (h.axisS i)).add t).add h.center).eq
    (by unfold lin; ring)).congr (by ring)

theorem rootK {z : K} (h : S z 1) : ∃ y : K, y^2 = z ∧ S y 1 := by
  obtain ⟨f,rfl⟩ := seq_surj z
  let y := seq (fun i => Real.sqrt (f i))
  have p : 0 ≤ y := seq_le.mpr (Eventually.of_forall fun i => Real.sqrt_nonneg (f i))
  have e' : y^2 = seq f := by
    have a : ∀ᶠ i in (U : Filter Idx), 0 < f i := seq_lt.mp (h.pos zero_lt_one)
    rw [sq]
    apply Germ.coe_eq.mpr
    filter_upwards [a] with i hi
    exact Real.mul_self_sqrt hi.le
  have b := sBound sz (sn 2) p (show y ≤ 2 by nlinarith [h.lt (sn 2) (by norm_num)])
  have a := (b.pow 2).congr e'
  have q := a.uniq h
  exact ⟨y,e', b.eq (by nlinarith [sz.le b p])⟩

structure Coord where
  x : K
  h : K
  y : K
  u : K
  a : K
  c : K

-- p.y is the rise of the unit circle at p.x. The scale R normalizes
-- the slope, and k normalizes the inward offset from the circle.
structure Valid (R k : K) (p : Coord) (x a : ℝ) : Prop where
  sy : S p.y 0
  su : S p.u x
  sa : S p.a a
  sc : S p.c (x^2/2)
  xx : p.x = (1-p.y)*R*p.u
  hh : p.h = p.y+k*p.a
  yy : p.y = (1-p.y)*R^2*p.c
  circ : p.x^2 = p.y*(2-p.y)
  ident : p.c*(2+R^2*p.c) = p.u^2

theorem Fit.mkCoord (h : Fit A B) (oB : S (B.a o / den A B) 0) (i : Tag) :
    ∃ p : Coord, p.x = A.x i ∧ p.h = A.a i ∧ Valid (A.x e) (den A B) p i.x (-i.a) := by
  let R := A.x e
  let k := den A B
  let x := A.x i
  let v := A.a i
  let b := B.a o
  have rp : 0 < R := h.p
  have kp : 0 < k := mul_pos h.p h.q
  have sx : S x 0 := A.sx i
  have sv : S v 0 := A.sa i
  have sb : S b 0 := B.sa o
  obtain ⟨w,hw,sw⟩ := rootK ((so.sub (sx.pow 2)).eq (by norm_num))
  let y := 1-w
  have sy : S y 0 := (so.sub sw).eq (by ring)
  have cy : x^2 = y*(2-y) := by dsimp [y]; linarith only [hw]
  have d := so.sub sy
  have dp := d.pos (by norm_num)
  let u := x/R/(1-y)
  have su : S u i.x := ((h.xa i).div d (by norm_num)).eq (by ring)
  let a := (v-y)/k
  have gh : S (-(score x v 0 b) / k) i.a := by
    have j := h.allS i o
    unfold Q V at j
    rw [B.xo,neg_zero] at j
    exact j.eq (by simp [lin,o,pt])
  have hz := so.sub (((sv.add sb).add sy).div (sn 2) (by norm_num))
  have zp := hz.pos (by norm_num)
  have he : -(score x v 0 b) = -(v+b-y) * (1-(v+b+y)/2) := by
    unfold score
    linarith only [cy]
  have sa : S a (-i.a) := by
    have hh := ((gh.div hz (by norm_num)).neg.sub oB)
    apply (hh.eq (by ring)).congr
    rw [he]
    change -(-(v+b-y)*(1-(v+b+y)/2)/k/(1-(v+b+y)/2))-b/k = (v-y)/k
    rw [div_right_comm, mul_div_cancel_right₀ _ zp.ne']
    ring
  let c := u^2*(1-y)/(2-y)
  have sc : S c (i.x^2/2) := (((su.pow 2).mul d).div ((sn 2).sub sy)
    (by norm_num)).eq (by ring)
  have xx : x = (1-y)*R*u := by unfold u; field_simp
  have hh : v = y+k*a := by unfold a; field_simp; ring
  have ty := ((sn 2).sub sy).pos (by norm_num)
  have yy : y = (1-y)*R^2*c := by
    unfold c
    rw [xx] at cy
    field_simp
    linarith only [cy]
  have ident : c*(2+R^2*c) = u^2 := by
    have hg : (1-y)*(2+R^2*c) = 2-y := by linarith only [yy]
    apply mul_left_cancel₀ dp.ne'
    calc
      _ = (2-y)*c := by rw [← hg]; ring
      _ = _ := by unfold c; field_simp
  exact ⟨⟨x,v,y,u,a,c⟩,rfl,rfl,sy,su,sa,sc,xx,hh,yy,cy,ident⟩

def Coord.reflect (p : Coord) : Coord := ⟨-p.x,p.h,p.y,-p.u,p.a,p.c⟩
theorem Valid.reflect {R k : K} {p : Coord} {x a : ℝ}
    (h : Valid R k p x a) : Valid R k p.reflect (-x) a := by
  unfold Coord.reflect
  exact ⟨h.sy,h.su.neg,h.sa,by simpa using h.sc,by dsimp; rw [h.xx];ring,h.hh,h.yy,
    by simpa using h.circ,by simpa using h.ident⟩

theorem Fit.smallO (h : Fit A B) (a0 : A.a o = 0) : S (B.a o / den A B) 0 := by
  have g := h.center
  unfold Q V score at g
  rw [A.xo,B.xo,a0] at g
  have z := so.sub ((B.sa o).div (sn 2) (by norm_num))
  have p := z.pos (by norm_num)
  have kp : 0 < den A B := mul_pos h.p h.q
  apply ((g.neg.div z (by norm_num)).eq (by norm_num)).congr
  rw [div_eq_iff p.ne']
  ring

-- Separate changes of coordinates on the two sides. The score of a
-- pair is half of one minus its squared distance.
def fac (k a : K) := 1 + 3/4*k*a + 3/4*k^2*a^2
def nx (k : K) (p : Coord) := p.u * fac k p.a
def na (k : K) (p : Coord) := p.a + 5/16 * k^2 * p.a^3
def pairL (k : K) (p q : Coord) := na k p + na k q + nx k p*nx k q
def sm (R T : K) := R^2+T^2
def delta (R T : K) := R*T*sm R T

def core (k w z c d C D : K) :=
  w + z - k * (C*D + z^2/2) - k^2*C*D*z - k/2*(c+d+c*d)*z^2

def factor (k w z : K) := 1+k/4*(w+2*z)
def rem1 (k w a b : K) :=
  5/16 * (a^3+b^3) + w*(3/4*(a^2+b^2)+9/16*a*b+
    9/16*k*(a^2*b+a*b^2)+9/16*k^2*a^2*b^2)
def rem2 (k t u v w a b C D : K) :=
  let z := a+b
  let j := u*C+v*D
  t * (rem1 k w a b + (w^2/4+z^2/2)*(w+2*z)/4) -
    (C*D*(j/2+k*t*C*D/4)-t*C*D*z-(j+k*t*C*D)/2*z^2)*factor k w z

theorem phys {R T : K} {p q : Coord} {x a y b : ℝ}
    (h : Valid R (R*T) p x a) (g : Valid T (R*T) q y b) :
    score p.x p.h q.x q.h =
      ((1-p.y)*(1-q.y)*(R*T)) *
        core (R*T) (p.u*q.u) (p.a+q.a) (R^2*p.c) (T^2*q.c) p.c q.c := by
  let k := R*T
  let z := p.a+q.a
  have r : score p.x p.h q.x q.h =
      p.x*q.x-p.y*q.y+(1-p.y-q.y)*k*z-k^2*z^2/2 := by
    unfold score
    rw [h.hh,g.hh]
    dsimp [k,z]
    linarith only [h.circ,g.circ]
  have h1 : (1-p.y)*(1+R^2*p.c) = 1 := by linarith only [h.yy]
  have h2 : (1-q.y)*(1+T^2*q.c) = 1 := by linarith only [g.yy]
  have h3 : p.y*q.y = (1-p.y)*(1-q.y)*k^2*(p.c*q.c) := by
    calc
      _ = ((1-p.y)*R^2*p.c)*((1-q.y)*T^2*q.c) := congrArg₂ (· * ·) h.yy g.yy
      _ = _ := by unfold k; ring
  have h4 : 1-p.y-q.y = (1-p.y)*(1-q.y)-p.y*q.y := by ring
  rw [r,h4,h.xx,g.xx,h3]
  have m : (1-p.y)*(1-q.y)*(1+R^2*p.c)*(1+T^2*q.c) = 1 := by
    calc
      _ = ((1-p.y)*(1+R^2*p.c))*((1-q.y)*(1+T^2*q.c)) := by ring
      _ = _ := by rw [h1,h2,one_mul]
  unfold core
  dsimp [k,z]
  linear_combination (R*T)^2*(p.a+q.a)^2/2 * m

set_option maxHeartbeats 1600000 in
theorem algebraNorm (k H w a b u v t C D : K)
    (hk : H*t=k) (hw : w^2=(2+H*u*C)*(2+H*v*D)*C*D) (hu : H^2*u*v=k^2) :
    (a+5/16*k^2*a^3) + (b+5/16*k^2*b^3) + w*fac k a*fac k b -
    factor k w (a+b)*core k w (a+b) (H*u*C) (H*v*D) C D =
      k*H*rem2 k t u v w a b C D := by
  have h1 : w^2 = (4+2*H*(u*C+v*D)+k^2*C*D)*C*D := by
    linear_combination hw + C^2*D^2*hu
  have h2 : (H*u*C)*(H*v*D) = k^2*C*D := by linear_combination C*D*hu
  unfold core
  rw [h2]
  unfold rem2
  dsimp only
  unfold factor rem1 fac
  linear_combination -k/4*(1+k/4*(w+2*(a+b)))*h1 -
    k*(5/16*(a^3+b^3)+w*(3/4*(a^2+b^2)+9/16*a*b+9/16*k*(a^2*b+a*b^2)+9/16*k^2*a^2*b^2)+
      (w^2/4+(a+b)^2/2)*(w+2*(a+b))/4 -
      (k*C^2*D^2/4-C*D*(a+b)-k*C*D/2*(a+b)^2)*(1+k/4*(w+2*(a+b))))*hk

structure Rates (R T : K) (l : ℝ) : Prop where
  rp : 0 < R
  tp : 0 < T
  sr : S R 0
  st : S T 0
  sl : S (R^2 / sm R T) l

variable {R T k : K} {l : ℝ} {p q : Coord} {a b : ℝ}

theorem Rates.hp (h : Rates R T l) : 0 < sm R T :=
  add_pos (sq_pos_of_pos h.rp) (sq_pos_of_pos h.tp)
theorem Rates.dp (h : Rates R T l) : 0 < delta R T := mul_pos (mul_pos h.rp h.tp) h.hp
theorem Rates.sk (h : Rates R T l) : S (R*T) 0 := (h.sr.mul h.st).eq (by norm_num)
theorem Rates.sd (h : Rates R T l) : S (delta R T) 0 :=
  (h.sk.mul ((h.sr.pow 2).add (h.st.pow 2))).eq (by norm_num)
theorem Rates.right (h : Rates R T l) : S (T^2 / sm R T) (1-l) := by
  apply (so.sub h.sl).congr
  have hp := h.hp
  rw [sub_eq_iff_eq_add,← add_div,add_comm (T^2)]
  exact (div_self hp.ne').symm
theorem Rates.bounded (h : Rates R T l) : 0 ≤ l ∧ l ≤ 1 := by
  have g := sz.le h.right (div_nonneg (sq_nonneg _) h.hp.le)
  exact ⟨sz.le h.sl (div_nonneg (sq_nonneg _) h.hp.le),by linarith⟩

theorem snFac (hk : S k 0) (ha : S x a) : S (fac k x) 1 := by
  have t := (sn 3).div (sn 4) (by norm_num)
  exact ((so.add ((t.mul hk).mul ha)).add ((t.mul (hk.pow 2)).mul (ha.pow 2))).eq (by ring)

theorem Valid.ax {x : ℝ} (h : Valid R k p x a) (hk : S k 0) : S (nx k p) x :=
  (h.su.mul (snFac hk h.sa)).eq (by ring)
theorem Valid.av {x : ℝ} (h : Valid R k p x a) (hk : S k 0) : S (na k p) a :=
  (h.sa.add ((((sn 5).div (sn 16) (by norm_num)).mul (hk.pow 2)).mul (h.sa.pow 3))).eq (by ring)

def curve (l x y : ℝ) := 3/16*(l*x^4*y^2+(1-l)*x^2*y^4)

theorem remS {x y : ℝ} {w m u v c d : K} {t : ℝ}
    (hk : S k 0) (ht : S m t) (hu : S u l) (hv : S v (1-l)) (hw : S w (x*y))
    (ha : S p.a a) (hb : S q.a b) (hc : S c (x^2/2)) (hd : S d (y^2/2))
    (eq : a+b+x*y=0) : S (rem2 k m u v w p.a q.a c d) (curve l x y) := by
  have f : S (factor k w (p.a+q.a)) 1 :=
    (so.add ((hk.div (sn 4) (by norm_num)).mul (hw.add ((sn 2).mul (ha.add hb))))).eq (by ring)
  have r : S (rem1 k w p.a q.a)
      (5/16*(a^3+b^3)+x*y*(3/4*(a^2+b^2)+9/16*a*b)) := by
    have n := (sn 9).div (sn 16) (by norm_num)
    have z := (((sn 3).div (sn 4) (by norm_num)).mul ((ha.pow 2).add (hb.pow 2))).add ((n.mul ha).mul hb)
    have r := (z.add ((n.mul hk).mul (((ha.pow 2).mul hb).add (ha.mul (hb.pow 2))))).add
      (((n.mul (hk.pow 2)).mul (ha.pow 2)).mul (hb.pow 2))
    exact ((((sn 5).div (sn 16) (by norm_num)).mul ((ha.pow 3).add (hb.pow 3))).add (hw.mul r)).eq (by ring)
  have j := (hu.mul hc).add (hv.mul hd)
  have z := ha.add hb
  have d0 := ((hk.mul ht).mul hc).mul hd
  have e1 := ((hc.mul hd).mul ((j.div (sn 2) (by norm_num)).add (d0.div (sn 4) (by norm_num))))
  have e2 := (e1.sub (((ht.mul hc).mul hd).mul z)).sub (((j.add d0).div (sn 2) (by norm_num)).mul (z.pow 2))
  have m1 := (((hw.pow 2).div (sn 4) (by norm_num)).add ((z.pow 2).div (sn 2) (by norm_num))).mul
    (hw.add ((sn 2).mul z))
  apply ((ht.mul (r.add (m1.div (sn 4) (by norm_num)))).sub (e2.mul f)).eq
  unfold curve
  rw [show a = -b-x*y by linarith only [eq]]
  ring

def coeff (R T : K) (p q : Coord) :=
  factor (R*T) (p.u*q.u) (p.a+q.a) / ((1-p.y)*(1-q.y)*(R*T))

theorem Rates.cp {x y : ℝ} (h : Rates R T l)
    (i : Valid R (R*T) p x a) (j : Valid T (R*T) q y b) : 0 < coeff R T p q :=
  div_pos (S.pos (so.add ((h.sk.div (sn 4) (by norm_num)).mul
    ((i.su.mul j.su).add ((sn 2).mul (i.sa.add j.sa))))) (by norm_num))
    (mul_pos (mul_pos ((so.sub i.sy).pos (by norm_num)) ((so.sub j.sy).pos (by norm_num)))
      (mul_pos h.rp h.tp))

-- At incidence the discrepancy between the line score and a positive
-- multiple of the circle score is measured in units RT(R²+T²).
-- Its standard part depends affinely on l, the standard part of
-- R²/(R²+T²). The terms containing RT/(R²+T²) cancel in remS.
theorem expand {x y : ℝ} (h : Rates R T l) (i : Valid R (R*T) p x a)
    (j : Valid T (R*T) q y b) (eq : a+b+x*y = 0) :
    S ((pairL (R*T) p q - coeff R T p q * score p.x p.h q.x q.h) / delta R T)
      (curve l x y) := by
  let H := sm R T
  let m := R*T/H
  let u := R^2/H
  let v := T^2/H
  have hp : 0 < H := h.hp
  have ht : S m (stdPart m) := sBound sz so
    (div_nonneg (mul_pos h.rp h.tp).le hp.le) ((div_le_one hp).mpr
      (by dsimp only [H,sm]; nlinarith [sq_nonneg (R-T)]))
  have hu : H*u = R^2 := mul_div_cancel₀ _ hp.ne'
  have hv : H*v = T^2 := mul_div_cancel₀ _ hp.ne'
  have h1 : H*m = R*T := mul_div_cancel₀ _ hp.ne'
  have h2 : (p.u*q.u)^2=(2+H*u*p.c)*(2+H*v*q.c)*p.c*q.c := by
    rw [hu,hv,mul_pow,← i.ident,← j.ident]
    ring
  have h3 : H^2*u*v=(R*T)^2 := by
    rw [mul_pow,← hu,← hv]
    ring
  have g := algebraNorm (R*T) H (p.u*q.u) p.a q.a u v m p.c q.c h1 h2 h3
  rw [hu,hv] at g
  have dp := mul_pos (mul_pos ((so.sub i.sy).pos (by norm_num)) ((so.sub j.sy).pos (by norm_num)))
    (mul_pos h.rp h.tp)
  apply (remS h.sk ht h.sl h.right (i.su.mul j.su) i.sa j.sa i.sc j.sc eq).congr
  rw [eq_div_iff h.dp.ne',coeff,phys i j,← mul_assoc,div_mul_cancel₀ _ dp.ne']
  unfold pairL nx na delta
  change _ * (R*T*H) = _
  rw [mul_comm _ (R*T*H),← g]
  ring


structure Input where
  x : Tag → K
  a : Tag → K
  sx : ∀ i, S (x i) 0
  sa : ∀ i, S (a i) 0
  win : ∀ i j, Wins i j → 0 < score (x i) (a i) (x j) (a j)
  lose : ∀ i j, Loses i j → score (x i) (a i) (x j) (a j) < 0

structure Seed (R : K) (i : Tag) (p : Coord) : Prop extends Valid R (R*R) p i.x i.a where
  row : S ((nx (R*R) p-E i.x)/delta R R) i.u
  col : S ((na (R*R) p-E i.a)/delta R R) i.v

theorem seed (h : Rates R R (1/2)) (i : Tag) : ∃ p : Coord, Seed R i p := by
  let k := R*R
  let d := delta R R
  have dn : d ≠ 0 := h.dp.ne'
  have de : d = 2*k^2 := by unfold d delta sm k; ring
  let a := E i.a + d*E i.v - 5/16*k^2*(E i.a)^3
  have s5 := (sn 5).div (sn 16) (by norm_num)
  have sa : S a i.a := (((se i.a).add (h.sd.mul (se i.v))).sub
    ((s5.mul (h.sk.pow 2)).mul ((se i.a).pow 3))).eq (by ring)
  have sf := snFac h.sk sa
  let u := (E i.x + d*E i.u)/fac k a
  have su : S u i.x := ((((se i.x).add (h.sd.mul (se i.u))).div sf one_ne_zero)).eq (by ring)
  obtain ⟨w,hw,sw⟩ := rootK ((so.add ((h.sr.pow 2).mul (su.pow 2))).eq (by ring))
  have wp := sw.pos zero_lt_one
  have wp1 := add_pos wp zero_lt_one
  let c := u^2/(w+1)
  let y := 1-1/w
  let x := (1-y)*R*u
  have sc : S c (i.x^2/2) := ((su.pow 2).div (sw.add so) (by norm_num)).eq (by ring)
  have sy : S y 0 := (so.sub (so.div sw one_ne_zero)).eq (by norm_num)
  have ce : R^2*c = w-1 := by
    unfold c
    rw [← mul_div_assoc,div_eq_iff wp1.ne']
    linarith only [hw]
  have we : 1-y = 1/w := by dsimp [y]; ring
  have yy : y = (1-y)*R^2*c := by
    rw [mul_assoc,ce,we]
    unfold y
    field_simp
  have hc : x^2=y*(2-y) := by
    unfold x
    rw [we]
    unfold y
    field_simp
    linarith only [hw]
  have idn : c*(2+R^2*c)=u^2 := by
    rw [ce,show 2+(w-1) = w+1 by ring]
    exact div_mul_cancel₀ _ wp1.ne'
  refine ⟨⟨x,y+k*a,y,u,a,c⟩,⟨sy,su,sa,sc,rfl,rfl,yy,hc,idn⟩,?_,?_⟩
  · change S ((u * fac k a-E i.x)/d) i.u
    rw [show u*fac k a = E i.x+d*E i.u from div_mul_cancel₀ _ (sf.pos zero_lt_one).ne',
      add_sub_cancel_left,mul_div_cancel_left₀ _ dn]
    exact se _
  · change S ((a+5/16*k^2*a^3-E i.a)/d) i.v
    have s' := (se i.v).add (((sn 5).div (sn 32) (by norm_num)).mul
      ((sa.pow 3).sub ((se i.a).pow 3)))
    apply (s'.eq (by ring)).congr
    rw [eq_div_iff dn]
    unfold a
    rw [de]
    ring

theorem seedCorr {i j : Tag} (h : Rates R R (1/2)) (hi : Seed R i p) (hj : Seed R j q)
    (z : lin i j = 0) :
    S ((coeff R R p q * score p.x p.h q.x q.h) / delta R R) (corr i j) := by
  have c := expand h hi.toValid hj.toValid z
  have g := (((hi.col.add hj.col).add (hi.row.mul (hj.ax h.sk))).add ((se i.x).mul hj.row)).sub c
  apply (g.eq (by unfold corr curve;ring)).congr
  have e0 : E i.a+E j.a+E i.x*E j.x=0 := by
    have e' := congrArg E z
    simpa only [lin,map_zero,map_add,map_mul] using e'
  unfold pairL
  linear_combination -1 / (delta R R) * e0

theorem mkInput (h : Rates R R (1/2)) : Nonempty Input := by
  choose p hp using seed h
  have sx (i : Tag) : S (p i).x 0 := by
    rw [(hp i).xx]
    exact (((so.sub (hp i).sy).mul h.sr).mul (hp i).su).eq (by ring)
  have sa (i : Tag) : S (p i).h 0 := by
    rw [(hp i).hh]
    exact ((hp i).sy.add (h.sk.mul (hp i).sa)).eq (by ring)
  have first (i j : Tag) :
      S (score (p i).x (p i).h (p j).x (p j).h / (R*R)) (lin i j) := by
    have a := hp i
    have b := hp j
    rw [phys a.toValid b.toValid,mul_assoc _ (R*R),mul_div_assoc,
      mul_div_cancel_left₀ _ (mul_pos h.rp h.rp).ne']
    have z := a.sa.add b.sa
    have c := (h.sr.pow 2).mul a.sc
    have d := (h.sr.pow 2).mul b.sc
    have u := ((a.su.mul b.su).add z).sub
      (h.sk.mul ((a.sc.mul b.sc).add ((z.pow 2).div (sn 2) (by norm_num))))
    have v := u.sub ((((h.sk.pow 2).mul a.sc).mul b.sc).mul z)
    have w := v.sub (((h.sk.div (sn 2) (by norm_num)).mul ((c.add d).add (c.mul d))).mul (z.pow 2))
    exact (((so.sub a.sy).mul (so.sub b.sy)).mul w).eq (by unfold lin;ring)
  refine ⟨fun i => (p i).x,fun i => (p i).h,sx,sa,?_,?_⟩
  · rintro i j (a|⟨a,b⟩)
    · exact (div_pos_iff_of_pos_right (mul_pos h.rp h.tp)).mp ((first i j).pos a)
    · exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right h.dp).mp ((seedCorr h (hp i) (hp j) a).pos b))
        (h.cp (hp i).toValid (hp j).toValid).le
  · rintro i j (a|⟨a,b⟩)
    · exact neg_of_div_neg_left ((first i j).negv a) (mul_pos h.rp h.tp).le
    · exact neg_of_mul_neg_right (neg_of_div_neg_left ((seedCorr h (hp i) (hp j) a).negv b) h.dp.le)
        (h.cp (hp i).toValid (hp j).toValid).le

theorem source_model : Nonempty Input := by
  let R := seq (fun i => 1 / ((i.2:ℝ)+1))
  have p : 0 < R := seq_lt.mpr (Eventually.of_forall (fun i => by positivity))
  have s : S R 0 := by
    apply sSmall
    rw [abs_of_pos p]
    intro r hr
    obtain ⟨n,hn⟩ := exists_nat_gt (1/r)
    apply seq_le.mpr
    filter_upwards [(eventually_ge_atTop ((∅,n) : Idx)).filter_mono Ut] with i hi
    have h1 : (n:ℝ) ≤ (i.2:ℝ) := by exact_mod_cast hi.2
    change 1/((i.2:ℝ)+1) ≤ r
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hr).mp hn
    nlinarith
  have d : R^2 / sm R R = 1/2 := by unfold sm; field_simp; ring
  exact mkInput ⟨p,p,s,s,((so.div (sn 2) (by norm_num))).congr d.symm⟩

open Metric Set
def pt2 (x y : ℝ) : Plane := !₂[x,y]
def up := pt2 0 1
def box := ball (0 : Plane) (1/4)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9039bf7a6ba02c6ff6624e679772687078cf40d2/reductions/mo-242171.R1.lean#L314-L315 (via LTS Wiki)
theorem cart (p q : Plane) :
    dist p q ^ 2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [Real.dist_eq]
theorem du : dist up 0 = 1 := by
  have h := cart up 0
  have j : dist up 0 ^ 2 = 1 := h.trans (by norm_num [up,pt2])
  nlinarith only [j,show 0 ≤ dist up 0 from dist_nonneg]
theorem spanBox {x y : Plane} (h : x ∈ box) (g : y ∈ box) : dist x y < 1 := by
  rw [box,mem_ball] at h g
  linarith [dist_triangle_right x y 0]

abbrev Widx := Finset Plane
def W : Ultrafilter Widx := Ultrafilter.of atTop
def pts (D : Widx) := insert (0 : Plane) (D.filter (· ∈ box))
def paired (f : Plane → Plane) (x : Plane) :=
  (f x - f 0, f (x+up)-f up)
theorem Wmem {x : Plane} (hx : x ∈ box) :
    ∀ᶠ D in (W : Filter Widx), x ∈ pts D := by
  filter_upwards [(eventually_ge_atTop ({x} : Finset Plane)).filter_mono
    (show (W : Filter Widx) ≤ atTop from Ultrafilter.of_le _)] with D hd
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hd (Finset.mem_singleton_self x),hx⟩)

theorem family (H : type_of% @OMA.S_mo_242171.main) :
    ∀ D : Widx, ∃ f : Plane → Plane,
      (∀ x ∈ pts D, dist (paired f x) 0 ≤ 1) ∧
      ∀ x ∈ pts D, ∀ y ∈ pts D, (dist x (y+up) ≤ 1 ↔ 1 < dist (f x) (f (y+up))) := by
  intro D
  let P := pts D
  let Q := P.image (fun x => x+up)
  have zero : (0 : Plane) ∈ P := Finset.mem_insert_self ..
  have sub : ∀ x ∈ P, x ∈ box := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact mem_ball_self (by norm_num)
    · exact (Finset.mem_filter.mp hx).2
  have sep : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y,hyP,rfl⟩ := Finset.mem_image.mp hy
    have g := spanBox (sub _ hx) (sub _ hyP)
    have h : dist (y+up) y = dist up 0 := by simp
    rw [h,du] at g
    exact lt_irrefl _ g
  have pa : DiamLeOne (P : Set Plane) := by
    intro x hx y hy
    exact (spanBox (sub x hx) (sub y hy)).le
  have pb : DiamLeOne (Q : Set Plane) := by
    intro x hx y hy
    obtain ⟨x,hxP,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hyP,rfl⟩ := Finset.mem_image.mp hy
    rw [dist_add_right]
    exact (spanBox (sub x hxP) (sub y hyP)).le
  obtain ⟨f,a,b,c⟩ := H P Q sep pa pb
  have qu : up ∈ Q := Finset.mem_image.mpr ⟨0,zero,zero_add _⟩
  refine ⟨f,?_,fun x hx y hy => c x hx _ (Finset.mem_image_of_mem _ hy)⟩
  intro x hx
  have a1 := a (f x) (mem_image_of_mem f hx) (f 0) (mem_image_of_mem f zero)
  have b1 := b (f (x+up)) (mem_image_of_mem f (show x+up ∈ (Q : Set Plane) from
    Finset.mem_image_of_mem _ hx)) (f up) (mem_image_of_mem f qu)
  rw [Prod.dist_eq,max_le_iff]
  change dist (f x - f 0) 0 ≤ 1 ∧ dist (f (x+up) - f up) 0 ≤ 1
  rw [dist_zero_right,dist_zero_right,← dist_eq_norm,← dist_eq_norm]
  exact ⟨a1,b1⟩

theorem patch {ε : ℝ} (he : 0 < ε) (P : Plane → Plane × Plane) :
    ∃ s : Set Plane, ∃ c : Plane, ∃ r : ℝ, 0 < r ∧ ball c r ⊆ closure s ∧ s ⊆ box ∧
      ∀ x ∈ s, ∀ y ∈ s, dist (P x) (P y) < ε := by
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (Plane × Plane)
  let C (n : ℕ) := {x | dist (P x) (z n) < ε/2}
  have hC : ⋃ n, closure (C n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hz (P x) (ε/2) (half_pos he)
    exact mem_iUnion.mpr ⟨n,subset_closure (show x ∈ C n from hn)⟩
  have g := dense_iUnion_interior_of_closed (fun n => isClosed_closure (s:=C n)) hC
  obtain ⟨c,hn,hc⟩ := g.exists_mem_open (show IsOpen box from isOpen_ball)
    ⟨0,mem_ball_self (by norm_num)⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hn
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter (show IsOpen box from isOpen_ball)) c
    (show c ∈ interior (closure (C n)) ∩ box from ⟨hn,hc⟩)
  refine ⟨C n ∩ box,c,r,hr,?_,inter_subset_right,?_⟩
  · intro x hx
    have h1 := sub hx
    exact (show IsOpen box from isOpen_ball).closure_inter
      (show x ∈ closure (C n) ∩ box from ⟨interior_subset h1.1,h1.2⟩)
  · intro x hx y hy
    have a : dist (P x) (z n) < ε/2 := hx.1
    have b : dist (P y) (z n) < ε/2 := hy.1
    linarith [dist_triangle_right (P x) (P y) (z n)]

theorem localize (H : type_of% @OMA.S_mo_242171.main) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Set Plane, ∃ c : Plane, ∃ r : ℝ, 0 < r ∧ ball c r ⊆ closure s ∧
    ∀ (D : Finset Tag) (X Y : Tag → Plane), (∀ i ∈ D, X i ∈ s ∧ Y i ∈ s) →
    ∃ F G : Tag → Plane, ∀ i ∈ D, ∀ j ∈ D,
      dist (F i) (F j) < ε ∧ dist (G i) (G j) < ε ∧
      (dist (X i) (Y j+up) ≤ 1 ↔ 1 < dist (F i) (G j)) := by
  choose f hf using family H
  have ex : ∀ x : Plane, ∃ y : Plane × Plane, x ∈ box →
      Tendsto (fun D => paired (f D) x) (W : Filter Widx) (𝓝 y) := by
    intro x
    by_cases h : x ∈ box
    · have ev : ∀ᶠ D in (W : Filter Widx), paired (f D) x ∈ closedBall 0 1 :=
        (Wmem h).mono fun D hd => (hf D).1 x hd
      obtain ⟨p,_,hp⟩ := (isCompact_closedBall (0 : Plane × Plane) 1).ultrafilter_le_nhds'
        (W.map fun D => paired (f D) x) ev
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose P hp using ex
  obtain ⟨s,c,r,hr,sub,sb,diam⟩ := patch he P
  refine ⟨s,c,r,hr,sub,?_⟩
  intro D X Y hc
  have ev : ∀ᶠ n in (W : Filter Widx), ∀ i ∈ D, ∀ j ∈ D,
      dist (paired (f n) (X i)) (paired (f n) (X j)) < ε ∧
      dist (paired (f n) (Y i)) (paired (f n) (Y j)) < ε ∧ X i ∈ pts n ∧ Y j ∈ pts n := by
    apply (eventually_all_finset D).mpr
    intro i hi
    apply (eventually_all_finset D).mpr
    intro j hj
    have a := (hc i hi).1
    have b := (hc i hi).2
    have d := (hc j hj).1
    have e' := (hc j hj).2
    exact (((hp _ (sb a)).dist (hp _ (sb d))).eventually (gt_mem_nhds (diam _ a _ d))).and
      ((((hp _ (sb b)).dist (hp _ (sb e'))).eventually (gt_mem_nhds (diam _ b _ e'))).and
        ((Wmem (sb a)).and (Wmem (sb e'))))
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨fun i => f n (X i),fun i => f n (Y i+up),?_⟩
  intro i hi j hj
  obtain ⟨u,v,a,b⟩ := hn i hi j hj
  simp only [paired,Prod.dist_eq,max_lt_iff,dist_sub_right] at u v
  exact ⟨u.1,v.2,(hf n).2 _ a _ b⟩

theorem SeqScore (x a y b : Idx → ℝ) :
    score (seq x) (seq a) (seq y) (seq b) = seq (fun n => score (x n) (a n) (y n) (b n)) := by
  unfold score
  simp only [sq]
  rfl

theorem evsmall {f : Idx → ℝ} (h : S (seq f) 0) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in (U : Filter Idx), |f n| < d := by
  have hl : ∀ᶠ n in (U : Filter Idx), -d < f n := seq_lt.mp ((se (-d)).lt h (neg_lt_zero.mpr hd))
  have hu : ∀ᶠ n in (U : Filter Idx), f n < d := seq_lt.mp (h.lt (se d) hd)
  exact (hl.and hu).mono fun _ q => abs_lt.mpr q

theorem liftSmall (I : Input) (D : Finset Tag) {r : ℝ} (hr : 0 < r) :
    ∃ x a : Tag → ℝ, ∀ i ∈ D, |x i| < r ∧ |a i| < r ∧ ∀ j ∈ D,
      (Wins i j → 0 < score (x i) (a i) (x j) (a j)) ∧
      (Loses i j → score (x i) (a i) (x j) (a j) < 0) := by
  choose X hX using fun i => seq_surj (I.x i)
  choose A hA using fun i => seq_surj (I.a i)
  have ev : ∀ᶠ n in (U : Filter Idx), ∀ i ∈ D, |X i n| < r ∧ |A i n| < r ∧ ∀ j ∈ D,
      (Wins i j → 0 < score (X i n) (A i n) (X j n) (A j n)) ∧
      (Loses i j → score (X i n) (A i n) (X j n) (A j n) < 0) := by
    apply (eventually_all_finset D).mpr
    intro i hi
    refine (evsmall ((I.sx i).congr (hX i).symm) hr).and
      ((evsmall ((I.sa i).congr (hA i).symm) hr).and ((eventually_all_finset D).mpr ?_))
    intro j hj
    have e' := SeqScore (X i) (A i) (X j) (A j)
    rw [hX,hX,hA,hA] at e'
    apply Eventually.and
    · by_cases h : Wins i j
      · have t := I.win i j h
        rw [e'] at t
        exact (seq_lt.mp t).mono (fun n hn _ => hn)
      · exact Eventually.of_forall fun _ h' => (h h').elim
    · by_cases h : Loses i j
      · have t := I.lose i j h
        rw [e'] at t
        exact (seq_lt.mp t).mono (fun n hn _ => hn)
      · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨n,hn⟩ := ev.exists
  exact ⟨fun i => X i n,fun i => A i n,hn⟩

theorem bump {s : Set Plane} {P Q : Tag → Plane} {D : Finset Tag}
    (h : ∀ i ∈ D, P i ∈ closure s ∧ Q i ∈ closure s) :
    ∃ X Y : Tag → Plane, (∀ i ∈ D, X i ∈ s ∧ Y i ∈ s) ∧
      ∀ i ∈ D, ∀ j ∈ D,
      (dist (P i) (Q j+up) < 1 → dist (X i) (Y j+up) ≤ 1) ∧
      (1 < dist (P i) (Q j+up) → 1 < dist (X i) (Y j+up)) := by
  have ev : ∀ᶠ d : ℝ in 𝓝 0, ∀ i ∈ D, ∀ j ∈ D,
      (dist (P i) (Q j+up) < 1 → d < (1-dist (P i) (Q j+up))/2) ∧
      (1 < dist (P i) (Q j+up) → d < (dist (P i) (Q j+up)-1)/2) := by
    apply (eventually_all_finset D).mpr
    intro i hi
    apply (eventually_all_finset D).mpr
    intro j hj
    apply Eventually.and
    · by_cases hh : dist (P i) (Q j+up) < 1
      · exact (gt_mem_nhds (half_pos (sub_pos.mpr hh))).mono (fun _ h' _ => h')
      · exact Eventually.of_forall fun _ h' => (hh h').elim
    · by_cases hh : 1 < dist (P i) (Q j+up)
      · exact (gt_mem_nhds (half_pos (sub_pos.mpr hh))).mono (fun _ h' _ => h')
      · exact Eventually.of_forall fun _ h' => (hh h').elim
  obtain ⟨d,hd,e'⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d)
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  choose! X hx dx using fun i hi => Metric.mem_closure_iff.mp (h i hi).1 d hd
  choose! Y hy dy using fun i hi => Metric.mem_closure_iff.mp (h i hi).2 d hd
  refine ⟨X,Y,fun i hi => ⟨hx i hi,hy i hi⟩,?_⟩
  intro i hi j hj
  have u := abs_dist_sub_le (P i) (X i) (Q j+up)
  have v := abs_dist_sub_le (Q j+up) (Y j+up) (X i)
  rw [dist_add_right,dist_comm _ (X i),dist_comm (Y j+up)] at v
  have w := e' i hi j hj
  constructor
  · intro a
    linarith [(abs_le.mp u).1,(abs_le.mp v).1,dx i hi,dy j hj,w.1 a]
  · intro a
    linarith [(abs_le.mp u).2,(abs_le.mp v).2,dx i hi,dy j hj,w.2 a]

theorem configured (H : type_of% @OMA.S_mo_242171.main) (I : Input) (D : Finset Tag)
    {ε : ℝ} (he : 0 < ε) :
    ∃ F G : Tag → Plane, ∀ i ∈ D, ∀ j ∈ D, dist (F i) (F j) < ε ∧ dist (G i) (G j) < ε ∧
      (Wins i j → 1 < dist (F i) (G j)) ∧ (Loses i j → dist (F i) (G j) ≤ 1) := by
  obtain ⟨s,c,r,hr,sub,g⟩ := localize H he
  obtain ⟨x,a,t⟩ := liftSmall I D (half_pos hr)
  let P := fun i => pt2 (x i) (a i)+c
  let Q' := fun i => pt2 (x i) (-a i)+c
  have small : ∀ i ∈ D, P i ∈ closure s ∧ Q' i ∈ closure s := by
    intro i hi
    have z := t i hi
    have x2 := sq_lt_sq.mpr (show |x i| < |r/2| from z.1.trans_le (le_abs_self _))
    have a2 := sq_lt_sq.mpr (show |a i| < |r/2| from z.2.1.trans_le (le_abs_self _))
    have aux : ∀ w, w^2 = a i^2 → pt2 (x i) w+c ∈ closure s := by
      intro w hw
      apply sub
      rw [mem_ball,show dist (pt2 (x i) w+c) c = dist (pt2 (x i) w) 0 by
        simp]
      have d := cart (pt2 (x i) w) 0
      simp [pt2] at d
      rw [dist_zero_right]
      unfold pt2
      nlinarith only [sq_nonneg r,hr,x2,a2,hw,d]
    exact ⟨aux _ rfl,aux _ (neg_sq _)⟩
  obtain ⟨X,Y,hxy,b⟩ := bump small
  obtain ⟨F,G,m⟩ := g D X Y hxy
  refine ⟨F,G,?_⟩
  intro i hi j hj
  obtain ⟨p,q,hiff⟩ := m i hi j hj
  have d := cart (P i) (Q' j+up)
  have a1 : dist (P i) (Q' j+up)^2 = 1-2*score (x i) (a i) (x j) (a j) := by
    rw [d]
    simp [score,P,Q',up,pt2]
    ring
  have hh := (t i hi).2.2 j hj
  have bb := b i hi j hj
  refine ⟨p,q,fun w => hiff.mp (bb.1 ?_),fun l => le_of_not_gt (fun u => (bb.2 ?_).not_ge (hiff.mpr u))⟩
  · nlinarith only [hh.1 w,a1]
  · nlinarith only [hh.2 l,a1,show 0 ≤ dist (P i) (Q' j+up) from dist_nonneg]

theorem rotate (p q : Plane) (hd : 0 < dist q p) :
    ∃ X Y : Plane → ℝ, X p = 0 ∧ X q = 0 ∧ Y p = 0 ∧ Y q = dist q p ∧
      ∀ v w, dist v w ^ 2 = (X v-X w)^2 + (Y v-Y w)^2 := by
  let d := dist q p
  let a := q 0-p 0
  let b := q 1-p 1
  let X := fun v : Plane => ((v 0-p 0)*b-(v 1-p 1)*a)/d
  let Y := fun v : Plane => ((v 0-p 0)*a+(v 1-p 1)*b)/d
  have dd : d^2 = a^2+b^2 := cart q p
  have dn : d ≠ 0 := hd.ne'
  refine ⟨X,Y,by simp [X],by simp [X,a,b,mul_comm],by simp [Y],?_,?_⟩
  · change (a*a+b*b)/d = d
    rw [div_eq_iff dn]
    linarith only [dd]
  · intro v w
    rw [cart]
    unfold X Y
    field_simp
    linear_combination ((v 0-w 0)^2+(v 1-w 1)^2)*dd

structure Realization (D : Finset Tag) (ε : ℝ) where
  x : Tag → ℝ
  h : Tag → ℝ
  t : Tag → ℝ
  b : Tag → ℝ
  xo : x o = 0
  ho : h o = 0
  to' : t o = 0
  small : ∀ i ∈ D, |x i| ≤ ε ∧ |h i| ≤ ε ∧ |t i| ≤ ε ∧ |b i| ≤ ε
  win : ∀ i ∈ D, ∀ j ∈ D, Wins i j → score (x i) (h i) (t j) (b j) < 0
  lose : ∀ i ∈ D, ∀ j ∈ D, Loses i j → 0 ≤ score (x i) (h i) (t j) (b j)

theorem stage (H : type_of% @OMA.S_mo_242171.main) (I : Input) (D : Finset Tag) {ε : ℝ}
    (ep : 0 < ε) (ey : ε ≤ 1) : Nonempty (Realization D ε) := by
  let u := pt 0 1
  let v := pt 0 (-1)
  let D' := insert o (insert u (insert v D))
  have ho : o ∈ D' := by simp [D']
  have hu : u ∈ D' := by simp [D']
  have hv : v ∈ D' := by simp [D']
  have sub : D ⊆ D' := fun i hi => by simp [D',hi]
  obtain ⟨F,G,t⟩ := configured H I D' (half_pos ep)
  have near := (t v hv o ho).2.2.2 (.inl (by norm_num [lin,pt,v,o]))
  have far := (t u hu o ho).2.2.1 (.inl (by norm_num [lin,pt,u,o]))
  have lo : 1-ε/2 < dist (G o) (F o) := by
    linarith only [far,(t u hu o ho).1,dist_triangle_right (F u) (G o) (F o)]
  have ub : dist (G o) (F o) < 1+ε/2 := by
    linarith only [near,(t v hv o ho).1,dist_triangle_left (G o) (F o) (F v),dist_comm (F v) (G o)]
  obtain ⟨X,Y,x0,t0,y0,b0,iso⟩ := rotate (F o) (G o) (by linarith)
  have calcS : ∀ i j, score (X (F i)) (Y (F i)) (X (G j)) (1-Y (G j)) =
      (1-dist (F i) (G j)^2)/2 := by
    intro i j
    rw [iso]
    unfold score
    ring
  refine ⟨fun i => X (F i),fun i => Y (F i),fun i => X (G i),fun i => 1-Y (G i),
    x0,y0,t0,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,b,_⟩ := t i (sub hi) o ho
    have w := iso (F i) (F o)
    have z := iso (G i) (G o)
    rw [x0,y0,sub_zero,sub_zero] at w
    rw [t0,b0,sub_zero] at z
    have aux {m n d : ℝ} (p : d < ε/2) (q : 0 ≤ d) (r : d^2=m^2+n^2) :
        |m| < ε/2 ∧ |n| < ε/2 :=
      ⟨by rw [← abs_of_pos (half_pos ep),← sq_lt_sq]; nlinarith [sq_nonneg n],
       by rw [← abs_of_pos (half_pos ep),← sq_lt_sq]; nlinarith [sq_nonneg m]⟩
    obtain ⟨r,s⟩ := aux a dist_nonneg w
    obtain ⟨m,n⟩ := aux b dist_nonneg z
    exact ⟨by linarith,by linarith,by linarith,abs_le.mpr (by
      constructor <;> linarith [(abs_lt.mp n).1,(abs_lt.mp n).2])⟩
  · intro i hi j hj hw
    rw [calcS]
    nlinarith only [(t i (sub hi) j (sub hj)).2.2.1 hw]
  · intro i hi j hj hw
    rw [calcS]
    nlinarith only [(t i (sub hi) j (sub hj)).2.2.2 hw,show 0 ≤ dist (F i) (G j) from dist_nonneg]

theorem transfer (H : type_of% @OMA.S_mo_242171.main) (I : Input) : Nonempty Picture := by
  let eps := fun n : Idx => 1 / ((n.2:ℝ)+1)
  have pos (n) : 0 < eps n := by unfold eps; positivity
  have low (n) : eps n ≤ 1 := by
    unfold eps
    rw [div_le_iff₀ (by positivity)]
    simp
  let F (n : Idx) := Classical.choice (stage H I n.1 (pos n) (low n))
  have mem (i : Tag) : ∀ᶠ n in (U : Filter Idx), i ∈ n.1 := by
    filter_upwards [(eventually_ge_atTop (({i},0) : Idx)).filter_mono Ut] with n hn
    exact hn.1 (Finset.mem_singleton_self i)
  have tiny {f : Idx → ℝ} (hf : ∀ᶠ n in (U : Filter Idx), |f n| ≤ eps n) : S (seq f) 0 := by
    apply sSmall
    intro r hr
    obtain ⟨N,hN⟩ := exists_nat_gt (1/r)
    have e' : ∀ᶠ n in (U : Filter Idx), |f n| ≤ r := by
      filter_upwards [hf,(eventually_ge_atTop ((∅,N) : Idx)).filter_mono Ut] with n h1 h2
      have h3 : (N:ℝ) ≤ (n.2:ℝ) := by exact_mod_cast h2.2
      apply h1.trans
      unfold eps
      rw [div_le_iff₀ (by positivity)]
      have h4 := (div_lt_iff₀ hr).mp hN
      nlinarith
    rw [abs_le]
    exact ⟨seq_le.mpr (e'.mono fun _ h => (abs_le.mp h).1),seq_le.mpr (e'.mono fun _ h => (abs_le.mp h).2)⟩
  refine ⟨fun i => seq (fun n => (F n).x i), fun i => seq (fun n => (F n).h i),
    fun i => seq (fun n => (F n).t i),fun i => seq (fun n => (F n).b i),
    fun i => tiny ((mem i).mono fun n h => ((F n).small i h).1),
    fun i => tiny ((mem i).mono fun n h => ((F n).small i h).2.1),
    fun i => tiny ((mem i).mono fun n h => ((F n).small i h).2.2.1),
    fun i => tiny ((mem i).mono fun n h => ((F n).small i h).2.2.2),?_,?_,?_,?_,?_⟩
  · exact Germ.coe_eq.mpr (Eventually.of_forall fun n => (F n).xo)
  · exact Germ.coe_eq.mpr (Eventually.of_forall fun n => (F n).to')
  · exact Germ.coe_eq.mpr (Eventually.of_forall fun n => (F n).ho)
  · intro i j hij
    rw [SeqScore]
    exact seq_lt.mpr (((mem i).and (mem j)).mono fun n h => (F n).win i h.1 j h.2 hij)
  · intro i j hij
    rw [SeqScore]
    exact seq_le.mpr (((mem i).and (mem j)).mono fun n h => (F n).lose i h.1 j h.2 hij)

def mirror (A : Side) : Side :=
  ⟨fun i => -A.x i, A.a, fun i => ((A.sx i).neg.eq neg_zero),A.sa,by simp [A.xo]⟩

theorem align (w : Picture) : ∃ A B : Side, Fit A B ∧ A.a o = 0 := by
  let A : Side := ⟨w.x,w.a,w.sx,w.sa,w.xo⟩
  let B : Side := mirror ⟨w.t,w.b,w.st,w.sb,w.to'⟩
  have h : Match A B := by
    constructor
    · intro i j z
      simpa only [V,A,B,mirror,neg_neg,neg_pos] using w.win i j z
    · intro i j z
      simpa only [V,A,B,mirror,neg_neg,neg_nonpos] using w.lose i j z
  rcases (h.steep (show o.x < e.x from zero_lt_one)).1.lt_or_gt with d|d
  · exact ⟨A,B,h.fit d,w.ao⟩
  · have eq (i j : Tag) : V (mirror A) (mirror B) i j = V A B i j := by
      dsimp only [V,mirror,score]
      ring
    have k : Match (mirror A) (mirror B) := by
      constructor
      · intro i j z
        rw [eq]
        exact h.win i j z
      · intro i j z
        rw [eq]
        exact h.lose i j z
    exact ⟨mirror A,mirror B,k.fit (neg_lt_neg d),w.ao⟩

structure Target where
  R : K
  T : K
  l : ℝ
  rate : Rates R T l
  P : Tag → Coord
  Q : Tag → Coord
  vp : ∀ i, Valid R (R*T) (P i) i.x (-i.a)
  vq : ∀ j, Valid T (R*T) (Q j) (-j.x) (-j.a)
  win : ∀ i j, Wins i j → score (P i).x (P i).h (Q j).x (Q j).h < 0
  lose : ∀ i j, Loses i j → 0 ≤ score (P i).x (P i).h (Q j).x (Q j).h

theorem target (h : Fit A B) (ao : A.a o = 0) : Nonempty Target := by
  have p := h.p
  have q := h.q
  have hp : 0 < sm (A.x e) (B.x e) := add_pos (sq_pos_of_pos p) (sq_pos_of_pos q)
  let l := stdPart (A.x e ^ 2 / sm (A.x e) (B.x e))
  have rate : Rates (A.x e) (B.x e) l := ⟨p,q,A.sx e,B.sx e,
    sBound sz so (div_nonneg (sq_nonneg _) hp.le)
      ((div_le_one hp).mpr (le_add_of_nonneg_right (sq_nonneg _)))⟩
  choose P px ph vp using h.mkCoord (h.smallO ao)
  have a : S (A.a o / den B A) 0 := by rw [ao,zero_div];exact sz
  choose Q' qx qh vq using h.swap.mkCoord a
  refine ⟨A.x e,B.x e,l,rate,P,fun j => (Q' j).reflect,vp,?_,?_,?_⟩
  · intro j
    have g := (vq j).reflect
    unfold den at g
    rw [mul_comm (B.x e)] at g
    exact g
  · intro i j z
    dsimp only [Coord.reflect]
    rw [px,ph,qx,qh]
    exact neg_pos.mp (h.win i j z)
  · intro i j z
    dsimp only [Coord.reflect]
    rw [px,ph,qx,qh]
    exact neg_nonpos.mp (h.lose i j z)

-- An atom stores the two endpoint perturbations. We use their midpoint
-- for the input and their interpolation at the actual l for the output.
-- The final polynomial method for line scores was also used for a
-- different disk configuration by ddanila.
-- https://github.com/ddanila/lefttosolve/tree/17afcea85f8f0fa105a3fec783c40b6eb79f7a9f/problems/mo-242171
structure Atom where
  x : ℝ
  a : ℝ
  u0 : ℝ
  v0 : ℝ
  u1 : ℝ
  v1 : ℝ

def Atom.u (i : Atom) (l : ℝ) := (1-l)*i.u0+l*i.u1
def Atom.v (i : Atom) (l : ℝ) := (1-l)*i.v0+l*i.v1
def tag (i : Atom) : Tag := ⟨i.x,i.a,i.u (1/2),i.v (1/2)⟩

def gain (i j : Atom) (l : ℝ) :=
  i.v l+j.v l + i.u l*j.x + i.x*j.u l - curve l i.x j.x

theorem gain_mid (i j : Atom) : gain i j (1/2) = corr (tag i) (tag j) := by
  dsimp only [gain,curve,corr,tag]
  ring
theorem gain_affine (i j : Atom) (l : ℝ) :
    gain i j l = (1-l)*gain i j 0 + l*gain i j 1 := by
  unfold gain curve Atom.v Atom.u
  ring
theorem gain_pos {i j : Atom} (a : 0 < gain i j 0) (b : 0 < gain i j 1) (h : 0 ≤ l ∧ l ≤ 1) :
    0 < gain i j l := by
  rw [gain_affine]
  rcases h.1.eq_or_lt with g|g
  · rw [← g]
    simpa using a
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2) a.le) (mul_pos g b)
theorem gain_neg {i j : Atom} (a : gain i j 0 < 0) (b : gain i j 1 < 0) (h : 0 ≤ l ∧ l ≤ 1) :
    gain i j l < 0 := by
  rw [gain_affine]
  rcases h.1.eq_or_lt with g|g
  · rw [← g]
    simpa using a
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.2) a.le)
      (mul_neg_of_pos_of_neg g b)

structure Dot where
  x : K
  a : K

def line (p q : Dot) := p.a+q.a+p.x*q.x
def row (w : Target) (i : Atom) : Dot :=
  ⟨nx (w.R*w.T) (w.P (tag i)) + delta w.R w.T*E (i.u w.l),
   -na (w.R*w.T) (w.P (tag i)) + delta w.R w.T*E (i.v w.l)⟩
def col (w : Target) (j : Atom) : Dot :=
  ⟨-nx (w.R*w.T) (w.Q (tag j)) + delta w.R w.T*E (j.u w.l),
   -na (w.R*w.T) (w.Q (tag j)) + delta w.R w.T*E (j.v w.l)⟩

theorem rowx (w : Target) (i : Atom) : S (row w i).x i.x :=
  (((w.vp (tag i)).ax w.rate.sk).add (w.rate.sd.mul (se (i.u w.l)))).eq (by dsimp [tag];ring)
theorem rowa (w : Target) (i : Atom) : S (row w i).a i.a :=
  (((w.vp (tag i)).av w.rate.sk).neg.add (w.rate.sd.mul (se (i.v w.l)))).eq (by dsimp [tag];ring)
theorem row_lt (w : Target) {i j : Atom} (h : i.x < j.x) : (row w i).x < (row w j).x :=
  (rowx w i).lt (rowx w j) h

def signedScore (w : Target) (i j : Atom) :=
  let p := w.P (tag i)
  let q := w.Q (tag j)
  coeff w.R w.T p q * score p.x p.h q.x q.h

theorem correction (w : Target) (i j : Atom) (z : lin (tag i) (tag j) = 0) :
    S ((line (row w i) (col w j) + signedScore w i j) / delta w.R w.T) (gain i j w.l) := by
  have ip := w.vp (tag i)
  have jq := w.vq (tag j)
  have c := expand w.rate ip jq (by unfold lin at z; linarith only [z])
  have u := (se (i.v w.l)).add (se (j.v w.l))
  have t := (u.add ((se (i.u w.l)).mul (jq.ax w.rate.sk).neg)).add ((rowx w i).mul (se (j.u w.l)))
  apply ((t.sub c).eq (by dsimp only [tag,curve,gain]; ring)).congr
  dsimp only [line,row,col,signedScore,pairL]
  have dp := w.rate.dp
  field_simp
  ring

theorem plus (w : Target) {i j : Atom} (z : lin (tag i) (tag j) = 0)
    (a : 0 < gain i j 0) (b : 0 < gain i j 1) : 0 < line (row w i) (col w j) := by
  have wh : Wins (tag i) (tag j) :=
    .inr ⟨z,(gain_mid i j) ▸ gain_pos a b (l:=1/2) (by norm_num)⟩
  have g := (div_pos_iff_of_pos_right w.rate.dp).mp
    ((correction w i j z).pos (gain_pos a b w.rate.bounded))
  have t : signedScore w i j < 0 :=
    mul_neg_of_pos_of_neg (w.rate.cp (w.vp _) (w.vq _)) (w.win _ _ wh)
  linarith only [g,t]

theorem minus (w : Target) {i j : Atom} (z : lin (tag i) (tag j) = 0)
    (a : gain i j 0 < 0) (b : gain i j 1 < 0) : line (row w i) (col w j) < 0 := by
  have wh : Loses (tag i) (tag j) :=
    .inr ⟨z,(gain_mid i j) ▸ gain_neg a b (l:=1/2) (by norm_num)⟩
  have g := neg_of_div_neg_left
    ((correction w i j z).negv (gain_neg a b w.rate.bounded)) w.rate.dp.le
  have t : 0 ≤ signedScore w i j :=
    mul_nonneg (w.rate.cp (w.vp _) (w.vq _)).le (w.lose _ _ wh)
  linarith only [g,t]

def det (p q r : Dot) := (q.x-p.x)*(r.a-p.a)-(r.x-p.x)*(q.a-p.a)
def detR (i j k : Atom) := (j.x-i.x)*(k.a-i.a)-(k.x-i.x)*(j.a-i.a)

theorem detS (w : Target) (i j k : Atom) :
    S (det (row w i) (row w j) (row w k)) (detR i j k) :=
  (((rowx w j).sub (rowx w i)).mul ((rowa w k).sub (rowa w i))).sub
    (((rowx w k).sub (rowx w i)).mul ((rowa w j).sub (rowa w i)))

theorem detPos {p q r s : Dot} (h : p.x < q.x) (g : q.x < r.x)
    (a : 0 < line p s) (b : line q s < 0) (c : 0 < line r s) : 0 < det p q r := by
  have v := mul_pos (sub_pos.mpr g) (sub_pos.mpr (b.trans a))
  have u := mul_pos (sub_pos.mpr h) (sub_pos.mpr (b.trans c))
  unfold line at u v
  unfold det
  linarith only [u,v]

theorem detNeg {p q r s : Dot} (h : p.x < q.x) (g : q.x < r.x)
    (a : line p s < 0) (b : 0 < line q s) (c : line r s < 0) : 0 < -det p q r := by
  have v := mul_pos (sub_pos.mpr g) (sub_pos.mpr (a.trans b))
  have u := mul_pos (sub_pos.mpr h) (sub_pos.mpr (c.trans b))
  unfold line at u v
  unfold det
  linarith only [u,v]

-- The signed Grassmann-Plücker identities below give a final polynomial.
-- All factors are positive. Multiplication cancels every factor.
theorem chain1 {a b c d e f : K} (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hf : 0 < f)
    (h : c*d = a*b + e*f) : 0 < a*b ∧ a*b < c*d :=
  ⟨mul_pos ha hb, h.symm ▸ lt_add_of_pos_right _ (mul_pos he hf)⟩

theorem chain2 {a b c d : K} (h : 0 < a ∧ a < b) (g : 0 < c ∧ c < d) :
    0 < a*c ∧ a*c < b*d :=
  ⟨mul_pos h.1 g.1,mul_lt_mul h.2 g.2.le g.1 (h.1.trans h.2).le⟩

theorem identity0 (P0 P1 P2 P4 P7 : Dot) :
    (det P0 P1 P7) * (det P0 P2 P4) =
      (det P0 P1 P4) * (det P0 P2 P7) + (det P0 P1 P2) * (-det P0 P4 P7) := by
  unfold det
  ring

theorem identity1 (P0 P1 P3 P7 P8 : Dot) :
    (det P0 P1 P3) * (-det P1 P7 P8) =
      (det P0 P1 P7) * (-det P1 P3 P8) + (det P0 P1 P8) * (det P1 P3 P7) := by
  unfold det
  ring

theorem identity2 (P1 P3 P5 P6 P8 : Dot) :
    (-det P1 P3 P5) * (-det P1 P6 P8) =
      (-det P1 P3 P8) * (det P1 P5 P6) + (-det P1 P3 P6) * (-det P1 P5 P8) := by
  unfold det
  ring

theorem identity3 (P1 P3 P5 P7 P8 : Dot) :
    (-det P1 P3 P8) * (det P1 P5 P7) =
      (-det P1 P3 P5) * (-det P1 P7 P8) + (det P1 P3 P7) * (-det P1 P5 P8) := by
  unfold det
  ring

theorem identity4 (P0 P2 P5 P6 P7 : Dot) :
    (det P0 P2 P7) * (det P2 P5 P6) =
      (det P0 P2 P6) * (det P2 P5 P7) + (-det P0 P2 P5) * (det P2 P6 P7) := by
  unfold det
  ring

theorem identity5 (P0 P1 P2 P3 P8 : Dot) :
    (det P0 P2 P3) * (-det P1 P3 P8) =
      (det P0 P1 P3) * (-det P2 P3 P8) + (det P0 P3 P8) * (-det P1 P2 P3) := by
  unfold det
  ring

theorem identity6 (P0 P2 P3 P6 P8 : Dot) :
    (det P0 P3 P6) * (-det P2 P3 P8) =
      (det P0 P2 P3) * (-det P3 P6 P8) + (det P0 P3 P8) * (-det P2 P3 P6) := by
  unfold det
  ring

theorem identity7 (P0 P1 P2 P4 P7 : Dot) :
    (det P0 P1 P4) * (-det P2 P4 P7) =
      (det P0 P2 P4) * (-det P1 P4 P7) + (-det P0 P4 P7) * (-det P1 P2 P4) := by
  unfold det
  ring

theorem identity8 (P1 P2 P4 P6 P7 : Dot) :
    (-det P1 P4 P7) * (-det P2 P4 P6) =
      (-det P1 P4 P6) * (-det P2 P4 P7) + (-det P1 P2 P4) * (det P4 P6 P7) := by
  unfold det
  ring

theorem identity9 (P1 P2 P5 P6 P7 : Dot) :
    (det P1 P5 P6) * (det P2 P5 P7) =
      (det P1 P5 P7) * (det P2 P5 P6) + (-det P1 P2 P5) * (-det P5 P6 P7) := by
  unfold det
  ring

theorem identity10 (P0 P2 P3 P4 P6 : Dot) :
    (det P0 P2 P6) * (-det P3 P4 P6) =
      (det P0 P3 P6) * (-det P2 P4 P6) + (-det P0 P4 P6) * (-det P2 P3 P6) := by
  unfold det
  ring

theorem identity11 (P1 P3 P4 P6 P8 : Dot) :
    (-det P1 P4 P6) * (-det P3 P6 P8) =
      (-det P1 P6 P8) * (-det P3 P4 P6) + (-det P1 P3 P6) * (-det P4 P6 P8) := by
  unfold det
  ring

set_option maxHeartbeats 2400000 in
theorem forbidden (P0 P1 P2 P3 P4 P5 P6 P7 P8 : Dot)
    (h012 : 0 < det P0 P1 P2)
    (h013 : 0 < det P0 P1 P3)
    (h014 : 0 < det P0 P1 P4)
    (h017 : 0 < det P0 P1 P7)
    (h018 : 0 < det P0 P1 P8)
    (h023 : 0 < det P0 P2 P3)
    (h024 : 0 < det P0 P2 P4)
    (h025 : 0 < -det P0 P2 P5)
    (h026 : 0 < det P0 P2 P6)
    (h027 : 0 < det P0 P2 P7)
    (h036 : 0 < det P0 P3 P6)
    (h038 : 0 < det P0 P3 P8)
    (h046 : 0 < -det P0 P4 P6)
    (h047 : 0 < -det P0 P4 P7)
    (h123 : 0 < -det P1 P2 P3)
    (h124 : 0 < -det P1 P2 P4)
    (h125 : 0 < -det P1 P2 P5)
    (h135 : 0 < -det P1 P3 P5)
    (h136 : 0 < -det P1 P3 P6)
    (h137 : 0 < det P1 P3 P7)
    (h138 : 0 < -det P1 P3 P8)
    (h146 : 0 < -det P1 P4 P6)
    (h147 : 0 < -det P1 P4 P7)
    (h156 : 0 < det P1 P5 P6)
    (h157 : 0 < det P1 P5 P7)
    (h158 : 0 < -det P1 P5 P8)
    (h168 : 0 < -det P1 P6 P8)
    (h178 : 0 < -det P1 P7 P8)
    (h236 : 0 < -det P2 P3 P6)
    (h238 : 0 < -det P2 P3 P8)
    (h246 : 0 < -det P2 P4 P6)
    (h247 : 0 < -det P2 P4 P7)
    (h256 : 0 < det P2 P5 P6)
    (h257 : 0 < det P2 P5 P7)
    (h267 : 0 < det P2 P6 P7)
    (h346 : 0 < -det P3 P4 P6)
    (h368 : 0 < -det P3 P6 P8)
    (h467 : 0 < det P4 P6 P7)
    (h468 : 0 < -det P4 P6 P8)
    (h567 : 0 < -det P5 P6 P7)
    : False := by
  have r0 := chain1 h014 h027 h012 h047 (identity0 P0 P1 P2 P4 P7)
  have r1 := chain1 h017 h138 h018 h137 (identity1 P0 P1 P3 P7 P8)
  have r2 := chain1 h138 h156 h136 h158 (identity2 P1 P3 P5 P6 P8)
  have r3 := chain1 h135 h178 h137 h158 (identity3 P1 P3 P5 P7 P8)
  have r4 := chain1 h026 h257 h025 h267 (identity4 P0 P2 P5 P6 P7)
  have r5 := chain1 h013 h238 h038 h123 (identity5 P0 P1 P2 P3 P8)
  have r6 := chain1 h023 h368 h038 h236 (identity6 P0 P2 P3 P6 P8)
  have r7 := chain1 h024 h147 h047 h124 (identity7 P0 P1 P2 P4 P7)
  have r8 := chain1 h146 h247 h124 h467 (identity8 P1 P2 P4 P6 P7)
  have r9 := chain1 h157 h256 h125 h567 (identity9 P1 P2 P5 P6 P7)
  have r10 := chain1 h036 h246 h046 h236 (identity10 P0 P2 P3 P4 P6)
  have r11 := chain1 h168 h346 h136 h468 (identity11 P1 P3 P4 P6 P8)
  have h := (chain2 (chain2 (chain2 r0 (chain2 r1 r2)) (chain2 r3 (chain2 r4 r5))) (chain2 (chain2 r6 (chain2 r7 r8)) (chain2 r9 (chain2 r10 r11))))
  exact h.2.ne (by ac_rfl)

-- The six entries give the leading coordinates and the two endpoint perturbations.
def P0 : Atom :=
  ⟨-15732, -4955580,
    3186018716389268322150 / 101, -2505686333263081122673575 / 101,
    207839492337691112809995 / 101, -160278946858884672520658775 / 101⟩
def P1 : Atom :=
  ⟨-11799, -23539005,
    2645744433252600355830 / 101, -12372636546049380216599025 / 1616,
    173680451390886977162115 / 101, -749417096033374307874046425 / 1616⟩
def P2 : Atom :=
  ⟨-7452, -14866740,
    2349844568705298416220 / 101, -1509961664655896272901325 / 101,
    153027110332397979970110 / 101, -96089216924328587787948750 / 101⟩
def P3 : Atom :=
  ⟨-3420, -14866740,
    1941081502770254558700 / 101, -1507674373312190486021325 / 101,
    126777199711723703493750 / 101, -95931524523975385966764750 / 101⟩
def P4 : Atom :=
  ⟨0, 0,
    1739036427464943811575 / 101, -2959244608789722316929075 / 101,
    223836259377724121716875 / 202, -380903169601861932861588375 / 202⟩
def P5 : Atom :=
  ⟨3933, -28494585,
    1402010745716611204335 / 101, -6067991266242180385419225 / 1616,
    178813743540317196884055 / 202, -322730681879343771818755425 / 1616⟩
def P6 : Atom :=
  ⟨8740, -14866740,
    895482557091239071500 / 101, -1509961664655896272901325 / 101,
    56724155452413959595750 / 101, -96089216924328587787948750 / 101⟩
def P7 : Atom :=
  ⟨15732, 4955580,
    0, -3509282228925700644150825 / 101,
    0, -225748386945257373055807200 / 101⟩
def P8 : Atom :=
  ⟨19665, -33450165,
    0, 962653731290681741654175 / 1616,
    0, 129845816649319765486692375 / 1616⟩
def L0 : Atom :=
  ⟨-2835, 39644640,
    -47531773336025664000 / 101, 4558671423487415853763200 / 101,
    -3271801940933492232000 / 101, 286464718629332365631922000 / 101⟩
def L1 : Atom :=
  ⟨-1995, 0,
    28418512593923020800 / 101, 6427478635910432327581200 / 101,
    1604914787831123260800 / 101, 413649407330034176932785000 / 101⟩
def L2 : Atom :=
  ⟨-1035, 11327040,
    0, 3515804260012015223695200 / 101,
    0, 227069855311591201923954000 / 101⟩
def L3 : Atom :=
  ⟨-315, 0,
    0, 3508184729113032511015200 / 101,
    0, 225784641853099116511794000 / 101⟩
def L4 : Atom :=
  ⟨0, 14866740,
    0, 1508818018984043379461325 / 101,
    0, 96010370724151986877356750 / 101⟩
def L5 : Atom :=
  ⟨315, 27255690,
    0, -606310900718260537800,
    0, -78348526497635398042500⟩
def L6 : Atom :=
  ⟨805, 17619840,
    0, -55946865935515459312800 / 101,
    0, -6201288567326934480546000 / 101⟩
def L7 : Atom :=
  ⟨1197, 23786784,
    0, -1299499676703018516177648 / 101,
    0, -86921711669723297770099368 / 101⟩
def L8 : Atom :=
  ⟨1701, 0,
    0, 0,
    0, 0⟩

theorem edge50 (w : Target) : line (row w P5) (col w L0) < 0 := by
  apply minus w
  · norm_num [lin,tag,P5,L0]
  · norm_num [gain,Atom.u,Atom.v,curve,P5,L0]
  · norm_num [gain,Atom.u,Atom.v,curve,P5,L0]

theorem edge60 (w : Target) : 0 < line (row w P6) (col w L0) := by
  apply plus w
  · norm_num [lin,tag,P6,L0]
  · norm_num [gain,Atom.u,Atom.v,curve,P6,L0]
  · norm_num [gain,Atom.u,Atom.v,curve,P6,L0]

theorem edge70 (w : Target) : line (row w P7) (col w L0) < 0 := by
  apply minus w
  · norm_num [lin,tag,P7,L0]
  · norm_num [gain,Atom.u,Atom.v,curve,P7,L0]
  · norm_num [gain,Atom.u,Atom.v,curve,P7,L0]

theorem edge11 (w : Target) : line (row w P1) (col w L1) < 0 := by
  apply minus w
  · norm_num [lin,tag,P1,L1]
  · norm_num [gain,Atom.u,Atom.v,curve,P1,L1]
  · norm_num [gain,Atom.u,Atom.v,curve,P1,L1]

theorem edge21 (w : Target) : 0 < line (row w P2) (col w L1) := by
  apply plus w
  · norm_num [lin,tag,P2,L1]
  · norm_num [gain,Atom.u,Atom.v,curve,P2,L1]
  · norm_num [gain,Atom.u,Atom.v,curve,P2,L1]

theorem edge41 (w : Target) : line (row w P4) (col w L1) < 0 := by
  apply minus w
  · norm_num [lin,tag,P4,L1]
  · norm_num [gain,Atom.u,Atom.v,curve,P4,L1]
  · norm_num [gain,Atom.u,Atom.v,curve,P4,L1]

theorem edge12 (w : Target) : 0 < line (row w P1) (col w L2) := by
  apply plus w
  · norm_num [lin,tag,P1,L2]
  · norm_num [gain,Atom.u,Atom.v,curve,P1,L2]
  · norm_num [gain,Atom.u,Atom.v,curve,P1,L2]

theorem edge32 (w : Target) : line (row w P3) (col w L2) < 0 := by
  apply minus w
  · norm_num [lin,tag,P3,L2]
  · norm_num [gain,Atom.u,Atom.v,curve,P3,L2]
  · norm_num [gain,Atom.u,Atom.v,curve,P3,L2]

theorem edge72 (w : Target) : 0 < line (row w P7) (col w L2) := by
  apply plus w
  · norm_num [lin,tag,P7,L2]
  · norm_num [gain,Atom.u,Atom.v,curve,P7,L2]
  · norm_num [gain,Atom.u,Atom.v,curve,P7,L2]

theorem edge03 (w : Target) : line (row w P0) (col w L3) < 0 := by
  apply minus w
  · norm_num [lin,tag,P0,L3]
  · norm_num [gain,Atom.u,Atom.v,curve,P0,L3]
  · norm_num [gain,Atom.u,Atom.v,curve,P0,L3]

theorem edge43 (w : Target) : 0 < line (row w P4) (col w L3) := by
  apply plus w
  · norm_num [lin,tag,P4,L3]
  · norm_num [gain,Atom.u,Atom.v,curve,P4,L3]
  · norm_num [gain,Atom.u,Atom.v,curve,P4,L3]

theorem edge73 (w : Target) : line (row w P7) (col w L3) < 0 := by
  apply minus w
  · norm_num [lin,tag,P7,L3]
  · norm_num [gain,Atom.u,Atom.v,curve,P7,L3]
  · norm_num [gain,Atom.u,Atom.v,curve,P7,L3]

theorem edge24 (w : Target) : line (row w P2) (col w L4) < 0 := by
  apply minus w
  · norm_num [lin,tag,P2,L4]
  · norm_num [gain,Atom.u,Atom.v,curve,P2,L4]
  · norm_num [gain,Atom.u,Atom.v,curve,P2,L4]

theorem edge34 (w : Target) : 0 < line (row w P3) (col w L4) := by
  apply plus w
  · norm_num [lin,tag,P3,L4]
  · norm_num [gain,Atom.u,Atom.v,curve,P3,L4]
  · norm_num [gain,Atom.u,Atom.v,curve,P3,L4]

theorem edge64 (w : Target) : line (row w P6) (col w L4) < 0 := by
  apply minus w
  · norm_num [lin,tag,P6,L4]
  · norm_num [gain,Atom.u,Atom.v,curve,P6,L4]
  · norm_num [gain,Atom.u,Atom.v,curve,P6,L4]

theorem edge15 (w : Target) : line (row w P1) (col w L5) < 0 := by
  apply minus w
  · norm_num [lin,tag,P1,L5]
  · norm_num [gain,Atom.u,Atom.v,curve,P1,L5]
  · norm_num [gain,Atom.u,Atom.v,curve,P1,L5]

theorem edge55 (w : Target) : 0 < line (row w P5) (col w L5) := by
  apply plus w
  · norm_num [lin,tag,P5,L5]
  · norm_num [gain,Atom.u,Atom.v,curve,P5,L5]
  · norm_num [gain,Atom.u,Atom.v,curve,P5,L5]

theorem edge85 (w : Target) : line (row w P8) (col w L5) < 0 := by
  apply minus w
  · norm_num [lin,tag,P8,L5]
  · norm_num [gain,Atom.u,Atom.v,curve,P8,L5]
  · norm_num [gain,Atom.u,Atom.v,curve,P8,L5]

theorem edge06 (w : Target) : 0 < line (row w P0) (col w L6) := by
  apply plus w
  · norm_num [lin,tag,P0,L6]
  · norm_num [gain,Atom.u,Atom.v,curve,P0,L6]
  · norm_num [gain,Atom.u,Atom.v,curve,P0,L6]

theorem edge36 (w : Target) : line (row w P3) (col w L6) < 0 := by
  apply minus w
  · norm_num [lin,tag,P3,L6]
  · norm_num [gain,Atom.u,Atom.v,curve,P3,L6]
  · norm_num [gain,Atom.u,Atom.v,curve,P3,L6]

theorem edge86 (w : Target) : 0 < line (row w P8) (col w L6) := by
  apply plus w
  · norm_num [lin,tag,P8,L6]
  · norm_num [gain,Atom.u,Atom.v,curve,P8,L6]
  · norm_num [gain,Atom.u,Atom.v,curve,P8,L6]

theorem edge07 (w : Target) : line (row w P0) (col w L7) < 0 := by
  apply minus w
  · norm_num [lin,tag,P0,L7]
  · norm_num [gain,Atom.u,Atom.v,curve,P0,L7]
  · norm_num [gain,Atom.u,Atom.v,curve,P0,L7]

theorem edge27 (w : Target) : 0 < line (row w P2) (col w L7) := by
  apply plus w
  · norm_num [lin,tag,P2,L7]
  · norm_num [gain,Atom.u,Atom.v,curve,P2,L7]
  · norm_num [gain,Atom.u,Atom.v,curve,P2,L7]

theorem edge57 (w : Target) : line (row w P5) (col w L7) < 0 := by
  apply minus w
  · norm_num [lin,tag,P5,L7]
  · norm_num [gain,Atom.u,Atom.v,curve,P5,L7]
  · norm_num [gain,Atom.u,Atom.v,curve,P5,L7]

theorem edge48 (w : Target) : line (row w P4) (col w L8) < 0 := by
  apply minus w
  · norm_num [lin,tag,P4,L8]
  · norm_num [gain,Atom.u,Atom.v,curve,P4,L8]
  · norm_num [gain,Atom.u,Atom.v,curve,P4,L8]

theorem edge68 (w : Target) : 0 < line (row w P6) (col w L8) := by
  apply plus w
  · norm_num [lin,tag,P6,L8]
  · norm_num [gain,Atom.u,Atom.v,curve,P6,L8]
  · norm_num [gain,Atom.u,Atom.v,curve,P6,L8]

theorem edge88 (w : Target) : line (row w P8) (col w L8) < 0 := by
  apply minus w
  · norm_num [lin,tag,P8,L8]
  · norm_num [gain,Atom.u,Atom.v,curve,P8,L8]
  · norm_num [gain,Atom.u,Atom.v,curve,P8,L8]

theorem sign012 (w : Target) : 0 < det (row w P0) (row w P1) (row w P2) := by
  exact (detS w P0 P1 P2).pos (by norm_num [detR,P0,P1,P2])

theorem sign013 (w : Target) : 0 < det (row w P0) (row w P1) (row w P3) := by
  exact (detS w P0 P1 P3).pos (by norm_num [detR,P0,P1,P3])

theorem sign014 (w : Target) : 0 < det (row w P0) (row w P1) (row w P4) := by
  exact (detS w P0 P1 P4).pos (by norm_num [detR,P0,P1,P4])

theorem sign017 (w : Target) : 0 < det (row w P0) (row w P1) (row w P7) := by
  exact (detS w P0 P1 P7).pos (by norm_num [detR,P0,P1,P7])

theorem sign018 (w : Target) : 0 < det (row w P0) (row w P1) (row w P8) := by
  exact (detS w P0 P1 P8).pos (by norm_num [detR,P0,P1,P8])

theorem sign023 (w : Target) : 0 < det (row w P0) (row w P2) (row w P3) := by
  exact (detS w P0 P2 P3).pos (by norm_num [detR,P0,P2,P3])

theorem sign024 (w : Target) : 0 < det (row w P0) (row w P2) (row w P4) := by
  exact (detS w P0 P2 P4).pos (by norm_num [detR,P0,P2,P4])

theorem sign025 (w : Target) : 0 < -det (row w P0) (row w P2) (row w P5) := by
  exact detNeg (row_lt w (by norm_num [P0,P2])) (row_lt w (by norm_num [P2,P5]))
    (edge07 w) (edge27 w) (edge57 w)

theorem sign026 (w : Target) : 0 < det (row w P0) (row w P2) (row w P6) := by
  exact (detS w P0 P2 P6).pos (by norm_num [detR,P0,P2,P6])

theorem sign027 (w : Target) : 0 < det (row w P0) (row w P2) (row w P7) := by
  exact (detS w P0 P2 P7).pos (by norm_num [detR,P0,P2,P7])

theorem sign036 (w : Target) : 0 < det (row w P0) (row w P3) (row w P6) := by
  exact (detS w P0 P3 P6).pos (by norm_num [detR,P0,P3,P6])

theorem sign038 (w : Target) : 0 < det (row w P0) (row w P3) (row w P8) := by
  exact detPos (row_lt w (by norm_num [P0,P3])) (row_lt w (by norm_num [P3,P8]))
    (edge06 w) (edge36 w) (edge86 w)

theorem sign046 (w : Target) : 0 < -det (row w P0) (row w P4) (row w P6) := by
  exact (detS w P0 P4 P6).neg.pos (by norm_num [detR,P0,P4,P6])

theorem sign047 (w : Target) : 0 < -det (row w P0) (row w P4) (row w P7) := by
  exact detNeg (row_lt w (by norm_num [P0,P4])) (row_lt w (by norm_num [P4,P7]))
    (edge03 w) (edge43 w) (edge73 w)

theorem sign123 (w : Target) : 0 < -det (row w P1) (row w P2) (row w P3) := by
  exact (detS w P1 P2 P3).neg.pos (by norm_num [detR,P1,P2,P3])

theorem sign124 (w : Target) : 0 < -det (row w P1) (row w P2) (row w P4) := by
  exact detNeg (row_lt w (by norm_num [P1,P2])) (row_lt w (by norm_num [P2,P4]))
    (edge11 w) (edge21 w) (edge41 w)

theorem sign125 (w : Target) : 0 < -det (row w P1) (row w P2) (row w P5) := by
  exact (detS w P1 P2 P5).neg.pos (by norm_num [detR,P1,P2,P5])

theorem sign135 (w : Target) : 0 < -det (row w P1) (row w P3) (row w P5) := by
  exact (detS w P1 P3 P5).neg.pos (by norm_num [detR,P1,P3,P5])

theorem sign136 (w : Target) : 0 < -det (row w P1) (row w P3) (row w P6) := by
  exact (detS w P1 P3 P6).neg.pos (by norm_num [detR,P1,P3,P6])

theorem sign137 (w : Target) : 0 < det (row w P1) (row w P3) (row w P7) := by
  exact detPos (row_lt w (by norm_num [P1,P3])) (row_lt w (by norm_num [P3,P7]))
    (edge12 w) (edge32 w) (edge72 w)

theorem sign138 (w : Target) : 0 < -det (row w P1) (row w P3) (row w P8) := by
  exact (detS w P1 P3 P8).neg.pos (by norm_num [detR,P1,P3,P8])

theorem sign146 (w : Target) : 0 < -det (row w P1) (row w P4) (row w P6) := by
  exact (detS w P1 P4 P6).neg.pos (by norm_num [detR,P1,P4,P6])

theorem sign147 (w : Target) : 0 < -det (row w P1) (row w P4) (row w P7) := by
  exact (detS w P1 P4 P7).neg.pos (by norm_num [detR,P1,P4,P7])

theorem sign156 (w : Target) : 0 < det (row w P1) (row w P5) (row w P6) := by
  exact (detS w P1 P5 P6).pos (by norm_num [detR,P1,P5,P6])

theorem sign157 (w : Target) : 0 < det (row w P1) (row w P5) (row w P7) := by
  exact (detS w P1 P5 P7).pos (by norm_num [detR,P1,P5,P7])

theorem sign158 (w : Target) : 0 < -det (row w P1) (row w P5) (row w P8) := by
  exact detNeg (row_lt w (by norm_num [P1,P5])) (row_lt w (by norm_num [P5,P8]))
    (edge15 w) (edge55 w) (edge85 w)

theorem sign168 (w : Target) : 0 < -det (row w P1) (row w P6) (row w P8) := by
  exact (detS w P1 P6 P8).neg.pos (by norm_num [detR,P1,P6,P8])

theorem sign178 (w : Target) : 0 < -det (row w P1) (row w P7) (row w P8) := by
  exact (detS w P1 P7 P8).neg.pos (by norm_num [detR,P1,P7,P8])

theorem sign236 (w : Target) : 0 < -det (row w P2) (row w P3) (row w P6) := by
  exact detNeg (row_lt w (by norm_num [P2,P3])) (row_lt w (by norm_num [P3,P6]))
    (edge24 w) (edge34 w) (edge64 w)

theorem sign238 (w : Target) : 0 < -det (row w P2) (row w P3) (row w P8) := by
  exact (detS w P2 P3 P8).neg.pos (by norm_num [detR,P2,P3,P8])

theorem sign246 (w : Target) : 0 < -det (row w P2) (row w P4) (row w P6) := by
  exact (detS w P2 P4 P6).neg.pos (by norm_num [detR,P2,P4,P6])

theorem sign247 (w : Target) : 0 < -det (row w P2) (row w P4) (row w P7) := by
  exact (detS w P2 P4 P7).neg.pos (by norm_num [detR,P2,P4,P7])

theorem sign256 (w : Target) : 0 < det (row w P2) (row w P5) (row w P6) := by
  exact (detS w P2 P5 P6).pos (by norm_num [detR,P2,P5,P6])

theorem sign257 (w : Target) : 0 < det (row w P2) (row w P5) (row w P7) := by
  exact (detS w P2 P5 P7).pos (by norm_num [detR,P2,P5,P7])

theorem sign267 (w : Target) : 0 < det (row w P2) (row w P6) (row w P7) := by
  exact (detS w P2 P6 P7).pos (by norm_num [detR,P2,P6,P7])

theorem sign346 (w : Target) : 0 < -det (row w P3) (row w P4) (row w P6) := by
  exact (detS w P3 P4 P6).neg.pos (by norm_num [detR,P3,P4,P6])

theorem sign368 (w : Target) : 0 < -det (row w P3) (row w P6) (row w P8) := by
  exact (detS w P3 P6 P8).neg.pos (by norm_num [detR,P3,P6,P8])

theorem sign467 (w : Target) : 0 < det (row w P4) (row w P6) (row w P7) := by
  exact (detS w P4 P6 P7).pos (by norm_num [detR,P4,P6,P7])

theorem sign468 (w : Target) : 0 < -det (row w P4) (row w P6) (row w P8) := by
  exact detNeg (row_lt w (by norm_num [P4,P6])) (row_lt w (by norm_num [P6,P8]))
    (edge48 w) (edge68 w) (edge88 w)

theorem sign567 (w : Target) : 0 < -det (row w P5) (row w P6) (row w P7) := by
  exact detNeg (row_lt w (by norm_num [P5,P6])) (row_lt w (by norm_num [P6,P7]))
    (edge50 w) (edge60 w) (edge70 w)

theorem obstruction (w : Target) : False :=
  forbidden (row w P0) (row w P1) (row w P2) (row w P3) (row w P4) (row w P5) (row w P6) (row w P7) (row w P8)
    (sign012 w) (sign013 w) (sign014 w) (sign017 w) (sign018 w)
    (sign023 w) (sign024 w) (sign025 w) (sign026 w) (sign027 w)
    (sign036 w) (sign038 w) (sign046 w) (sign047 w) (sign123 w)
    (sign124 w) (sign125 w) (sign135 w) (sign136 w) (sign137 w)
    (sign138 w) (sign146 w) (sign147 w) (sign156 w) (sign157 w)
    (sign158 w) (sign168 w) (sign178 w) (sign236 w) (sign238 w)
    (sign246 w) (sign247 w) (sign256 w) (sign257 w) (sign267 w)
    (sign346 w) (sign368 w) (sign467 w) (sign468 w) (sign567 w)

end Cap

open Cap
open OMA.S_mo_242171 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242171.main) := by
  intro H
  obtain ⟨I⟩ := source_model
  obtain ⟨picture⟩ := transfer H I
  obtain ⟨A,B,fit,ha⟩ := align picture
  obtain ⟨w⟩ := target fit ha
  exact obstruction w
