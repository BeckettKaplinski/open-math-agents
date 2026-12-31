import OMAReductions.R_arxiv_2606_06000_R3_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://arxiv.org/abs/2606.06000
-- Source: https://arxiv.org/abs/0803.3405 for the finite covering argument.

/-!
# Precompactness or ambitability for groups with a basis of open subgroups

We use right cosets Hx, represented by the left coset of the inverse.
At a strictly finer index, even a translate constrained to fix a finite
coarse pattern has a full-sized orbit at every fine coordinate.
A finite avoidance argument and recursion in the initial ordinal
place the requests in disjoint sets of fine coordinates. Rational
intervals suffice to record the requested values.

If the infinite indices have a maximum, perform this once for a net
that covers every scale. Otherwise use increasing indices. At level n
the oscillation within a coset is at most 2⁻ⁿ, and the next placement
changes the function by at most 5 times that amount. The uniform
limit realizes the entire bounded Lipschitz class in its orbit closure.
-/

open OMA.S_arxiv_2606_06000
open Set Cardinal Filter Topology
open scoped Classical
noncomputable section
namespace OpenSubgroups
variable {G X Y I : Type} [Group G]

/-- A coordinate map compatible with right translations. -/
def Stable (p : G → X) : Prop :=
  ∀ x y, p x = p y → ∀ a, p (x*a) = p (y*a)

lemma fewUnion (h : ℵ₀ ≤ #X) (hi : #I < #X) (f : I → Set X)
    (ff : ∀ i, (f i).Finite) : #(⋃ i, f i : Set X) < #X := by
  by_cases fi : Finite I
  · have fin : (⋃ i, f i).Finite := finite_iUnion ff
    exact lt_of_lt_of_le (mk_lt_aleph0_iff.mpr fin) h
  have inf : Infinite I := not_finite_iff_infinite.mp fi
  have le : (⨆ i, #(f i)) ≤ ℵ₀ := by
    apply ciSup_le'
    exact fun i => (mk_lt_aleph0_iff.mpr (ff i)).le
  exact mk_iUnion_le_sum_mk.trans_lt ((sum_le_mk_mul_iSup _).trans_lt
    (mul_lt_of_lt h hi (le.trans_lt ((aleph0_le_mk I).trans_lt hi))))

lemma finiteArrow {J : Type} [Fintype J] (h : ℵ₀ ≤ #X) (lt : #Y < #X) :
    #(J → Y) < #X := by
  rcases finite_or_infinite Y with f|g
  · exact mk_lt_aleph0.trans_le h
  · rw [mk_arrow,lift_id,lift_id,mk_fintype J]
    exact (power_nat_le (aleph0_le_mk Y)).trans_lt lt

lemma moveOne (p : G → X) (ps : Function.Surjective p) (pc : Stable p)
    (q : G → Y) (qc : Stable q) (h : ℵ₀ ≤ #X) (lt : #Y < #X)
    (T : Finset G) (B : Set X) (hb : #B < #X) (x : G) :
    ∃ a : G, (∀ t ∈ T, q (t*a) = q t) ∧ p (x*a) ∉ B := by
  let r : G → (T → Y) := fun a t => q (t.val*a)
  let c := Function.invFun r
  let z := Function.surjInv ps
  by_contra! bad
  have onto : Function.Surjective (fun u : B × (T → Y) => p (z u.1.val * c u.2)) := by
    intro v
    obtain ⟨y,rfl⟩ := ps v
    let a := x⁻¹ * y
    let b := c (r a)
    have rr : r b = r a := Function.invFun_eq ⟨a,rfl⟩
    have pres (t) (ht : t ∈ T) : q (t*(a*b⁻¹)) = q t := by
      have eq : q (t*a) = q (t*b) := congrFun rr.symm ⟨t,ht⟩
      simpa only [mul_assoc,mul_inv_cancel,mul_one] using qc _ _ eq b⁻¹
    have mem : p (x*(a*b⁻¹)) ∈ B := bad _ pres
    refine ⟨(⟨_,mem⟩,r a),?_⟩
    change p (z (p (x*(a*b⁻¹))) * b) = p y
    rw [pc _ _ (Function.surjInv_eq ps _) b]
    simp [a,mul_assoc]
  have count := mk_le_of_surjective onto
  rw [mk_prod,lift_id,lift_id] at count
  exact (mul_lt_of_lt h hb (finiteArrow h lt)).not_ge count

/-- Avoid a small set on a finite configuration, fixing an arbitrary
finite list of coarser coordinates. No regularity of the cardinal is used. -/
lemma moveAll (p : G → X) (ps : Function.Surjective p) (pc : Stable p)
    (q : G → Y) (qc : Stable q) (h : ℵ₀ ≤ #X) (lt : #Y < #X)
    (T S : Finset G) (B : Set X) (hb : #B < #X) :
    ∃ a : G, (∀ t ∈ T, q (t*a) = q t) ∧ ∀ s ∈ S, p (s*a) ∉ B := by
  induction S using Finset.induction_on generalizing B with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert x F _ ih =>
    let z := Function.surjInv ps
    choose g hg avoid using fun u : B => moveOne p ps pc q qc h lt T B hb (z u.val)
    let bad := Set.range (fun uv : B × B => p (z uv.2.val * (g uv.1)⁻¹))
    have sz : #bad < #X := by
      have m : #(B × B) < #X := by
        rw [mk_prod,lift_id]
        exact mul_lt_of_lt h hb hb
      exact mk_range_le.trans_lt m
    obtain ⟨a,pres,no⟩ := ih (B ∪ bad) ((mk_union_le _ _).trans_lt (add_lt_of_lt h hb sz))
    by_cases ok : p (x*a) ∉ B
    · exact ⟨a,pres,(Finset.forall_mem_insert _ _ _).mpr ⟨ok,fun s hs m => no s hs (.inl m)⟩⟩
    push Not at ok
    let u : B := ⟨_,ok⟩
    refine ⟨a*g u,fun t ht => ?_,(Finset.forall_mem_insert _ _ _).mpr ⟨?_,?_⟩⟩
    · rw [← mul_assoc,qc _ _ (pres t ht),hg u t ht]
    · rw [← mul_assoc,← pc _ _ (Function.surjInv_eq ps u.val) (g u)]
      exact avoid u
    · intro s hs mem
      apply no s hs
      right
      refine ⟨(u,⟨_,mem⟩),?_⟩
      change p (z (p (s*(a*g u))) * (g u)⁻¹) = p (s*a)
      rw [pc _ _ (Function.surjInv_eq ps _)]
      simp [mul_assoc]

lemma pack (p : G → X) (ps : Function.Surjective p) (pc : Stable p)
    (q : G → Y) (qc : Stable q) (h : ℵ₀ ≤ #X) (lt : #Y < #X)
    (T S : I → Finset G) (size : #I ≤ #X) :
    ∃ a : I → G, (∀ i, ∀ t ∈ T i, q (t*a i) = q t) ∧
    ∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, p (x*a i) = p (y*a j) → i = j := by
  obtain ⟨ordI,wfI,cardI⟩ := exists_ord_eq_type_lt I
  let step (i : I) (v : ∀ j : I, j < i → G) := fun j : Set.Iio i =>
    (fun x => p (x*v j.val j.property)) '' (↑(S j.val) : Set G)
  have place (i : I) (v : ∀ j : I, j < i → G) :
      ∃ a : G, (∀ t ∈ T i, q (t*a) = q t) ∧
        ∀ x ∈ S i, p (x*a) ∉ ⋃ j, step i v j := by
    refine moveAll p ps pc q qc h lt (T i) (S i) _
      (fewUnion h ((mk_Iio_lt i cardI).trans_le size) _ fun j => ?_)
    exact (S j.val).finite_toSet.image _
  choose g spec using place
  let a : I → G := wellFounded_lt.fix g
  have ok (i : I) : (∀ t ∈ T i, q (t*a i) = q t) ∧
      ∀ x ∈ S i, p (x*a i) ∉ ⋃ j, step i (fun k _ => a k) j := by
    have eq : a i = g i (fun j _ => a j) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact spec i _
  have sep (i j : I) (ij : j < i) (x) (hx : x ∈ S i) (y) (hy : y ∈ S j) :
      p (x*a i) ≠ p (y*a j) := by
    intro eq
    exact (ok i).2 x hx (mem_iUnion.mpr ⟨⟨j,ij⟩,y,hy,eq.symm⟩)
  refine ⟨a,fun i => (ok i).1,?_⟩
  intro i j x hx y hy e
  exact le_antisymm (le_of_not_gt (fun g => sep _ _ g x hx y hy e))
    (le_of_not_gt (fun g => sep _ _ g y hy x hx e.symm))

def key (H : Subgroup G) (x : G) : G ⧸ H := QuotientGroup.mk (x⁻¹)

lemma keyEq {H : Subgroup G} {x y : G} : key H x = key H y ↔ x*y⁻¹ ∈ H := by
  unfold key
  rw [QuotientGroup.eq, inv_inv]

lemma keySurj (H : Subgroup G) : Function.Surjective (key H) := by
  intro i
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective i
  exact ⟨x⁻¹,by simp [key]⟩

lemma keyStable (H : Subgroup G) : Stable (key H) := by
  intro x y h a
  rw [keyEq] at h ⊢
  simpa [mul_assoc] using h

lemma refines {H K : Subgroup G} (le : K ≤ H) :
    ∀ x y, key K x = key K y → key H x = key H y :=
  fun _ _ eq => keyEq.mpr (le (keyEq.mp eq))

lemma larger {H K : Subgroup G} (le : K ≤ H) : #(G ⧸ H) ≤ #(G ⧸ K) := by
  let r := Function.surjInv (keySurj H)
  refine mk_le_of_injective (f := fun i => key K (r i)) ?_
  intro i j e
  have e' := refines le _ _ e
  rw [show key H (r i) = i from Function.surjInv_eq _ _,show key H (r j) = j from Function.surjInv_eq _ _] at e'
  exact e'

lemma orbit {h f : G → ℝ} (good : ∀ e : ℝ, 0 < e → ∀ S : Finset G,
    ∃ a : G, ∀ x ∈ S, |h (x*a) - f x| < e) :
    f ∈ closure (Set.range fun a : G => fun x : G => h (x*a)) := by
  rw [mem_closure_iff]
  intro o op ho
  have mem := op.mem_nhds ho
  rw [nhds_pi, Filter.mem_pi'] at mem
  obtain ⟨S,t,ht,sub⟩ := mem
  choose ε pos ball using fun x => Metric.mem_nhds_iff.mp (ht x)
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ x ∈ S, e < ε x := by
    rw [Filter.eventually_all_finset]
    exact fun x _ => (eventually_lt_nhds (pos x)).filter_mono nhdsWithin_le_nhds
  have posE : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,small⟩ := (posE.and ev).exists
  obtain ⟨a,ha⟩ := good e he S
  refine ⟨fun x => h (x*a),sub ?_,⟨a,rfl⟩⟩
  intro x hx
  apply ball x
  rw [Metric.mem_ball,Real.dist_eq]
  exact (ha x hx).trans (small x hx)


variable [TopologicalSpace G]

def Good (d : RightPseudometric G) (f : G → ℝ) : Prop :=
  (∀ x, |f x| ≤ 1) ∧ ∀ x y, |f x - f y| ≤ d.dist x y

def Local (d : RightPseudometric G) (p : G → X) (h : G → ℝ) : Prop :=
  (∀ x, |h x| ≤ 1) ∧ ∀ x y, p x = p y → |h x - h y| ≤ d.dist x y

def Approx (d : RightPseudometric G) (p : G → X) (h : G → ℝ) (e : ℝ) : Prop :=
  ∀ f, Good d f → ∀ S : Finset G, ∃ a : G,
    ∀ x ∈ S, ∀ y, p y = p (x*a) → |h y - f x| ≤ e

def Small (d : RightPseudometric G) (p : G → X) (e : ℝ) : Prop :=
  ∀ x y, p x = p y → d.dist x y ≤ e

def Models (A : Set G) (s : Finset (A × ℚ × ℚ)) (f : G → ℝ) : Prop :=
  ∀ t ∈ s, (t.2.1 : ℝ) < f t.1.val ∧ f t.1.val < (t.2.2 : ℝ)

lemma modelCount (d : RightPseudometric G) (A : Set G) (hi : ℵ₀ ≤ #X) (size : #A ≤ #X) :
    #{s : Finset (A × ℚ × ℚ) // ∃ f, Good d f ∧ Models A s f} ≤ #X := by
  apply (mk_set_le _).trans
  rcases finite_or_infinite (A × ℚ × ℚ) with fin|inf
  · exact mk_lt_aleph0.le.trans hi
  rw [mk_finset_of_infinite,mk_prod,lift_id,lift_id]
  exact mul_le_of_le hi size (mk_le_aleph0.trans hi)

/-- Realize a finite rational demand on a chosen net. All realized pieces
are right translates of the original test functions. -/
lemma store (d : RightPseudometric G) (p : G → X)
    (ps : Function.Surjective p) (pc : Stable p) (q : G → Y) (qc : Stable q)
    (hi : ℵ₀ ≤ #X) (lt : #Y < #X) (refineQ : ∀ x y, p x = p y → q x = q y)
    (A : Set G) (size : #A ≤ #X) (g : G → ℝ) (e : ℝ)
    (lg : Local d q g) (ap : Approx d q g e) :
    ∃ h : G → ℝ, Local d p h ∧
      (∀ r : ℝ, 0 ≤ r → Small d p r → ∀ x, |h x - g x| ≤ e + r) ∧
      ∀ s : Finset (A × ℚ × ℚ), (∃ f, Good d f ∧ Models A s f) →
        ∃ a, Models A s (fun x => h (x*a)) := by
  let J := {s : Finset (A × ℚ × ℚ) // ∃ f, Good d f ∧ Models A s f}
  choose f hf mf using fun i : J => i.property
  let F (i : J) := i.val.image (fun t => t.1.val)
  choose b matchB using fun i => ap (f i) (hf i) (F i)
  let S (i : J) := (F i).image (fun x => x*b i)
  obtain ⟨a,keep,sep⟩ := pack p ps pc q qc hi lt S S (modelCount d A hi size)
  let c (i : J) := b i * a i
  let used (u : X) (i : J) := ∃ x ∈ F i, p (x*c i) = u
  have uniq {u i j} (m : used u i) (n : used u j) : i = j := by
    obtain ⟨x,hx,xe⟩ := m
    obtain ⟨y,hy,ye⟩ := n
    apply sep i j (x*b i) (Finset.mem_image_of_mem _ hx) (y*b j) (Finset.mem_image_of_mem _ hy)
    simpa only [c,mul_assoc] using xe.trans ye.symm
  let h (x : G) := if o : ∃ i, used (p x) i then
      f o.choose (x * (c o.choose)⁻¹) else g x
  have val (x : G) (i) (hx : used (p x) i) : h x = f i (x*(c i)⁻¹) := by
    have o : ∃ i, used (p x) i := ⟨_,hx⟩
    unfold h
    rw [dif_pos o,uniq o.choose_spec hx]
  have other (x : G) (no : ¬ ∃ i, used (p x) i) : h x = g x := dif_neg no
  refine ⟨h,⟨?_,?_⟩,?_,?_⟩
  · intro x
    by_cases o : ∃ i, used (p x) i
    · rw [val _ _ o.choose_spec]
      exact (hf _).1 _
    · rw [other x o]
      exact lg.1 _
  · intro x y xy
    by_cases o : ∃ i, used (p x) i
    · obtain ⟨i,mi⟩ := o
      rw [val x i mi,val y i (by rwa [←xy]),← d.rightInvariant x y (c i)⁻¹]
      exact (hf _).2 _ _
    · rw [other x o,other y (by rwa [←xy])]
      exact lg.2 _ _ (refineQ x y xy)
  · intro r hr sm x
    by_cases o : ∃ i, used (p x) i
    · obtain ⟨i,mi⟩ := o
      rw [val x i mi]
      obtain ⟨y,hy,eq⟩ := mi
      have coarse : q x = q (y*b i) := by
        rw [← refineQ _ _ eq]
        unfold c
        rw [←mul_assoc]
        exact keep i _ (Finset.mem_image_of_mem _ hy)
      have old := matchB i y hy x coarse
      have dist : d.dist (x*(c i)⁻¹) y ≤ r := by
        rw [← d.rightInvariant _ _ (c i)]
        simpa [mul_assoc] using sm x _ eq.symm
      have diff := ((hf i).2 _ _).trans dist
      exact (abs_sub_le _ (f i y) _).trans (by rw [abs_sub_comm (f i y)]; linarith)
    · rw [other x o,sub_self,abs_zero]
      have hz : Good d (fun _ => 0) :=
        ⟨fun _ => by norm_num,fun x y => by simpa using d.nonneg x y⟩
      obtain ⟨z,hz'⟩ := ap _ hz {x}
      exact (abs_nonneg _).trans ((hz' x (by simp) (x*z) rfl).trans (by linarith))
  · intro s hs
    let i : J := ⟨s,hs⟩
    refine ⟨c i,?_⟩
    intro t ht
    have m : used (p (t.1.val*c i)) i :=
      ⟨t.1.val,Finset.mem_image_of_mem _ ht,rfl⟩
    dsimp only
    rw [val _ _ m,mul_inv_cancel_right]
    exact mf i t ht

def Fits (d : RightPseudometric G) (h : G → ℝ) (A : Set G) : Prop :=
  ∀ s : Finset (A × ℚ × ℚ), (∃ f, Good d f ∧ Models A s f) →
    ∃ a, Models A s (fun x => h (x*a))

lemma fitNear {d : RightPseudometric G} {p : G → X} (pc : Stable p)
    {h : G → ℝ} (lh : Local d p h) {A : Set G} (fit : Fits d h A)
    (δ : ℝ) (pos : 0 < δ) (net : ∀ x, ∃ u ∈ A, p u = p x ∧ d.dist u x ≤ δ)
    (f : G → ℝ) (hf : Good d f) (S : Finset G) :
    ∃ a : G, ∀ x ∈ S, |h (x*a) - f x| ≤ 3*δ := by
  choose u hu pu du using net
  choose l hl using fun x => exists_rat_btwn (show f (u x) - δ < f (u x) by linarith)
  choose r hr using fun x => exists_rat_btwn (show f (u x) < f (u x) + δ by linarith)
  let t (x : G) : A × ℚ × ℚ := (⟨u x,hu x⟩,l x,r x)
  have model : Models A (S.image t) f := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hl x).2,(hr x).1⟩
  obtain ⟨a,ha⟩ := fit _ ⟨f,hf,model⟩
  refine ⟨a, fun x hx => ?_⟩
  have y : (l x : ℝ) < h (u x*a) ∧ h (u x*a) < (r x : ℝ) :=
    ha (t x) (Finset.mem_image_of_mem _ hx)
  have z := lh.2 _ _ (pc _ _ (pu x) a)
  rw [d.rightInvariant] at z
  have b := hf.2 (u x) x
  rw [abs_le] at b z ⊢
  constructor <;> linarith [(hl x).1,(hr x).2,du x]

lemma improve (d : RightPseudometric G) (p : G → X)
    (ps : Function.Surjective p) (pc : Stable p) (q : G → Y) (qc : Stable q)
    (hi : ℵ₀ ≤ #X) (lt : #Y < #X) (refineQ : ∀ x y, p x = p y → q x = q y)
    (g : G → ℝ) (e : ℝ) (lg : Local d q g) (ap : Approx d q g e)
    (r : ℝ) (pos : 0 < r) (sm : Small d p r) :
    ∃ h : G → ℝ, Local d p h ∧ Approx d p h (4*r) ∧ ∀ x, |h x - g x| ≤ e + r := by
  let z := Function.surjInv ps
  obtain ⟨h,lh,near,fit⟩ := store d p ps pc q qc hi lt refineQ (range z) mk_range_le g e lg ap
  have net (x) : ∃ u ∈ range z, p u = p x ∧ d.dist u x ≤ r :=
    ⟨z (p x),⟨_,rfl⟩,Function.surjInv_eq ps _, sm _ _ (Function.surjInv_eq ps _)⟩
  refine ⟨h,lh,?_,near r pos.le sm⟩
  intro f hf S
  obtain ⟨a,ha⟩ := fitNear pc lh fit r pos net f hf S
  refine ⟨a,fun x hx y eq => ?_⟩
  exact (abs_sub_le _ (h (x*a)) _).trans
    (by linarith [(lh.2 _ _ eq).trans (sm _ _ eq),ha x hx])
def BaseAtOne (G : Type) [Group G] [TopologicalSpace G] :=
  ∀ U ∈ nhds (1 : G), ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ U

lemma tiny (base : BaseAtOne G) (d : RightPseudometric G) {ε : ℝ} (pos : 0 < ε) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ Small d (key H) ε := by
  have con : Continuous (fun x => d.dist x 1) :=
    d.continuous_dist.comp (continuous_id.prodMk continuous_const)
  obtain ⟨H,op,sub⟩ := base {x | d.dist x 1 < ε}
    ((isOpen_lt con continuous_const).mem_nhds (show d.dist 1 1 < ε by rw [d.self];exact pos))
  refine ⟨H,op,fun x y eq => ?_⟩
  have lt : d.dist (x*y⁻¹) 1 < ε := sub (keyEq.mp eq)
  rw [← d.rightInvariant x y y⁻¹,mul_inv_cancel]
  exact lt.le

lemma start (d : RightPseudometric G) :
    Local d (fun _ => ()) (fun _ => 0) ∧ Approx d (fun _ => ()) (fun _ => 0) 1 := by
  refine ⟨⟨fun _ => by norm_num,fun x y _ => by simpa using d.nonneg x y⟩,?_⟩
  intro f hf S
  exact ⟨1, fun x _ _ _ => by simpa using hf.1 x⟩

lemma aboveUnit (h : ℵ₀ ≤ #X) : #Unit < #X := mk_lt_aleph0.trans_le h

lemma meetOpen {H K : Subgroup G} (oH : IsOpen (H : Set G)) (oK : IsOpen (K : Set G)) :
    IsOpen (↑(H ⊓ K) : Set G) := oH.inter oK


/-- At stage n the group is partitioned into open cosets with oscillation
at most 2⁻ⁿ. Every finite pattern can be approximated with error at most
four times the oscillation bound, even when sampling anywhere in its coset. -/
def Level (d : RightPseudometric G) (n : ℕ) (s : Subgroup G × (G → ℝ)) : Prop :=
  IsOpen (s.1 : Set G) ∧ Local d (key s.1) s.2 ∧
  Approx d (key s.1) s.2 (4*(1/2:ℝ)^n) ∧ Small d (key s.1) ((1/2:ℝ)^n)

lemma firstLevel (base : BaseAtOne G) (d : RightPseudometric G) :
    ∃ s, Level d 0 s := by
  obtain ⟨H,oH,sm⟩ := tiny base d (show 0 < (1/2:ℝ)^0 by norm_num)
  refine ⟨(H,fun _ => 0),oH,⟨fun _ => by norm_num,fun x y _ => by simpa using d.nonneg x y⟩,?_,sm⟩
  intro f hf S
  refine ⟨1,fun x hx y _ => ?_⟩
  change |0 - f x| ≤ 4 * (1/2:ℝ)^0
  rw [zero_sub,abs_neg]
  exact (hf.1 x).trans (by norm_num)

lemma nextLevel (base : BaseAtOne G) (d : RightPseudometric G)
    (grow : ∀ H : Subgroup G, IsOpen (H : Set G) →
      ∃ K : Subgroup G, IsOpen (K : Set G) ∧ #(G ⧸ H) < #(G ⧸ K))
    (big : ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ℵ₀ ≤ #(G ⧸ H))
    (n : ℕ) (s : {s // Level d n s}) :
    ∃ t : {t // Level d (n+1) t}, ∀ x, dist (s.val.2 x) (t.val.2 x) ≤ 5*(1/2:ℝ)^n := by
  obtain ⟨op,lo,ap,_⟩ := s.property
  obtain ⟨K,oK,largerK⟩ := grow s.val.1 op
  obtain ⟨H,oH,largeH⟩ := big
  have pos : 0 < (1/2:ℝ)^(n+1) := by positivity
  obtain ⟨J,oJ,sJ⟩ := tiny base d pos
  let L := (s.val.1 ⊓ K) ⊓ (H ⊓ J)
  have ol : IsOpen (L : Set G) := meetOpen (meetOpen op oK) (meetOpen oH oJ)
  have large : ℵ₀ ≤ #(G ⧸ L) :=
    largeH.trans (larger (show L ≤ H from inf_le_right.trans inf_le_left))
  have lt : #(G ⧸ s.val.1) < #(G ⧸ L) :=
    largerK.trans_le (larger (show L ≤ K from inf_le_left.trans inf_le_right))
  have small : Small d (key L) ((1/2:ℝ)^(n+1)) :=
    fun x y eq => sJ x y (refines (inf_le_right.trans inf_le_right) x y eq)
  obtain ⟨h,lh,ah,near⟩ := improve d (key L) (keySurj L) (keyStable L)
    (key s.val.1) (keyStable _) large lt (refines (inf_le_left.trans inf_le_left)) _ _ lo ap _ pos small
  refine ⟨⟨(L,h),ol,lh,ah,small⟩,fun x => ?_⟩
  change dist (s.val.2 x) (h x) ≤ _
  rw [dist_comm,Real.dist_eq]
  exact (near x).trans (by rw [pow_succ]; linarith [show 0 ≤ (1/2:ℝ)^n by positivity])

variable [IsTopologicalGroup G]

lemma finiteIndex (base : BaseAtOne G) (fin : ∀ H : Subgroup G, IsOpen (H : Set G) →
    Finite (G ⧸ H)) :
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ := by
  let u := IsTopologicalGroup.rightUniformSpace G
  apply totallyBounded_iff_subset.mpr
  intro D hD
  change D ∈ Filter.comap (fun p : G × G => p.2*p.1⁻¹) (𝓝 1) at hD
  obtain ⟨U,hu,sub⟩ := Filter.mem_comap.mp hD
  obtain ⟨H,op,inc⟩ := base U hu
  have := fin H op
  let r := Function.surjInv (keySurj H)
  refine ⟨range r,subset_univ _,finite_range _,fun x _ => ?_⟩
  apply mem_iUnion₂.mpr
  refine ⟨r (key H x),⟨_,rfl⟩,?_⟩
  exact sub (show (x,r (key H x)) ∈ _ from inc (keyEq.mp (Function.surjInv_eq (keySurj H) _)))

lemma uc {h : G → ℝ} (control : ∀ ε : ℝ, 0 < ε → ∃ H : Subgroup G,
    IsOpen (H : Set G) ∧ ∀ x y, key H x = key H y → |h x - h y| < ε) :
    @UniformContinuous G ℝ (IsTopologicalGroup.rightUniformSpace G) _ h := by
  let u := IsTopologicalGroup.rightUniformSpace G
  apply uniformContinuous_def.mpr
  intro D hD
  obtain ⟨e,pos,sub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hD
  obtain ⟨H,op,hH⟩ := control e pos
  change _ ∈ Filter.comap (fun p : G × G => p.2*p.1⁻¹) (𝓝 1)
  refine Filter.mem_comap.mpr ⟨H,op.mem_nhds H.one_mem,?_⟩
  intro p hp
  apply sub
  change dist (h p.1) (h p.2) < e
  rw [Real.dist_eq]
  exact hH _ _ (keyEq.mpr hp).symm

def Realizes (d : RightPseudometric G) : Prop :=
  ∃ h : G → ℝ, (∃ B : ℝ, ∀ x, |h x| ≤ B) ∧
    @UniformContinuous G ℝ (IsTopologicalGroup.rightUniformSpace G) _ h ∧
    ∀ f : G → ℝ, Good d f → f ∈ closure (range fun a : G => fun x : G => h (x*a))

/-- Attainment of the largest index allows all precisions on one net. -/
lemma maximumIndex (base : BaseAtOne G) (d : RightPseudometric G)
    (H : Subgroup G) (oH : IsOpen (H : Set G)) (inf : ℵ₀ ≤ #(G ⧸ H))
    (ma : ∀ L : Subgroup G, IsOpen (L : Set G) → #(G ⧸ L) ≤ #(G ⧸ H)) : Realizes d := by
  choose K op sm using fun n : ℕ => tiny base d (show 0 < (1/2:ℝ)^n by positivity)
  let L (n : ℕ) := H ⊓ K n
  let r (n : ℕ) := Function.surjInv (keySurj (L n))
  let A := ⋃ n, range (r n)
  have size : #A ≤ #(G ⧸ H) := by
    have each : (⨆ n, #(range (r n))) ≤ #(G ⧸ H) := by
      apply ciSup_le'
      intro n
      exact mk_range_le.trans (ma (L n) (meetOpen oH (op n)))
    exact mk_iUnion_le_sum_mk.trans ((sum_le_mk_mul_iSup _).trans
      (mul_le_of_le inf (mk_le_aleph0.trans inf) each))
  have net {δ : ℝ} (pos : 0 < δ) (x : G) :
      ∃ u ∈ A, key H u = key H x ∧ d.dist u x ≤ δ := by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1/2:ℝ) < 1)
    let y := r n (key (L n) x)
    have eq : key (L n) y = key (L n) x := Function.surjInv_eq _ _
    exact ⟨y,mem_iUnion.mpr ⟨n,⟨_,rfl⟩⟩,refines inf_le_left _ _ eq,
      (sm n _ _ (refines inf_le_right _ _ eq)).trans hn.le⟩
  obtain ⟨h,lh,_,fit⟩ := store d (key H) (keySurj H) (keyStable H)
    (fun _ => ()) (fun _ _ _ _ => rfl) inf (aboveUnit inf) (fun _ _ _ => rfl)
    A size _ _ (start d).1 (start d).2
  refine ⟨h,⟨1,lh.1⟩,uc ?_,fun f hf => orbit ?_⟩
  · intro ε pos
    obtain ⟨J,oJ,sJ⟩ := tiny base d (half_pos pos)
    refine ⟨H ⊓ J,meetOpen oH oJ,fun x y eq => ?_⟩
    exact ((lh.2 x y (refines inf_le_left _ _ eq)).trans
      (sJ _ _ (refines inf_le_right _ _ eq))).trans_lt (half_lt_self pos)
  · intro ε pos S
    have p : 0 < ε/4 := by positivity
    obtain ⟨a,ha⟩ := fitNear (keyStable H) lh fit _ p (net p) f hf S
    exact ⟨a,fun x hx => (ha x hx).trans_lt (by linarith)⟩
lemma limitLevel (d : RightPseudometric G) (s : ∀ n : ℕ, {s // Level d n s})
    (near : ∀ n x, dist ((s n).val.2 x) ((s (n+1)).val.2 x) ≤ 5*(1/2:ℝ)^n) : Realizes d := by
  let g (n : ℕ) := (s n).val.2
  have conv (x : G) : ∃ a, Tendsto (fun n => g n x) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1/2) 5 (by norm_num) (fun n => near n x))
  choose h lim using conv
  have bd (n : ℕ) (x : G) : |g n x - h x| ≤ 10*(1/2:ℝ)^n := by
    rw [← Real.dist_eq]
    exact (dist_le_of_le_geometric_of_tendsto (1/2) 5 (by norm_num)
      (fun i => near i x) (lim x) n).trans (by ring_nf; exact le_rfl)
  have small (ε : ℝ) (pos : 0 < ε) : ∃ n : ℕ, 21*(1/2:ℝ)^n < ε := by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/21 by positivity)
      (by norm_num : (1/2:ℝ) < 1)
    exact ⟨n,by linarith⟩
  refine ⟨h,⟨1,?_⟩,uc ?_,fun f hf => orbit ?_⟩
  · intro x
    exact le_of_tendsto (lim x).abs (Eventually.of_forall fun n => (s n).property.2.1.1 x)
  · intro ε pos
    obtain ⟨n,hn⟩ := small ε pos
    obtain ⟨op,lo,_,sm⟩ := (s n).property
    refine ⟨(s n).val.1,op,fun x y xy => ?_⟩
    have a := bd n x
    have b := bd n y
    have c : |g n x - g n y| ≤ (1/2:ℝ)^n := (lo.2 x y xy).trans (sm _ _ xy)
    rw [abs_le] at a b c
    rw [abs_lt]
    constructor <;> linarith
  · intro ε pos S
    obtain ⟨n,hn⟩ := small ε pos
    obtain ⟨a,ha⟩ := (s n).property.2.2.1 f hf S
    refine ⟨a,fun x hx => ?_⟩
    have b := bd n (x*a)
    have c : |g n (x*a)-f x| ≤ 4*(1/2:ℝ)^n := ha x hx _ rfl
    rw [abs_le] at b c
    rw [abs_lt]
    constructor <;> linarith [show 0 < (1/2:ℝ)^n by positivity]

lemma growing (base : BaseAtOne G) (d : RightPseudometric G)
    (grow : ∀ H : Subgroup G, IsOpen (H : Set G) →
      ∃ K : Subgroup G, IsOpen (K : Set G) ∧ #(G ⧸ H) < #(G ⧸ K))
    (big : ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ℵ₀ ≤ #(G ⧸ H)) : Realizes d := by
  let next := fun n s => (nextLevel base d grow big n s).choose
  let seq : ∀ n, {s // Level d n s} :=
    Nat.rec (motive := fun n => {s // Level d n s})
      ⟨_,(firstLevel base d).choose_spec⟩ next
  exact limitLevel d seq fun n => (nextLevel base d grow big n (seq n)).choose_spec

end OpenSubgroups
end

open OpenSubgroups

theorem OMA.solution : OMA.R_arxiv_2606_06000_R3_H2_R1.H1 := by
  intro G _ _ _ _ base
  by_cases big : ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ℵ₀ ≤ #(G ⧸ H)
  · right
    intro d
    have ans : Realizes d := by
      by_cases grow : ∀ H : Subgroup G, IsOpen (H : Set G) →
          ∃ K : Subgroup G, IsOpen (K : Set G) ∧ #(G ⧸ H) < #(G ⧸ K)
      · exact growing base d grow big
      push Not at grow
      obtain ⟨H,oH,ma⟩ := grow
      obtain ⟨K,oK,inf⟩ := big
      exact maximumIndex base d H oH (inf.trans (ma K oK)) ma
    obtain ⟨h,bd,uc,yes⟩ := ans
    exact ⟨h,bd,uc,fun f hf => yes f hf⟩
  · left
    apply finiteIndex base
    intro H op
    exact mk_lt_aleph0_iff.mp (lt_of_not_ge fun h => big ⟨H,op,h⟩)
