import OMAStatements.S_mo_503576

-- Problem: mo-503576
-- Credit: @apullin
open OMA.S_mo_503576 Finset
open scoped Classical
noncomputable section
namespace BellProof
variable {R X Y Z : Type} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

@[simp] theorem sg {B : Type} [CommRing B] [Algebra R B]
    (f : ℕ → X →ₗ[R] B) (i : ℕ) (x : X) :
    subst R X f (gen R X i x) = f i x := by
  simp [subst, gen]

@[simp] theorem rg' (h : ℕ → ℕ) (i : ℕ) (x : X) :
    relab R X h (gen R X i x) = gen R X (h i) x := sg _ _ _

@[simp] theorem rd (i : ℕ) (x : X) : readLinear R X (gen R X i x) = x := by
  simp [readLinear]

theorem monoCost {A : Labels} {b : X → ℕ} {m n : ℕ} (h : m ≤ n) :
    sheet R X A b m ≤ sheet R X A b n := by
  apply Submodule.span_mono
  rintro y ⟨x,hx,rfl⟩
  exact ⟨x,hx.trans h,rfl⟩

theorem uncost {A : Labels} {b : X → ℕ} {n : ℕ} :
    sheet R X A b n ≤ sheet R X A (fun _ => 0) 0 := by
  apply Submodule.span_mono
  rintro y ⟨x,hx,rfl⟩
  exact ⟨x,by simp,rfl⟩

theorem coord (v : Pos R X) (A : Labels) : v.val A ∈ sheet R X A (fun _ => 0) 0 := by
  obtain ⟨n,hn⟩ := v.property.2.2 (fun _ => 0)
  exact uncost (hn A)

theorem equivSize (A B : Labels) (h : A.card = B.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f A ∧ A.image f = B := by
  let e := equivOfCardEq h
  let f : ℕ → ℕ := fun i => if hi : i ∈ A then e ⟨i,hi⟩ else 0
  have hf (i : A) : f i = e i := by simp [f,i.property]
  refine ⟨f, ?_, ?_⟩
  · intro i hi j hj hij
    exact congrArg Subtype.val (e.injective (Subtype.ext ((hf ⟨i,hi⟩).symm.trans
      (hij.trans (hf ⟨j,hj⟩)))))
  · ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact (hf ⟨i,hi⟩).symm ▸ (e ⟨i,hi⟩).property
    · intro hj
      obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
      exact mem_image.mpr ⟨i,i.property,(hf i).trans (congrArg Subtype.val hi)⟩

theorem costMove {A : Labels} {b : X → ℕ} {n : ℕ} {u : U R X}
    (hu : u ∈ sheet R X A b n) {f : ℕ → ℕ} (hf : Set.InjOn f A) :
    relab R X f u ∈ sheet R X (A.image f) b n := by
  induction hu using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  | mem u hu =>
    obtain ⟨x,hx,rfl⟩ := hu
    let y := x ∘ Function.invFunOn f A
    have hy (i) (hi : i ∈ A) : y (f i) = x i := by
      simp [y, hf.leftInvOn_invFunOn hi]
    apply Submodule.subset_span
    refine ⟨y,?_,?_⟩
    · rw [sum_image hf, sum_congr rfl (fun i hi => congrArg b (hy i hi))]
      exact hx
    · rw [prod_image hf,map_prod]
      exact prod_congr rfl fun i hi => by simp [hy i hi]

theorem costExists {A : Labels} (b : X → ℕ) {u : U R X}
    (hu : u ∈ sheet R X A (fun _ => 0) 0) : ∃ n, u ∈ sheet R X A b n := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,_,rfl⟩ := hu
    exact ⟨_,Submodule.subset_span ⟨x,le_rfl,rfl⟩⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    exact ⟨max m n, Submodule.add_mem _ (monoCost (le_max_left _ _) hm)
      (monoCost (le_max_right _ _) hn)⟩
  | smul _ _ _ ha =>
    obtain ⟨m,hm⟩ := ha
    exact ⟨m,Submodule.smul_mem _ _ hm⟩

theorem seriesIff (v : Labels → U R X) :
    v ∈ series R X ↔ v ∅ = 0 ∧
      (∀ A : Labels, ∀ h : ℕ → ℕ, Set.InjOn h A → relab R X h (v A) = v (A.image h)) ∧
      (∀ A, v A ∈ sheet R X A (fun _ => 0) 0) ∧
      ∃ n, ∀ A : Labels, n < A.card → v A = 0 := by
  constructor
  · intro hv
    obtain ⟨n,hn⟩ := hv.2.2 (fun _ => 1)
    refine ⟨hv.1,hv.2.1,coord ⟨v,hv⟩,n,fun A h => ?_⟩
    have hz : sheet R X A (fun _ => 1) n ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,_⟩
      simp [Nat.not_le.mpr h] at hx
    exact hz (hn A)
  · rintro ⟨hz,he,hs,N,hN⟩
    refine ⟨hz,he,fun b => ?_⟩
    choose c hc using fun k => costExists b (hs (range k))
    refine ⟨(range (N+1)).sup c,fun A => ?_⟩
    by_cases h : N < A.card
    · rw [hN _ h]; exact Submodule.zero_mem _
    obtain ⟨f,hf,hA⟩ := equivSize (range A.card) A (card_range _)
    have hh := costMove (hc A.card) hf
    rw [he _ _ hf,hA] at hh
    exact monoCost (le_sup (f := c) (mem_range.mpr (by omega : A.card < N+1))) hh

variable {A B J Q : Labels}

theorem bn (i : ℕ) : (block i).Nonempty := (numbering.symm i).property

@[simp] theorem cb (i : ℕ) : code (block i) = i := by
  rw [code,dif_pos (bn i)]
  exact numbering.apply_symm_apply i

theorem bc (h : A.Nonempty) : block (code A) = A := by
  simp [block,code,h]

theorem bi : Function.Injective block := Function.LeftInverse.injective cb

theorem bm {i : ℕ} (hi : i ∈ J) : block i ⊆ merge J :=
  fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩

theorem mn (h : J.Nonempty) : (merge J).Nonempty := by
  obtain ⟨i,hi⟩ := h
  exact (bn i).mono (bm hi)

theorem pm : J ∈ parts A ↔ merge J = A ∧ (J : Set ℕ).PairwiseDisjoint block := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩⟩
  intro i hi
  exact mem_image.mpr ⟨block i,mem_powerset.mpr (h.1 ▸ bm hi),cb i⟩

theorem subp (hp : J ∈ parts A) {i : ℕ} (hi : i ∈ J) : block i ⊆ A :=
  (pm.mp hp).1 ▸ bm hi

theorem pw (hp : J ∈ parts A) {i j k : ℕ} (hi : i ∈ J) (hj : j ∈ J)
    (hk : k ∈ block i) (hl : k ∈ block j) : i = j :=
  pairwiseDisjoint_iff.mp (pm.mp hp).2 hi hj ⟨k,mem_inter.mpr ⟨hk,hl⟩⟩

theorem covers (hp : J ∈ parts A) (k : ℕ) :
    k ∈ A ↔ ∃ i ∈ J, k ∈ block i := by
  rw [← (pm.mp hp).1]
  exact mem_biUnion

theorem mkpart (c : ∀ k, k ∈ A ↔ ∃ i ∈ J, k ∈ block i)
    (p : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ block i, k ∈ block j → i = j) : J ∈ parts A := by
  refine pm.mpr ⟨Finset.ext fun k => mem_biUnion.trans (c k).symm,pairwiseDisjoint_iff.mpr ?_⟩
  rintro i hi j hj ⟨k,hk⟩
  exact p _ hi _ hj k (mem_inter.mp hk).1 (mem_inter.mp hk).2

theorem ep (hp : J ∈ parts ∅) : J = ∅ := by
  by_contra h
  have := mn (nonempty_iff_ne_empty.mpr h)
  rw [(pm.mp hp).1] at this
  simp at this

theorem sp (h : A.Nonempty) : {code A} ∈ parts A := by
  simp [pm,merge,bc h]

theorem singlePart (hp : J ∈ parts {0}) : J = {code {0}} := by
  obtain ⟨i,hi,h⟩ := (covers hp 0).mp (by simp)
  have he (j) (hj : j ∈ J) : j = code {0} := by
    have hb : block j = {0} := by
      obtain ⟨k,hk⟩ := bn j
      have := mem_singleton.mp (subp hp hj hk)
      subst k
      exact Subset.antisymm (subp hp hj) (singleton_subset_iff.mpr hk)
    rw [← hb, cb]
  ext j
  rw [mem_singleton]
  exact ⟨he j,fun hj => (hj.trans (he _ hi).symm).symm ▸ hi⟩

def ren (h : ℕ → ℕ) (i : ℕ) := code ((block i).image h)

@[simp] theorem br (h : ℕ → ℕ) (i : ℕ) : block (ren h i) = (block i).image h :=
  bc ((bn i).image _)

theorem renPart (hp : J ∈ parts A) {h : ℕ → ℕ} (hh : Set.InjOn h A) :
    J.image (ren h) ∈ parts (A.image h) := by
  apply mkpart
  · intro k
    constructor
    · rintro hk
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
      obtain ⟨i,hi,hxi⟩ := (covers hp x).mp hx
      exact ⟨_,mem_image_of_mem (ren h) hi,by rw [br]; exact mem_image_of_mem _ hxi⟩
    · rintro ⟨i,hi,hk⟩
      obtain ⟨i,hi0,rfl⟩ := mem_image.mp hi
      rw [br] at hk
      exact Finset.image_mono h (subp hp hi0) hk
  · intro i hi j hj k hk hl
    obtain ⟨i,hi0,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj0,rfl⟩ := mem_image.mp hj
    rw [br] at hk hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨y,hy,e⟩ := mem_image.mp hl
    have := hh (subp hp hj0 hy) (subp hp hi0 hx) e
    subst y
    rw [pw hp hi0 hj0 hx hy]

theorem imInv {h g : ℕ → ℕ} (hl : Set.LeftInvOn g h A) :
    (A.image h).image g = A := by
  rw [image_image, image_congr (f := g ∘ h) (g := id) (fun _ hi => hl hi), image_id]

theorem renInv {h g : ℕ → ℕ} (hl : Set.LeftInvOn g h A) (hp : J ∈ parts A) :
    Set.LeftInvOn (ren g) (ren h) J := by
  intro i hi
  apply bi
  rw [br,br]
  exact imInv fun _ hk => hl (subp hp hi hk)

theorem renSum {M : Type} [AddCommMonoid M] {h : ℕ → ℕ} (hh : Set.InjOn h A)
    (f : Labels → M) :
    ∑ J ∈ parts (A.image h), f J = ∑ J ∈ parts A, f (J.image (ren h)) := by
  let g := Function.invFunOn h A
  have hl : Set.LeftInvOn g h A := hh.leftInvOn_invFunOn
  have hr : Set.LeftInvOn h g (A.image h) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    rw [hl hx]
  symm
  refine sum_nbij' (fun J => J.image (ren h)) (fun J => J.image (ren g))
    (fun J hp => renPart hp hh) (fun J hp => ?_)
    (fun J hp => imInv (renInv hl hp)) (fun J hp => imInv (renInv hr hp)) (fun _ _ => rfl)
  simpa only [imInv hl] using renPart hp hr.injOn

theorem onSheet {M : Type} [AddCommGroup M] [Module R M] (v : Pos R X)
    (A : Labels) (p q : U R X →ₗ[R] M)
    (h : ∀ x : ℕ → X, p (∏ i ∈ A, gen R X i (x i)) = q (∏ i ∈ A, gen R X i (x i))) :
    p (v.val A) = q (v.val A) := by
  have hu := coord v A
  generalize v.val A = z at hu ⊢
  induction hu using Submodule.span_induction with
  | mem _ hu => obtain ⟨x,_,rfl⟩ := hu; exact h x
  | zero => simp
  | add _ _ _ _ a b => simp [a,b]
  | smul _ _ _ a => simp [a]

@[simp] theorem eva (A : Labels) (v : Pos R X) : ev R X A v = v.val A := rfl

theorem moveSub (v : Pos R X) (h : ℕ → ℕ) (hi : Set.InjOn h J)
    (F G : ℕ → X →ₗ[R] U R Y) (t : ∀ i ∈ J, ∀ x, F (h i) x = G i x) :
    subst R X F (v.val (J.image h)) = subst R X G (v.val J) := by
  rw [← v.property.2.1 J h hi]
  apply onSheet v J ((subst R X F).comp (relab R X h)).toLinearMap (subst R X G).toLinearMap
  intro x
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, map_prod,rg',sg]
  exact prod_congr rfl fun i hi => t i hi _

theorem mulCost {b : X → ℕ} {m n : ℕ} {u w : U R X}
    (d : Disjoint A B) (hu : u ∈ sheet R X A b m) (hw : w ∈ sheet R X B b n) :
    u*w ∈ sheet R X (A ∪ B) b (m+n) := by
  induction hu using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a c => rw [add_mul]; exact Submodule.add_mem _ a c
  | smul _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a
  | mem _ hu =>
    obtain ⟨x,hx,rfl⟩ := hu
    induction hw using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ a c => rw [mul_add]; exact Submodule.add_mem _ a c
    | smul _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
    | mem _ hw =>
      obtain ⟨y,hy,rfl⟩ := hw
      let z := fun i => if i ∈ A then x i else y i
      have za (i) (hi : i ∈ A) : z i = x i := if_pos hi
      have zb (i) (hi : i ∈ B) : z i = y i :=
        if_neg (fun ha => disjoint_left.mp d ha hi)
      apply Submodule.subset_span
      refine ⟨z,?_,?_⟩
      · rw [sum_union d, sum_congr rfl (fun i hi => congrArg b (za i hi)),
          sum_congr rfl (fun i hi => congrArg b (zb i hi))]
        exact Nat.add_le_add hx hy
      · rw [prod_union d]
        exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by rw [za i hi])
          (prod_congr rfl fun i hi => by rw [zb i hi])

theorem prodCost (b : X → ℕ) (m : ℕ → ℕ) (u : ℕ → U R X)
    (hu : ∀ i, u i ∈ sheet R X (block i) b (m i))
    (d : (J : Set ℕ).PairwiseDisjoint block) :
    (∏ i ∈ J, u i) ∈ sheet R X (merge J) b (∑ i ∈ J, m i) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [merge,biUnion_empty,prod_empty,sum_empty]
    exact Submodule.subset_span ⟨fun _ => 0,by simp,by simp⟩
  | @insert i J hi ih =>
    rw [prod_insert hi,sum_insert hi,merge,biUnion_insert]
    apply mulCost _ (hu i) (ih (d.subset (by simp)))
    rw [merge,disjoint_biUnion_right]
    intro j hj
    exact d (by simp) (by simp [hj]) (by rintro rfl; contradiction)

theorem bellCost (f : X →ₗ[R] Pos R Y) (v : Pos R X) (b : Y → ℕ) :
    ∃ n, ∀ A, bell f v A ∈ sheet R Y A b n := by
  choose c hc using fun x => (f x).property.2.2 b
  obtain ⟨n,hn⟩ := v.property.2.2 c
  refine ⟨n,fun A => Submodule.sum_mem _ fun J hp => ?_⟩
  specialize hn J
  generalize v.val J = z at hn ⊢
  induction hn using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a d => rw [map_add]; exact Submodule.add_mem _ a d
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a
  | mem _ hu =>
    obtain ⟨x,hx,rfl⟩ := hu
    simp only [map_prod,sg,LinearMap.comp_apply,eva]
    have hh := prodCost b (fun i => c (x i)) (fun i => (f (x i)).val (block i))
      (fun i => hc _ _) (pm.mp hp).2
    rw [(pm.mp hp).1] at hh
    exact monoCost hx hh

theorem bellMem (f : X →ₗ[R] Pos R Y) (v : Pos R X) : bell f v ∈ series R Y := by
  refine ⟨sum_eq_zero (fun J hp => by rw [ep hp,v.property.1,map_zero]),?_,bellCost f v⟩
  intro A h hi
  unfold bell
  rw [map_sum,renSum hi]
  refine sum_congr rfl fun J hp => ?_
  rw [← v.property.2.1 J _ (renInv hi.leftInvOn_invFunOn hp).injOn]
  apply onSheet v J
    ((relab R Y h).comp (subst R X (fun i => (ev R Y (block i)).comp f))).toLinearMap
    ((subst R X (fun i => (ev R Y (block i)).comp f)).comp (relab R X (ren h))).toLinearMap
  intro x
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, map_prod,sg,rg',
    LinearMap.comp_apply,eva,br]
  exact prod_congr rfl fun i hii => (f (x i)).property.2.1 _ _ (hi.mono (subp hp hii))

theorem wordMem {n : ℕ} (hn : 0 < n) (x : X) : pureWord (R := R) n x ∈ series R X := by
  apply (seriesIff _).mpr
  refine ⟨by simp [pureWord, hn.ne],?_,?_,n,?_⟩
  · intro A h hi
    simp [pureWord, card_image_of_injOn hi, prod_image hi,apply_ite (relab R X h)]
  · intro A
    unfold pureWord
    split
    · exact Submodule.subset_span ⟨fun _ => x,by simp,rfl⟩
    · exact Submodule.zero_mem _
  · intro A h
    simp [pureWord,h.ne']

def unitL : X →ₗ[R] Pos R X where
  toFun x := ⟨_,wordMem (R := R) (by decide : 0 < 1) x⟩
  map_add' x y := by
    apply Subtype.ext
    funext A
    change pureWord 1 (x+y) A = pureWord (R := R) 1 x A + pureWord 1 y A
    by_cases h : A.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      simp [pureWord]
    · simp [pureWord,h]
  map_smul' r x := by
    apply Subtype.ext
    funext A
    change pureWord 1 (r • x) A = r • pureWord (R := R) 1 x A
    by_cases h : A.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      simp [pureWord]
    · simp [pureWord,h]

def bindL (f : X →ₗ[R] Pos R Y) : Pos R X →ₗ[R] Pos R Y where
  toFun v := ⟨_,bellMem f v⟩
  map_add' v w := by
    apply Subtype.ext
    funext A
    change bell f (v+w) A = bell f v A + bell f w A
    simp [bell,sum_add_distrib]
  map_smul' r v := by
    apply Subtype.ext
    funext A
    change bell f (r • v) A = r • bell f v A
    simp [bell,Finset.smul_sum]

def K (R : Type) [CommRing R] : Positive R where
  one := unitL
  bind := bindL
  letter _ := rfl
  formula _ _ := rfl

def outer (i : ℕ) := code (merge (block i))

@[simp] theorem bo (i : ℕ) : block (outer i) = merge (block i) := bc (mn (bn i))

theorem grouped (hj : J ∈ parts A) (hq : Q ∈ parts J) :
    Q.image outer ∈ parts A ∧ Set.InjOn outer Q ∧
    ∀ i ∈ Q, block i ∈ parts (block (outer i)) := by
  have uniq {i j k} (hi : i ∈ Q) (hj' : j ∈ Q)
      (hk : k ∈ block (outer i)) (hl : k ∈ block (outer j)) : i = j := by
    rw [bo] at hk hl
    obtain ⟨a,ha,hka⟩ := mem_biUnion.mp hk
    obtain ⟨b,hb,hkb⟩ := mem_biUnion.mp hl
    have e := pw hj (subp hq hi ha) (subp hq hj' hb) hka hkb
    subst b
    exact pw hq hi hj' ha hb
  refine ⟨mkpart ?_ ?_,?_,?_⟩
  · intro k
    constructor
    · intro hk
      obtain ⟨a,ha,hka⟩ := (covers hj k).mp hk
      obtain ⟨i,hi,hai⟩ := (covers hq a).mp ha
      exact ⟨_,mem_image_of_mem outer hi,by rw [bo];exact bm hai hka⟩
    · rintro ⟨u,hu,hk⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      rw [bo] at hk
      obtain ⟨a,ha,hka⟩ := mem_biUnion.mp hk
      exact subp hj (subp hq hi ha) hka
  · intro u hu v hv k hk hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hv
    rw [uniq hi hj' hk hl]
  · intro i hi j hj' e
    obtain ⟨k,hk⟩ := bn (outer i)
    exact uniq hi hj' hk (e ▸ hk)
  · intro i hi
    rw [bo]
    exact pm.mpr ⟨rfl,(pm.mp hj).2.subset (subp hq hi)⟩

theorem ungroup (hp : Q.image outer ∈ parts A) (hi : Set.InjOn outer Q)
    (hb : ∀ i ∈ Q, block i ∈ parts (block (outer i))) :
    merge Q ∈ parts A ∧ Q ∈ parts (merge Q) := by
  have uniq {i j k} (hi' : i ∈ Q) (hj : j ∈ Q)
      (hk : k ∈ block (outer i)) (hl : k ∈ block (outer j)) : i = j :=
    hi hi' hj (pw hp (mem_image_of_mem _ hi') (mem_image_of_mem _ hj) hk hl)
  constructor
  · apply mkpart
    · intro k
      constructor
      · intro hk
        obtain ⟨u,hu,hku⟩ := (covers hp k).mp hk
        obtain ⟨i,hi',rfl⟩ := mem_image.mp hu
        obtain ⟨a,ha,hka⟩ := (covers (hb i hi') k).mp hku
        exact ⟨a,bm hi' ha,hka⟩
      · rintro ⟨a,ha,hka⟩
        obtain ⟨i,hi',hai⟩ := mem_biUnion.mp ha
        exact subp hp (mem_image_of_mem _ hi') (subp (hb i hi') hai hka)
    · intro a ha b hbb k hk hl
      obtain ⟨i,hi',hai⟩ := mem_biUnion.mp ha
      obtain ⟨j,hj,hbj⟩ := mem_biUnion.mp hbb
      have e := uniq hi' hj (subp (hb i hi') hai hk) (subp (hb j hj) hbj hl)
      subst j
      exact pw (hb i hi') hai hbj hk hl
  · apply mkpart (fun k => mem_biUnion)
    intro i hi' j hj a ha haa
    obtain ⟨k,hk⟩ := bn a
    exact uniq hi' hj (subp (hb i hi') ha hk) (subp (hb j hj) haa hk)

variable {P : Labels}

def choices (P : Labels) := Fintype.piFinset (fun i : P => parts (block i.val))

def names (x : P → Labels) (i : ℕ) := if h : i ∈ P then code (x ⟨i,h⟩) else 0

theorem chosen {x : P → Labels} (hx : x ∈ choices P) (i : P) :
    block (names x i) = x i ∧ outer (names x i) = i := by
  have h := Fintype.mem_piFinset.mp hx i
  have hn : (x i).Nonempty := by
    obtain ⟨k,hk⟩ := bn i
    obtain ⟨j,hj,_⟩ := (covers h k).mp hk
    exact ⟨j,hj⟩
  have he : block (names x i) = x i := by simp [names,i.property,bc hn]
  exact ⟨he,by rw [outer,he,(pm.mp h).1,cb]⟩

theorem chInv {x : P → Labels} (hx : x ∈ choices P) :
    Set.LeftInvOn outer (names x) P :=
  fun i hi => (chosen hx ⟨i,hi⟩).2

def two (A : Labels) := (parts A).sigma parts

def fiber (A P : Labels) := (two A).filter fun z => z.2.image outer = P

def pairOf (x : P → Labels) : Σ _ : Labels, Labels :=
  ⟨merge (P.image (names x)), P.image (names x)⟩

theorem pairMem (hp : P ∈ parts A) {x : P → Labels} (hx : x ∈ choices P) :
    pairOf x ∈ fiber A P := by
  have he := imInv (chInv hx)
  apply mem_filter.mpr
  refine ⟨mem_sigma.mpr (ungroup (he.symm ▸ hp : (P.image (names x)).image outer ∈ parts A)
    ?_ ?_),he⟩
  · intro a ha b hb e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rw [chInv hx hi,chInv hx hj] at e
    rw [e]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rw [chInv hx hi,(chosen hx ⟨i,hi⟩).1]
    exact Fintype.mem_piFinset.mp hx ⟨i,hi⟩

theorem pairInj {x y : P → Labels} (hx : x ∈ choices P) (hy : y ∈ choices P)
    (e : pairOf x = pairOf y) : x = y := by
  have he : P.image (names x) = P.image (names y) := congrArg (fun z => z.2) e
  funext i
  have h := mem_image_of_mem (names x) i.property
  rw [he] at h
  obtain ⟨j,hj,hj'⟩ := mem_image.mp h
  have eq := congrArg outer hj'
  rw [chInv hy hj,(chosen hx i).2] at eq
  subst j
  rw [← (chosen hx i).1,← (chosen hy i).1,hj']

theorem pairOnto (z : Σ _ : Labels, Labels) (hz : z ∈ fiber A P) :
    ∃ x ∈ choices P, pairOf x = z := by
  rcases z with ⟨J,Q⟩
  obtain ⟨h,e⟩ := mem_filter.mp hz
  obtain ⟨hj,hq⟩ := mem_sigma.mp h
  change Q.image outer = P at e
  subst P
  have hg := grouped hj hq
  let g := Function.invFunOn outer Q
  have hl : Set.LeftInvOn g outer Q := hg.2.1.leftInvOn_invFunOn
  let x := fun i : ↥(Q.image outer) => block (g i)
  refine ⟨x,Fintype.mem_piFinset.mpr ?_,?_⟩
  · rintro ⟨u,hu⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    change block (g (outer i)) ∈ parts (block (outer i))
    rw [hl hi]
    exact hg.2.2 i hi
  · have hw : (Q.image outer).image (names x) = Q := by
      refine imInv (h := outer) ?_
      intro i hi
      have hu := mem_image_of_mem outer hi
      simp [names,hu,x,show g (outer i) = i from hl hi]
    unfold pairOf
    rw [hw,(pm.mp hq).1]

theorem rearrange {M : Type} [AddCommMonoid M] (F : Labels → Labels → M) (A : Labels) :
    ∑ J ∈ parts A, ∑ Q ∈ parts J, F J Q =
    ∑ P ∈ parts A, ∑ x ∈ choices P, F (pairOf x).1 (pairOf x).2 := by
  rw [sum_sigma']
  have hg : ∀ z ∈ two A, z.2.image outer ∈ parts A := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_sigma.mp hz
    exact (grouped ha hb).1
  rw [← sum_fiberwise_of_maps_to (g := fun z => z.2.image outer) hg]
  refine sum_congr rfl fun P hp => Eq.symm ?_
  exact sum_bij (fun x _ => pairOf x) (fun x hx => pairMem hp hx)
    (fun _ hx _ hy => pairInj hx hy) (fun z hz => by obtain ⟨x,hx,he⟩ := pairOnto z hz; exact ⟨x,hx,he⟩) (fun _ _ => rfl)

variable (k : Positive R)

def atBlocks (g : Y →ₗ[R] Pos R Z) :=
  subst R Y (fun i => (ev R Z (block i)).comp g)

theorem flatten (g : Y →ₗ[R] Pos R Z) (v : Pos R X)
    (f : X →ₗ[R] Pos R Y) (P : Labels) :
    (∑ x ∈ choices P, atBlocks g (atBlocks f (v.val (pairOf x).2))) =
    atBlocks ((k.bind g).comp f) (v.val P) := by
  have h (x : P → Labels) (hx : x ∈ choices P) :
      v.val (pairOf x).2 = relab R X (names x) (v.val P) :=
    (v.property.2.1 _ _ (chInv hx).injOn).symm
  rw [sum_congr rfl (fun x hx => congrArg (fun z => atBlocks g (atBlocks f z)) (h x hx))]
  have hu := coord v P
  generalize v.val P = z at hu ⊢
  induction hu using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => simp only [map_add,sum_add_distrib,a,b]
  | smul _ _ _ a => simp only [map_smul,← Finset.smul_sum,a]
  | mem _ hu =>
    obtain ⟨u,_,rfl⟩ := hu
    simp only [map_prod,rg',atBlocks,sg,LinearMap.comp_apply,eva,k.formula,bell]
    rw [← prod_coe_sort P,prod_univ_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← prod_coe_sort P]
    exact prod_congr rfl fun i _ => by rw [(chosen hx i).1]

theorem assoc (f : X →ₗ[R] Pos R Y) (g : Y →ₗ[R] Pos R Z) (v : Pos R X) :
    k.bind g (k.bind f v) = k.bind ((k.bind g).comp f) v := by
  apply Subtype.ext
  funext A
  simp only [k.formula,bell,map_sum]
  refine (rearrange (fun _ Q => atBlocks g (atBlocks f (v.val Q))) A).trans ?_
  exact sum_congr rfl fun P _ => flatten k g v f P

@[simp] theorem oneCoord (i : ℕ) (x : X) :
    (k.one x).val {i} = gen R X i x := by simp [k.letter,pureWord]

@[simp] theorem linOne (x : X) : linearPart R X (k.one x) = x := by
  simp [linearPart,oneCoord]

@[simp] theorem bindOne (f : X →ₗ[R] Pos R Y) (x : X) : k.bind f (k.one x) = f x := by
  apply Subtype.ext
  funext A
  rw [k.formula,bell]
  rcases A.eq_empty_or_nonempty with rfl|ha
  · rw [(f x).property.1]
    exact sum_eq_zero fun J hp => by rw [ep hp,(k.one x).property.1,map_zero]
  rw [sum_eq_single_of_mem _ (sp ha)]
  · simp [oneCoord,bc ha]
  intro J hp hn
  have hj : J.card ≠ 1 := by
    intro h
    obtain ⟨j,rfl⟩ := card_eq_one.mp h
    have he : block j = A := by simpa [merge] using (pm.mp hp).1
    exact hn (by rw [← he,cb])
  simp [k.letter,pureWord,hj]

theorem singletonCoord (v : Pos R X) (j : ℕ) : v.val {j} = gen R X j (linearPart R X v) := by
  have he : v.val {0} = gen R X 0 (readLinear R X (v.val {0})) := by
    apply onSheet v {0} LinearMap.id ((gen R X 0).comp (readLinear R X))
    intro x
    simp
  have h := v.property.2.1 {0} (fun _ => j) (by simp)
  rw [he,rg',image_singleton] at h
  exact h.symm

@[simp] theorem linBind (f : X →ₗ[R] Pos R Y) (v : Pos R X) :
    linearPart R Y (k.bind f v) = linearPart R Y (f (linearPart R X v)) := by
  change readLinear R Y ((k.bind f v).val {0}) = _
  rw [k.formula,bell,sum_eq_single_of_mem _ (sp (singleton_nonempty 0))]
  · rw [singletonCoord v,sg,LinearMap.comp_apply,eva,bc (singleton_nonempty 0)]
    rfl
  · intro J hp hn
    exact (hn (singlePart hp)).elim

def tag (i : ℕ) := code {i}

@[simp] theorem bt (i : ℕ) : block (tag i) = {i} := bc (singleton_nonempty _)

theorem tagPart (A : Labels) : A.image tag ∈ parts A := by
  apply mkpart
  · intro i
    simp [mem_image]
  · intro i hi j hj a ha hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    simp only [bt,mem_singleton] at ha hb
    rw [← ha,← hb]

theorem tagEq (hp : J ∈ parts A) (h : ∀ i ∈ J, (block i).card = 1) :
    J = A.image tag := by
  ext i
  constructor
  · intro hi
    obtain ⟨a,ha⟩ := card_eq_one.mp (h i hi)
    refine mem_image.mpr ⟨a,subp hp hi (by simp [ha]),bi ?_⟩
    rw [bt,ha]
  · intro hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj,haj⟩ := (covers hp a).mp ha
    obtain ⟨b,hb⟩ := card_eq_one.mp (h j hj)
    rw [hb,mem_singleton] at haj
    have e : tag a = j := bi (by rw [bt,hb,haj])
    rw [e]
    exact hj

theorem mapCoord (f : X →ₗ[R] Y) (v : Pos R X) (A : Labels) :
    (k.bind (k.one.comp f) v).val A = subst R X (fun i => (gen R Y i).comp f) (v.val A) := by
  rw [k.formula,bell,sum_eq_single_of_mem _ (tagPart A)]
  · apply moveSub v tag
    · intro i _ j _ e
      simpa using congrArg block e
    · intro i _ x
      simp [oneCoord]
  intro J hp hn
  obtain ⟨i,hi,he⟩ : ∃ i ∈ J, (block i).card ≠ 1 := by
    by_contra! h
    exact hn (tagEq hp h)
  let F := subst R X (fun j => (ev R Y (block j)).comp (k.one.comp f))
  apply onSheet v J F.toLinearMap 0
  intro x
  simp only [F, AlgHom.toLinearMap_apply, map_prod,sg,LinearMap.zero_apply]
  exact prod_eq_zero hi (by simp [k.letter,pureWord,he])

@[simp] theorem rightOne (v : Pos R X) : k.bind k.one v = v := by
  apply Subtype.ext
  funext A
  refine (mapCoord k (LinearMap.id (R := R) (M := X)) v A).trans ?_
  apply onSheet v A (subst R X (fun i => (gen R X i).comp LinearMap.id)).toLinearMap LinearMap.id
  intro x
  simp

theorem expand (f : Y →ₗ[R] T R X) (v : T R Y) :
    extend k f v = (v.1 + (f (linearPart R Y v.2)).1,
      k.bind ((LinearMap.snd R R _).comp f) v.2) := rfl

theorem splitEval (a : T R X →ₗ[R] X) (r : R) (v : Pos R X) :
    a (r,v) = a (0,v) + a (r,0) := by
  rw [← map_add]
  simp

theorem emIff (a : T R X →ₗ[R] X) : EM k a ↔ tensorLaws k a := by
  let L := a.comp (LinearMap.inr R R (Pos R X))
  let c := a.comp (LinearMap.inl R R (Pos R X))
  constructor
  · intro h
    refine ⟨h.1,?_,?_⟩
    · intro Y _ _ f v
      have he := h.2 ((LinearMap.inr R R _).comp f) (0,v)
      rw [expand,expand] at he
      change a ((0:R)+0,k.bind f v) =
        a ((0:R)+0,k.bind (k.one.comp (L.comp f)) v) at he
      rw [zero_add] at he
      exact he
    · intro Y _ _ g s v
      have ee : a.comp (s.prod (k.one.comp g)) = g + c.comp s := by
        apply LinearMap.ext
        intro y
        exact (splitEval a (s y) (k.one (g y))).trans (congrArg (· + c (s y)) (h.1 (g y)))
      have he := h.2 (s.prod (k.one.comp g)) (0,v)
      rw [ee,expand,expand] at he
      change a (0+s (linearPart R Y v), k.bind (k.one.comp g) v) =
        a ((0:R)+0,k.bind (k.one.comp (g + c.comp s)) v) at he
      rw [zero_add,zero_add,splitEval] at he
      exact he.symm
  · rintro ⟨h1,h2,h3⟩
    refine ⟨h1,?_⟩
    intro Y _ _ f v
    let s := (LinearMap.fst R R _).comp f
    let u := (LinearMap.snd R R _).comp f
    have ee : a.comp f = L.comp u + c.comp s := by
      apply LinearMap.ext
      intro y
      exact splitEval a (f y).1 (f y).2
    rw [ee,expand,expand]
    change a (v.1 + s (linearPart R Y v.2),k.bind u v.2) =
      a (v.1 + 0,k.bind (k.one.comp (L.comp u + c.comp s)) v.2)
    rw [add_zero,splitEval,splitEval a v.1]
    change L (k.bind u v.2) + c (v.1 + s (linearPart R Y v.2)) =
      L (k.bind (k.one.comp (L.comp u + c.comp s)) v.2) + c v.1
    rw [map_add,h2 u v.2,h3 (L.comp u) s v.2]
    ac_rfl

theorem extOne (f : X →ₗ[R] T R Y) (x : X) : extend k f (point k x) = f x := by
  rw [expand]
  change (0 + (f (linearPart R X (k.one x))).1,
    k.bind ((LinearMap.snd R R _).comp f) (k.one x)) = f x
  rw [linOne,bindOne,zero_add]
  rfl

theorem extId (v : T R X) : extend k (point k) v = v := by
  change (v.1 + 0,k.bind k.one v.2) = v
  rw [add_zero,rightOne]

theorem extAssoc (f : X →ₗ[R] T R Y) (g : Y →ₗ[R] T R Z) (v : T R X) :
    extend k g (extend k f v) = extend k ((extend k g).comp f) v := by
  rw [expand,expand,expand]
  simp only [LinearMap.comp_apply,expand,linBind,assoc,add_assoc]
  rfl

theorem extFst (f : X →ₗ[R] Y) (v : T R X) : (extend k ((point k).comp f) v).1 = v.1 :=
  add_zero _

theorem ordOfEm (a : T R X →ₗ[R] X) (h : EM k a) : ordinary k a := by
  obtain ⟨h1,h2,_⟩ := (emIff k a).mp h
  constructor
  · intro F _ _ _ _ g v
    rw [bindOne]
    exact h1 (g v)
  · intro F B _ _ _ _ _ _ _ _ g f v
    rw [assoc]
    exact h2 _ _

theorem composeLetter (f : X →ₗ[R] Pos R Y) (g : Z →ₗ[R] X) (v : Pos R Z) :
    k.bind f (k.bind (k.one.comp g) v) = k.bind (f.comp g) v := by
  rw [assoc]
  have h : (k.bind f).comp (k.one.comp g) = f.comp g := by
    apply LinearMap.ext
    intro z
    simp
  rw [h]

theorem emOfOrd (a : T R X →ₗ[R] X) (hc : covered k X)
    (hz : ∀ r, a (r,0) = 0) (ho : ordinary k a) : EM k a := by
  let L := a.comp (LinearMap.inr R R (Pos R X))
  have eval (z : Pos R (Pos R X)) :
      L (k.bind LinearMap.id z) = L (k.bind (k.one.comp L) z) := by
    obtain ⟨m,n,g,f,v,rfl⟩ := hc z
    rw [composeLetter,composeLetter,LinearMap.id_comp,← assoc]
    exact ho.2 g f v
  apply (emIff k a).mpr
  constructor
  · intro x
    let g : R →ₗ[R] X := (LinearMap.id (R := R) (M := R)).smulRight x
    have h := ho.1 g 1
    rw [bindOne] at h
    change L (k.one (g 1)) = g 1 at h
    have he : g 1 = x := one_smul R x
    rw [he] at h
    exact h
  constructor
  · intro Y _ _ f v
    have h := eval (k.bind (k.one.comp f) v)
    rw [composeLetter,composeLetter,LinearMap.id_comp] at h
    exact h
  · intro Y _ _ g s v
    have he : a.comp (LinearMap.inl R R (Pos R X)) = 0 := LinearMap.ext hz
    rw [he,LinearMap.zero_comp,add_zero,LinearMap.zero_apply,add_zero]

theorem annih (a : T R X →ₗ[R] X) (n : ℕ) (hn : 0 < n) (x : X) :
    ∃ v : Pos R X, v.val = pureWord n x ∧
      ∀ r : R, r • x = 0 → r • a (0,v) = 0 := by
  let v : Pos R X := ⟨_,wordMem hn x⟩
  refine ⟨v,rfl,fun r hr => ?_⟩
  have hv : r • v = 0 := by
    apply Subtype.ext
    funext A
    change r • pureWord (R := R) n x A = 0
    unfold pureWord
    split
    next h =>
      obtain ⟨i,hi⟩ := card_pos.mp (h.symm ▸ hn : 0 < A.card)
      rw [← prod_erase_mul _ _ hi,← mul_smul_comm,← map_smul,hr,map_zero,mul_zero]
    next => exact smul_zero _
  rw [← map_smul,Prod.smul_mk,hv,smul_zero]
  exact map_zero a

open PiTensorProduct in
theorem tensor (R X : Type) [CommRing R] [AddCommGroup X] [Module R X] (A : Labels) :
    ∃ t : PiTensorProduct R (fun _ : A => X) →ₗ[R] U R X, Function.Injective t ∧
      LinearMap.range t = sheet R X A (fun _ => 0) 0 ∧
      ∀ x : A → X, t (tprod R x) = ∏ i : A, gen R X i.val (x i) := by
  let t : PiTensorProduct R (fun _ : A => X) →ₗ[R] U R X :=
    lift ((MultilinearMap.mkPiAlgebra R A (U R X)).compLinearMap fun i => gen R X i.val)
  have ht (x : A → X) : t (tprod R x) = ∏ i : A, gen R X i.val (x i) := by
    simp [t]
  let w : ℕ → X →ₗ[R] PiTensorProduct R (fun _ : A => U R X) := fun i =>
    if h : i ∈ A then
      (singleAlgHom (R := R) (A := fun _ : A => U R X) ⟨i,h⟩).toLinearMap.comp (gen R X i)
    else 0
  let p := (PiTensorProduct.map (fun _ : A => readLinear R X)).comp (subst R X w).toLinearMap
  have hw (x : A → X) :
      (∏ i : A, w i.val (x i)) = tprod R (fun i : A => gen R X i.val (x i)) := by
    have hh (i : A) : w i.val (x i) = tprod R (Pi.mulSingle i (gen R X i.val (x i)) : A → U R X) := by
      simp only [w, dif_pos i.property]
      rfl
    simp_rw [hh]
    rw [← tprod_prod]
    congr 1
    funext i
    rw [prod_apply, prod_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.mulSingle_eq_of_ne (Ne.symm h)]
    · simp
  have left (z) : p (t z) = z := by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      rw [map_smul, map_smul, ht]
      simp only [p, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_prod, sg, hw,
        map_tprod, rd]
    | add x y hx hy => simp [hx,hy]
  refine ⟨t, Function.LeftInverse.injective (g := p) left, le_antisymm ?_ ?_, ht⟩
  · rintro _ ⟨z,rfl⟩
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      rw [map_smul, ht]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      let y : ℕ → X := fun i => if h : i ∈ A then x ⟨i,h⟩ else 0
      refine ⟨y, by simp, ?_⟩
      rw [← prod_coe_sort A (fun i => gen R X i (y i))]
      exact prod_congr rfl fun i _ => by simp [y,i.property]
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,_,rfl⟩
    exact ⟨tprod R (fun i : A => x i.val), (ht _).trans (prod_coe_sort A (fun i => gen R X i (x i)))⟩

end BellProof

open BellProof

theorem OMA.solution : type_of% @OMA.S_mo_503576.main := by
  intro R _
  refine ⟨?_,?_,?_,K R,?_,?_,?_,?_,?_⟩
  · intro X _ _ A
    exact tensor R X A
  · intro X _ _ v
    exact seriesIff v
  · intro X Y _ _ _ _ f v J h b hi hb
    apply moveSub v h hi
    intro i hii x
    rw [hb i hii]
  · intro X Y _ _ _ _ f x
    exact extOne _ f x
  · intro X _ _ v
    exact extId _ v
  · intro X Y Z _ _ _ _ _ _ f g v
    exact extAssoc _ f g v
  · intro X Y _ _ _ _ f v
    exact ⟨extFst (K R) f v,mapCoord (K R) f v.2⟩
  · intro X _ _ a
    exact ⟨emIff _ a,ordOfEm _ a,emOfOrd _ a,annih a⟩

end
