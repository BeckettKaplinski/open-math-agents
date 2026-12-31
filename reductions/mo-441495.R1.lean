import OMAStatements.S_mo_441495

-- Reduction mo-441495.R1 of Picard group of Fano varieties
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_441495_R1

open MvPolynomial OMA.S_mo_441495 Filter
universe u

/- Reduction for the Picard group of smooth projective Fano varieties.
   First reflect a counterexample to a countable field. On that field
   turn a local equation at each prime into a discrete order. This lets
   us pass from two tests on rational functions to saturation of the
   principal relations, and from generators to a basis. -/

-- Generate only the classes of prime divisors.
def H1 : Prop :=
    ∀ (K : Type) [Field K] [Countable K] [IsAlgClosed K] (p : ℕ) [CharP K p],
      p.Prime → ∀ (n d : ℕ) (I : Ideal (Forms K n)), SmoothProjective I d →
        (∃ m : ℕ, 0 < m ∧ ∃ s : Lift K n d → K,
          TwistedVolume I m s ∧ ∀ v, Frame I v → s v ≠ 0) →
        ∃ (r : ℕ) (B : Fin r → Divisors I d), ∀ P : {P // PrimeDivisor I d P},
          ∃ a : Fin r → ℤ, Principal (Finsupp.single P 1 - ∑ i, a i • B i)

-- One equation for a divisor on an open neighbourhood of its generic point.
def H2 : Prop :=
    ∀ (K : Type) [Field K] [Countable K] [IsAlgClosed K] (p : ℕ) [CharP K p],
      p.Prime → ∀ (n d : ℕ) (I : Ideal (Forms K n)), SmoothProjective I d →
      ∀ P : Ideal (Forms K n), PrimeDivisor I d P →
        ∃ z ∈ P, z ∉ I ∧ ∃ t ∉ P, ∀ a ∈ P, t*a ∈ I ⊔ Ideal.span {z}

-- Tame Kummer covers unramified along the prime divisors.
def H3 : Prop :=
    ∀ (K : Type) [Field K] [Countable K] [IsAlgClosed K] (p : ℕ) [CharP K p],
      p.Prime → ∀ (n d : ℕ) (I : Ideal (Forms K n)), SmoothProjective I d →
        (∃ m : ℕ, 0 < m ∧ ∃ s : Lift K n d → K,
          TwistedVolume I m s ∧ ∀ v, Frame I v → s v ≠ 0) →
        ∀ q : ℕ, q.Prime → q ≠ p →
        ∀ (r : ℕ) (f g : Forms K n), f.IsHomogeneous r → g.IsHomogeneous r →
          f ∉ I → g ∉ I →
          (∀ P : Ideal (Forms K n), PrimeDivisor I d P →
            ∃ u ∉ P, ∃ v ∉ P, ∃ A ∉ I, ∃ B ∉ I, f*v*B^q - g*u*A^q ∈ I) →
          ∃ (k : ℕ) (A B : Forms K n), A.IsHomogeneous k ∧ B.IsHomogeneous k ∧
            A ∉ I ∧ B ∉ I ∧ f*B^q - g*A^q ∈ I

-- A logarithmic differential represented by units along every divisor.
-- Its generic equality to each unit differential is tested on a dense open.
def H4 : Prop :=
    ∀ (K : Type) [Field K] [Countable K] [IsAlgClosed K] (p : ℕ) [CharP K p],
      p.Prime → ∀ (n d : ℕ) (I : Ideal (Forms K n)), SmoothProjective I d →
        (∃ m : ℕ, 0 < m ∧ ∃ s : Lift K n d → K,
          TwistedVolume I m s ∧ ∀ v, Frame I v → s v ≠ 0) →
        ∀ (r : ℕ) (f g : Forms K n), f.IsHomogeneous r → g.IsHomogeneous r →
          f ∉ I → g ∉ I →
          (∀ P : Ideal (Forms K n), PrimeDivisor I d P →
            ∃ u ∉ P, ∃ v ∉ P, ∃ b ∉ I, ∀ x, Cone I x → eval x b ≠ 0 →
              ∀ w, (∀ a ∈ I, derivAt a x w = 0) →
                eval x (g*u) * derivAt (f*v) x w = eval x (f*v) * derivAt (g*u) x w) →
          ∀ (E : Type) [Field E] (e : Forms K n →+* E), RingHom.ker e = I →
            ∀ D : E →+ E, (∀ a b, D (a*b) = D a*b + a*D b) → D (e f / e g) = 0

section

/- Countable descent. The filter below allows any finite collection of
   closure conditions to be imposed at once. A point s specifies countable
   parts of the types in use. We close under witnesses, including witnesses
   to failure of universal tests. Finite generation of ideals makes this
   work for arbitrary ideals, not only for individual polynomials. -/

private lemma skolem (α : Type*) (f : Finset α → Set α) (h : ∀ a, (f a).Countable) :
    ∃ s : Set α, s.Countable ∧ ∀ t : Finset α, ↑t ⊆ s → f t ⊆ s := by
  classical
  let g (s : Set α) := s ∪ ⋃ t : {t : Finset α // ↑t ⊆ s}, f t
  have gc (s) (hs : s.Countable) : (g s).Countable := by
    have := hs.to_subtype
    have : Countable {t : Finset α // ↑t ⊆ s} := by
      let j : {t : Finset α // ↑t ⊆ s} → Finset s := fun t =>
        t.1.preimage (Subtype.val : s → α) Subtype.val_injective.injOn
      have hj (t) : (j t).image Subtype.val = t.1 := by
        ext x
        simp only [j, Finset.mem_image, Finset.mem_preimage]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => ⟨⟨x, t.2 hx⟩, hx, rfl⟩⟩
      apply Function.Injective.countable (f := j)
      intro t u ht
      exact Subtype.ext (by rw [← hj t, ← hj u, ht])
    exact hs.union (Set.countable_iUnion (fun t => h t.val))
  let a (n : ℕ) := g^[n] ∅
  have hstep (n) : a (n+1) = g (a n) := Function.iterate_succ_apply' g n _
  have hm : Monotone a := monotone_nat_of_le_succ fun i => by
    rw [hstep]
    exact Set.subset_union_left
  have hc (n) : (a n).Countable := by
    induction n with
    | zero => exact Set.countable_empty
    | succ n ih => rw [hstep]; exact gc _ ih
  refine ⟨⋃ n, a n, Set.countable_iUnion hc, fun t ht => ?_⟩
  have u (x : t) : ∃ n, x.val ∈ a n := Set.mem_iUnion.mp (ht x.property)
  choose v hv using u
  let n := Finset.univ.sup v
  have hn : ↑t ⊆ a n := fun x hx => hm (Finset.le_sup (f := v) (Finset.mem_univ (⟨x,hx⟩ : t))) (hv ⟨x,hx⟩)
  exact Set.Subset.trans (Set.subset_iUnion (fun u : {u : Finset α // ↑u ⊆ a n} => f u.val) ⟨t, hn⟩)
    (Set.Subset.trans Set.subset_union_right (show g (a n) ⊆ ⋃ n, a n by rw [← hstep]; exact Set.subset_iUnion a _))

private lemma club (α : Type*) :
    ∃ l : Filter (Set α), l.NeBot ∧ (∀ᶠ s in l, s.Countable) ∧
    ∀ f : Finset α → Set α, (∀ t, (f t).Countable) →
      ∀ᶠ s in l, ∀ t : Finset α, ↑t ⊆ s → f t ⊆ s := by
  let l : Filter (Set α) := {
    sets := {p | ∃ f : Finset α → Set α, (∀ t, (f t).Countable) ∧
      ∀ s : Set α, s.Countable → (∀ t : Finset α, ↑t ⊆ s → f t ⊆ s) → s ∈ p}
    univ_sets := ⟨fun _ => ∅, fun _ => Set.countable_empty, fun _ _ _ => trivial⟩
    sets_of_superset := by
      rintro p q ⟨f,h,g⟩ hp
      exact ⟨f,h,fun s hs h' => hp (g s hs h')⟩
    inter_sets := by
      rintro p q ⟨f,hf,pf⟩ ⟨g,hg,qg⟩
      refine ⟨fun t => f t ∪ g t, fun t => (hf t).union (hg t), fun s hs h => ?_⟩
      exact ⟨pf s hs fun t ht => (Set.union_subset_iff.mp (h t ht)).1,
        qg s hs fun t ht => (Set.union_subset_iff.mp (h t ht)).2⟩ }
  refine ⟨l, ?_, ⟨fun _ => ∅, fun _ => Set.countable_empty, fun s h _ => h⟩,
    fun f hf => ⟨f,hf,fun _ _ h => h⟩⟩
  rw [neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨f,hf,h⟩
  obtain ⟨s,hs,hs'⟩ := skolem α f hf
  exact h s hs hs'

private lemma reflection :
    ∃ l : Filter (∀ α : Type u, Set α), l.NeBot ∧
      (∀ α, ∀ᶠ s in l, (s α).Countable) ∧
      (∀ (α β : Type u) (f : Finset α → Set β), (∀ t, (f t).Countable) →
        ∀ᶠ s in l, ∀ t : Finset α, ↑t ⊆ s α → f t ⊆ s β) ∧
      (∀ (α β : Type u), ∀ᶠ s in l, ∀ x ∈ s α, ∀ y ∈ s β, (x,y) ∈ s (α × β)) := by
  classical
  let Ω := Σ α : Type u, α
  let j (α : Type u) : α → Ω := fun a => ⟨α, a⟩
  have hj (α : Type u) : Function.Injective (j α) := by
    intro a b h
    exact eq_of_heq (Sigma.mk.inj h).2
  let p (s : Set Ω) (α : Type u) := j α ⁻¹' s
  obtain ⟨l,hl,hc,hf⟩ := club Ω
  refine ⟨l.map p, inferInstance, fun α => ?_, fun α β f h => ?_, fun α β => ?_⟩
  · rw [eventually_map]
    filter_upwards [hc] with s hs using hs.preimage (hj α)
  · rw [eventually_map]
    let g (t : Finset Ω) := j β '' f (t.preimage (j α) (hj α).injOn)
    filter_upwards [hf g (fun t => (h _).image _)] with s hs
    intro t ht x hx
    have hsub : ↑(t.image (j α)) ⊆ s := by simpa [Set.image_subset_iff, p] using ht
    apply hs _ hsub
    refine ⟨x, ?_, rfl⟩
    have he : (t.image (j α)).preimage (j α) (hj α).injOn = t := by
      ext a
      simp [Finset.mem_image, (hj α).eq_iff]
    rwa [he]
  · rw [eventually_map]
    let g (t : Finset Ω) := j (α × β) '' (p (↑t) α ×ˢ p (↑t) β)
    have hg (t : Finset Ω) : (g t).Countable :=
      (((t.finite_toSet.preimage (hj α).injOn).prod
        (t.finite_toSet.preimage (hj β).injOn)).image _).countable
    filter_upwards [hf g hg] with s hs
    intro x hx y hy
    apply hs {j α x, j β y} (by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hx, hy⟩)
    exact ⟨(x,y), by simp [p], rfl⟩

variable {l : Filter (∀ α : Type u, Set α)}
  (hf : ∀ (α β : Type u) (f : Finset α → Set β), (∀ t, (f t).Countable) →
    ∀ᶠ s in l, ∀ t : Finset α, ↑t ⊆ s α → f t ⊆ s β)
  (hp : ∀ (α β : Type u), ∀ᶠ s in l, ∀ x ∈ s α, ∀ y ∈ s β, (x,y) ∈ s (α × β))

include hf
private lemma keep {α : Type u} (x : α) : ∀ᶠ s in l, x ∈ s α := by
  filter_upwards [hf α α (fun _ => {x}) (fun _ => Set.countable_singleton _)] with s hs
  exact hs ∅ (by simp) (Set.mem_singleton _)

private lemma liftSet {α β : Type u} (f : α → Set β) (hc : ∀ x, (f x).Countable) :
    ∀ᶠ s in l, ∀ x ∈ s α, f x ⊆ s β := by
  classical
  filter_upwards [hf α β (fun t => ⋃ x ∈ t, f x)
    (fun t => t.finite_toSet.countable.biUnion (fun x _ => hc x))] with s hs
  intro x hx
  simpa using hs {x} (by simpa)

private lemma unary {α β : Type u} (f : α → β) :
    ∀ᶠ s in l, ∀ x ∈ s α, f x ∈ s β := by
  simpa using liftSet hf (fun x => {f x}) (fun _ => Set.countable_singleton _)

include hp in
private lemma binary {α β γ : Type u} (f : α → β → γ) :
    ∀ᶠ s in l, ∀ x ∈ s α, ∀ y ∈ s β, f x y ∈ s γ := by
  filter_upwards [hp α β, unary hf (Function.uncurry f)] with s h g
  exact fun x hx y hy => g _ (h x hx y hy)

private lemma witness {α β : Type u} {ι : Type*} [Countable ι] (r : ι → α → β → Prop) :
    ∀ᶠ s in l, ∀ x ∈ s α, ∀ i, (∃ y, r i x y) → ∃ y ∈ s β, r i x y := by
  classical
  let f (x : α) := ⋃ i : ι, ⋃ h : ∃ y, r i x y, {h.choose}
  have hc (x) : (f x).Countable :=
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_singleton _
  filter_upwards [liftSet hf f hc] with s hs x hx i h
  exact ⟨h.choose, hs _ hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨h, rfl⟩⟩), h.choose_spec⟩

private lemma tuple {α : Type u} (ι : Type) [Finite ι] :
    ∀ᶠ s in l, ∀ v : ι → α, v ∈ s (ι → α) ↔ ∀ i, v i ∈ s α := by
  classical
  let := Fintype.ofFinite ι
  filter_upwards [liftSet hf (fun v : ι → α => Set.range v) (fun _ => Set.countable_range _),
    hf α (ι → α) (fun t => {v | ∀ i, v i ∈ t})
      (fun t => Set.countable_pi fun _ => t.finite_toSet.countable)] with s h g v
  constructor
  · exact fun hv i => h _ hv ⟨i,rfl⟩
  · intro hv
    apply g (Finset.univ.image v)
    · simpa [Set.range_subset_iff]
    · exact fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)

variable (K : Type u) [Field K]

include hp in
private lemma smallField [IsAlgClosed K] (hc : ∀ᶠ s in l, (s K).Countable) :
    ∀ᶠ s in l, ∃ (L : Type) (_ : Field L) (_ : Countable L) (_ : IsAlgClosed L)
      (e : L →+* K), Set.range e = s K := by
  classical
  filter_upwards [hc, keep hf (0 : K), keep hf (1 : K), binary hf hp ((· + ·) : K → K → K),
    binary hf hp ((· * ·) : K → K → K), unary hf (Neg.neg : K → K),
    unary hf (Inv.inv : K → K), binary hf hp ((· + ·) : Polynomial K → Polynomial K → Polynomial K),
    liftSet hf (fun x : K => Set.range (fun i => Polynomial.monomial i x)) (fun _ => Set.countable_range _),
    witness hf (fun (_ : Unit) (p : Polynomial K) (x : K) => p.IsRoot x)] with s hs h0 h1 ha hm hn hi hadd hmo hroot
  let F : Subfield K :=
    { carrier := s K, zero_mem' := h0, one_mem' := h1, add_mem' := fun hx hy => ha _ hx _ hy,
      mul_mem' := fun hx hy => hm _ hx _ hy, neg_mem' := fun hx => hn _ hx, inv_mem' := hi }
  have hF : Countable F := hs.to_subtype
  obtain ⟨i,hinj⟩ := Countable.exists_injective_nat F
  let L := ↥(Set.range i)
  let j : L ≃ F := (Equiv.ofInjective i hinj).symm
  let : Field L := j.field
  let e : L →+* K := F.subtype.comp j.ringEquiv.toRingHom
  have he (x : L) : e x ∈ s K := (j x).property
  have hr : Set.range e = s K := by
    ext x
    exact ⟨by rintro ⟨a,rfl⟩; exact he a, fun hx => ⟨j.symm ⟨x,hx⟩, congrArg Subtype.val (j.apply_symm_apply _)⟩⟩
  refine ⟨L, inferInstance, inferInstance, ?_, e, hr⟩
  refine IsAlgClosed.of_exists_root L fun q hq hqi => ?_
  have hmem (p : Polynomial L) : p.map e ∈ s (Polynomial K) := by
    induction p using Polynomial.induction_on' with
    | add p q ih jh => rw [Polynomial.map_add]; exact hadd _ ih _ jh
    | monomial n a => rw [Polynomial.map_monomial]; exact hmo _ (he a) ⟨n,rfl⟩
  have hd : (q.map e).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact (Polynomial.degree_pos_of_irreducible hqi).ne'
  obtain ⟨x,hx,hqx⟩ := hroot _ (hmem q) () (IsAlgClosed.exists_root _ hd)
  obtain ⟨y,rfl⟩ := show x ∈ Set.range e from hr.symm ▸ hx
  refine ⟨y, e.injective ?_⟩
  rwa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply, ← map_zero e] at hqx

include hp in
private lemma smallPoly (σ : Type) [Finite σ] :
    ∀ᶠ s in l, ∀ (L : Type) [Field L] (e : L →+* K), Set.range e = s K →
    Set.range (MvPolynomial.map (σ := σ) e) = s (MvPolynomial σ K) := by
  classical
  filter_upwards [unary hf (C : K → MvPolynomial σ K),
    binary hf hp ((· + ·) : MvPolynomial σ K → MvPolynomial σ K → MvPolynomial σ K),
    liftSet hf (fun p : MvPolynomial σ K => Set.range fun i : σ => p * X i) (fun _ => Set.countable_range _),
    liftSet hf (fun p : MvPolynomial σ K => (↑p.coeffs : Set K)) (fun p => p.coeffs.finite_toSet.countable)]
    with s hC ha hx hc L _ e he
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    induction p using MvPolynomial.induction_on with
    | C a => rw [map_C]; exact hC _ (he ▸ Set.mem_range_self a)
    | add p q ih jh => rw [map_add]; exact ha _ ih _ jh
    | mul_X p i ih => rw [map_mul, map_X]; exact hx _ ih ⟨i,rfl⟩
  · intro p h
    rw [mem_range_map_iff_coeffs_subset, he]
    exact hc p h

private lemma family {α : Type u} :
    ∀ᶠ s in l, ∀ r : ℕ, ∀ v : Fin r → α, (⟨r,v⟩ : Σ k, Fin k → α) ∈ s (Σ k, Fin k → α) ↔
      ∀ i, v i ∈ s α := by
  classical
  let f (t : Finset α) := ⋃ r : ℕ, (fun v : Fin r → α => (⟨r,v⟩ : Σ k, Fin k → α)) ''
    {v | ∀ i, v i ∈ t}
  have hc (t) : (f t).Countable := Set.countable_iUnion fun r =>
    (Set.countable_pi (s := fun _ : Fin r => (↑t : Set α)) (fun _ => t.finite_toSet.countable)).image _
  filter_upwards [liftSet hf (fun v : Σ k, Fin k → α => Set.range v.2)
    (fun _ => Set.countable_range _), hf _ _ f hc] with s h g r v
  constructor
  · exact fun hv i => h _ hv ⟨i,rfl⟩
  · intro hv
    apply g (Finset.univ.image v)
    · simpa [Set.range_subset_iff]
    · exact Set.mem_iUnion.mpr ⟨r,v,fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i),rfl⟩

private lemma generators {R : Type u} [CommRing R] [IsNoetherianRing R] :
    ∀ᶠ s in l, ∀ J ∈ s (Ideal R), ∃ k : ℕ, ∃ g : Fin k → R,
      (∀ i, g i ∈ s R) ∧ Ideal.span (Set.range g) = J := by
  filter_upwards [family hf (α := R),
    witness hf (fun (_ : Unit) (J : Ideal R) (g : Σ k, Fin k → R) =>
      Ideal.span (Set.range g.2) = J)] with s hs h J hJ
  obtain ⟨k,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian J)
  obtain ⟨⟨r,v⟩,hv,he⟩ := h _ hJ () ⟨⟨k,g⟩,hg⟩
  exact ⟨r,v,(hs _ _).mp hv,he⟩

private lemma collect {α β : Type u} {ι : Type*} [Countable ι] (r : ι → α → Set β → Prop) :
    ∀ᶠ s in l, ∀ x ∈ s α, ∀ i, (∃ y, y.Countable ∧ r i x y) → ∃ y ⊆ s β, r i x y := by
  classical
  let f (x : α) := ⋃ i : ι, ⋃ h : ∃ y, y.Countable ∧ r i x y, h.choose
  have hc (x) : (f x).Countable :=
    Set.countable_iUnion fun _ => Set.countable_iUnion fun h => h.choose_spec.1
  filter_upwards [liftSet hf f hc] with s hs x hx i h
  exact ⟨h.choose, fun z hz => hs _ hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨h, hz⟩⟩),
    h.choose_spec.2⟩

include hp in
private lemma ideals (R : Type u) [CommRing R] [IsNoetherianRing R] :
    ∀ᶠ s in l, ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (f : A →+* R),
      Function.Injective f → Set.range f = s R →
      (∀ I : Ideal A, Ideal.map f I ∈ s (Ideal R)) ∧
      (∀ J ∈ s (Ideal R), Ideal.map f (Ideal.comap f J) = J) ∧
      (∀ I : Ideal A, Ideal.comap f (Ideal.map f I) = I) ∧
      (∀ I : Ideal A, (Ideal.map f I).IsPrime ↔ I.IsPrime) := by
  classical
  let T := Σ k, Fin k → R
  filter_upwards [generators hf (R := R), family hf (α := R),
    unary hf (fun g : T => Ideal.span (Set.range g.2)), hp T R,
    collect hf (fun (_ : Unit) (z : T × R) (s : Set R) =>
      ∃ c : Fin z.1.1 → R, (∀ i, c i ∈ s) ∧ ∑ i, c i * z.1.2 i = z.2),
    witness hf (fun (_ : Unit) (I : Ideal R) (z : R × R) =>
      z.1 * z.2 ∈ I ∧ z.1 ∉ I ∧ z.2 ∉ I), unary hf (@Prod.fst R R), unary hf (@Prod.snd R R)]
    with s hgen hfam hsp hpair hc hw hfst hsnd A _ _ f hi he
  have hr (x : A) : f x ∈ s R := he ▸ Set.mem_range_self x
  have hm (I : Ideal A) : Ideal.map f I ∈ s (Ideal R) := by
    obtain ⟨k,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
    change Ideal.span (Set.range g) = I at hg
    rw [← hg, Ideal.map_span, ← Set.range_comp]
    exact hsp _ ((hfam k (f ∘ g)).mpr fun i => hr _)
  have hmc (J) (hJ : J ∈ s (Ideal R)) : Ideal.map f (Ideal.comap f J) = J := by
    refine le_antisymm Ideal.map_comap_le ?_
    obtain ⟨k,g,hg,hJg⟩ := hgen J hJ
    rw [← hJg, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha⟩ := show g i ∈ Set.range f by rw [he]; exact hg i
    rw [← ha]
    apply Ideal.mem_map_of_mem
    rw [Ideal.mem_comap, ha]
    exact Ideal.subset_span (Set.mem_range_self i)
  have hcm (I : Ideal A) : Ideal.comap f (Ideal.map f I) = I := by
    refine le_antisymm ?_ Ideal.le_comap_map
    obtain ⟨k,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
    change Ideal.span (Set.range g) = I at hg
    rw [← hg, Ideal.map_span, ← Set.range_comp]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c,hc'⟩ := hx
    have ht := (hfam k (f ∘ g)).mpr fun i => hr _
    obtain ⟨t,ht',v,hv,hv'⟩ := hc _ (hpair _ ht _ (hr x)) ()
      ⟨Set.range c, Set.countable_range _, c, fun i => Set.mem_range_self i, hc'⟩
    have hvf (i) : ∃ a, f a = v i := show v i ∈ Set.range f by rw [he]; exact ht' (hv i)
    choose a ha using hvf
    apply Ideal.mem_span_range_iff_exists_fun.mpr
    refine ⟨a, hi ?_⟩
    simp only [map_sum, map_mul, ha]
    exact hv'
  refine ⟨hm,hmc,hcm,fun I => ⟨fun h => hcm I ▸ Ideal.comap_isPrime f (Ideal.map f I), fun h => ?_⟩⟩
  refine Ideal.isPrime_iff.mpr ⟨fun heq => h.ne_top (by rw [← hcm I,heq]; rfl), ?_⟩
  intro x y hxy
  by_contra! hbad
  obtain ⟨z,hz,hmul,hx,hy⟩ := hw _ (hm I) () ⟨(x,y),hxy,hbad⟩
  obtain ⟨a,ha⟩ := show z.1 ∈ Set.range f by rw [he]; exact hfst _ hz
  obtain ⟨b,hb⟩ := show z.2 ∈ Set.range f by rw [he]; exact hsnd _ hz
  have hab : a * b ∈ I := by
    rw [← hcm I, Ideal.mem_comap, map_mul,ha,hb]
    exact hmul
  rcases h.mem_or_mem hab with h' | h'
  · exact hx (ha ▸ Ideal.mem_map_of_mem f h')
  · exact hy (hb ▸ Ideal.mem_map_of_mem f h')

include hp in
private lemma dimensions (R : Type u) [CommRing R] [IsNoetherianRing R] :
    ∀ᶠ s in l, ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (f : A →+* R),
      Function.Injective f → Set.range f = s R →
      ∀ I : Ideal A, I.IsPrime → ringKrullDim (R ⧸ Ideal.map f I) = ringKrullDim (A ⧸ I) := by
  filter_upwards [ideals hf hp R, collect hf (fun (k : ℕ) (J : Ideal R) (S : Set (Ideal R)) =>
    ∃ v : Fin (k+1) → Ideal R, StrictMono v ∧ ∀ i, v i ∈ S ∧ J ≤ v i ∧ (v i).IsPrime)]
    with s hs hc A _ _ f hi he I hI
  obtain ⟨hm,hmc,hcm,pr⟩ := hs A f hi he
  let J := Ideal.map f I
  let Z := ↥(PrimeSpectrum.zeroLocus (I : Set A))
  let W := ↥(PrimeSpectrum.zeroLocus (J : Set R))
  have hJ : J.IsPrime := (pr I).mpr hI
  have nz : Nonempty Z := ⟨⟨⟨I,hI⟩,show I ≤ I from le_rfl⟩⟩
  have nw : Nonempty W := ⟨⟨⟨J,hJ⟩,show J ≤ J from le_rfl⟩⟩
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  change Order.krullDim W = Order.krullDim Z
  refine le_antisymm ?_ ?_
  · rw [Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length, WithBot.coe_le_coe]
    refine iSup_le fun p => ?_
    let v (i : Fin (p.length+1)) := (p i).val.asIdeal
    have hv : StrictMono v := fun _ _ h => p.strictMono h
    obtain ⟨S,hS,g,hg,hg'⟩ := hc _ (hm I) p.length ⟨Set.range v, Set.countable_range _,
      v,hv,fun i => ⟨Set.mem_range_self i,(p i).property,(p i).val.isPrime⟩⟩
    let w (i : Fin (p.length+1)) : Z :=
      ⟨⟨Ideal.comap f (g i), by have := (hg' i).2.2; exact Ideal.comap_isPrime _ _⟩,
        show I ≤ Ideal.comap f (g i) from Ideal.map_le_iff_le_comap.mp (hg' i).2.1⟩
    have hw : StrictMono w := by
      intro i j hij
      change Ideal.comap f (g i) < Ideal.comap f (g j)
      refine lt_of_le_not_ge (Ideal.comap_mono (hg hij).le) fun h => (hg hij).not_ge ?_
      have hh := Ideal.map_mono (f := f) h
      rwa [hmc _ (hS (hg' i).1),hmc _ (hS (hg' j).1)] at hh
    let q : LTSeries Z := ⟨p.length,w,fun i => hw Fin.castSucc_lt_succ⟩
    exact le_iSup (fun q : LTSeries Z => (q.length : WithTop ℕ)) q
  · let F (x : Z) : W :=
      ⟨⟨Ideal.map f x.val.asIdeal,(pr _).mpr x.val.isPrime⟩,
        show J ≤ Ideal.map f x.val.asIdeal from Ideal.map_mono x.property⟩
    apply Order.krullDim_le_of_strictMono F
    intro x y h
    change Ideal.map f x.val.asIdeal < Ideal.map f y.val.asIdeal
    refine lt_of_le_not_ge (Ideal.map_mono h.le) fun h' => h.not_ge ?_
    have hh := Ideal.comap_mono (f := f) h'
    rwa [hcm,hcm] at hh

end

section

variable {K : Type u} [Field K] {L : Type} [Field L] {n d : ℕ}

private lemma liftVec (e : L →+* K) {s : Set K} (he : Set.range e = s)
    {ι : Type} {v : ι → K} (hv : ∀ i, v i ∈ s) :
    ∃ w : ι → L, e ∘ w = v := by
  rw [← he] at hv
  choose w hw using hv
  exact ⟨w, funext hw⟩

private lemma liftTuple {α : Type} {β : Type u} {ι : Type} {f : α → β} {s : Set β}
    (he : Set.range f = s) {v : ι → β} (hv : ∀ i, v i ∈ s) : ∃ w : ι → α, f ∘ w = v := by
  rw [← he] at hv
  choose w hw using hv
  exact ⟨w, funext hw⟩

private lemma liftSum (e : L →+* K) {r : ℕ} (v : Fin r → Vec L n) (c : Fin r → L) :
    (∑ i, e (c i) • (e ∘ v i)) = 0 ↔ (∑ i, c i • v i) = 0 := by
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Function.comp_apply,
    smul_eq_mul, ← map_mul, ← map_sum, map_eq_zero_iff e e.injective]

private lemma chooseLin (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (t : Set V) :
    ∃ r : ℕ, ∃ v : Fin r → V, (∀ i, v i ∈ t) ∧ LinearIndependent F v ∧
      Module.finrank F (Submodule.span F t) = r := by
  obtain ⟨b,hb,hspan,hli⟩ := exists_linearIndependent F t
  have := hli.finite_of_isNoetherian
  let := Fintype.ofFinite b
  refine ⟨Fintype.card b,fun i => ((Fintype.equivFin b).symm i).val,fun i => hb (Subtype.property _),
    hli.comp _ (Fintype.equivFin b).symm.injective, ?_⟩
  rw [← hspan]
  have he : Set.range (Subtype.val : b → V) = b := by ext; simp
  exact (congrArg (fun t : Set V => Module.finrank F (Submodule.span F t)) he.symm).trans
    (finrank_span_eq_card hli)

private lemma boundLin {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {t : Set V} {r : ℕ} {v : Fin r → V} (hv : ∀ i, v i ∈ t)
    (hli : LinearIndependent F v) : r ≤ Module.finrank F (Submodule.span F t) := by
  have h := Submodule.finrank_mono (Submodule.span_mono (R := F) (show Set.range v ⊆ t from
    Set.range_subset_iff.mpr hv))
  simpa [finrank_span_eq_card hli] using h

private lemma mapComponent (e : L →+* K) (p : Forms L n) (k : ℕ) :
    MvPolynomial.map e (homogeneousComponent k p) = homogeneousComponent k (MvPolynomial.map e p) := by
  ext i
  simp only [coeff_map, coeff_homogeneousComponent]
  split <;> simp

private lemma homo_iff (e : L →+* K) (p : Forms L n) (k : ℕ) :
    (MvPolynomial.map e p).IsHomogeneous k ↔ p.IsHomogeneous k := by
  refine ⟨fun h i hi => h (d := i) ?_,fun h => h.map e⟩
  simpa [coeff_map] using hi

variable {l : Filter (∀ α : Type u, Set α)}
  (hf : ∀ (α β : Type u) (f : Finset α → Set β), (∀ t, (f t).Countable) →
    ∀ᶠ s in l, ∀ t : Finset α, ↑t ⊆ s α → f t ⊆ s β)
  (hp : ∀ (α β : Type u), ∀ᶠ s in l, ∀ x ∈ s α, ∀ y ∈ s β, (x,y) ∈ s (α × β))

include hf

private lemma independent (K : Type u) [Field K] (n : ℕ) :
    ∀ᶠ s in l, ∀ (L : Type) [Field L] (e : L →+* K), Set.range e = s K →
    ∀ (r : ℕ) (v : Fin r → Vec L n),
      LinearIndependent K (fun i => e ∘ v i) ↔ LinearIndependent L v := by
  filter_upwards [family hf (α := Vec K n), tuple hf (α := K) (Fin n),
    collect hf (fun (_ : Unit) (z : Σ r, Fin r → Vec K n) (T : Set K) =>
      ∃ c : Fin z.1 → K, (∀ i, c i ∈ T) ∧ (∑ i, c i • z.2 i) = 0 ∧ ∃ i, c i ≠ 0)]
    with s hs ht hw L _ e he r v
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h c h0 i
    exact (map_eq_zero_iff e e.injective).mp (h _ ((liftSum e v c).mpr h0) i)
  · intro h c h0 i
    by_contra hi
    have hv := (hs r (fun i => e ∘ v i)).mpr fun i =>
      (ht _).mpr fun j => he ▸ Set.mem_range_self (v i j)
    obtain ⟨t,hsub,b,hb,hb0,j,hj⟩ := hw _ hv ()
      ⟨Set.range c,Set.countable_range _,c,fun i => Set.mem_range_self i,h0,i,hi⟩
    obtain ⟨a,rfl⟩ := liftVec e he (v := b) fun i => hsub (hb i)
    exact hj (by change e (a j) = 0; rw [h a ((liftSum e v a).mp hb0) j, map_zero])

include hp in
private lemma jacobian (I : Ideal (Forms K n)) :
    ∀ᶠ s in l, ∀ (L : Type) [Field L] (e : L →+* K), Set.range e = s K →
    ∀ x : Vec L n,
      Module.finrank K (Submodule.span K
        ((fun f : Forms K n => fun i => eval (e ∘ x) (pderiv i f)) '' (I : Set (Forms K n)))) =
      Module.finrank L (Submodule.span L
        ((fun f : Forms L n => fun i => eval x (pderiv i f)) '' (Ideal.comap (MvPolynomial.map e) I : Set (Forms L n)))) := by
  let N (x : Vec K n) (f : Forms K n) := fun i => eval x (pderiv i f)
  filter_upwards [smallPoly hf hp K (Fin n), independent hf K n, tuple hf (α := K) (Fin n),
    collect hf (fun (r : ℕ) (x : Vec K n) (S : Set (Forms K n)) =>
      ∃ g : Fin r → Forms K n, (∀ i, g i ∈ S ∧ g i ∈ I) ∧ LinearIndependent K (fun i => N x (g i)))]
    with s hpol hli ht hw L _ e he x
  let M (f : Forms L n) := fun i => eval x (pderiv i f)
  let J := Ideal.comap (MvPolynomial.map e) I
  let y := e ∘ x
  have hy : y ∈ s (Vec K n) := (ht _).mpr fun i => he ▸ Set.mem_range_self (x i)
  have hN (f : Forms L n) : N y (MvPolynomial.map e f) = e ∘ M f := by
    ext i
    simp only [N,M,y,Function.comp_apply,pderiv_map,map_eval]
  change Module.finrank K (Submodule.span K (N y '' (I : Set (Forms K n)))) =
    Module.finrank L (Submodule.span L (M '' (J : Set (Forms L n))))
  apply le_antisymm
  · obtain ⟨r,v,hv,hl,hr⟩ := chooseLin K (N y '' (I : Set (Forms K n)))
    choose g hg hg' using hv
    have hlg : LinearIndependent K (fun i => N y (g i)) := by simpa only [hg'] using hl
    obtain ⟨t,hsub,b,hb,hbl⟩ := hw y hy r
      ⟨Set.range g,Set.countable_range _,g,fun i => ⟨Set.mem_range_self i,hg i⟩,hlg⟩
    obtain ⟨a,rfl⟩ := liftTuple (hpol L e he) (v := b) (fun i => hsub (hb i).1)
    rw [hr]
    refine boundLin (v := fun i => M (a i)) (fun i => ⟨a i,(hb i).2,rfl⟩) ?_
    apply (hli L e he r _).mp
    simpa only [Function.comp_apply,hN] using hbl
  · obtain ⟨r,v,hv,hl,hr⟩ := chooseLin L (M '' (J : Set (Forms L n)))
    choose g hg hg' using hv
    rw [hr]
    refine boundLin (v := fun i => e ∘ v i) (fun i => ⟨MvPolynomial.map e (g i), hg i, ?_⟩)
      ((hli L e he _ _).mpr hl)
    rw [hN, hg']

include hp in
private lemma cones (K : Type u) [Field K] (n : ℕ) :
    ∀ᶠ s in l, ∀ (L : Type) [Field L] (e : L →+* K), Set.range e = s K →
    ∀ P : Ideal (Forms L n),
      (∀ x, Cone (P.map (MvPolynomial.map e)) (e ∘ x) ↔ Cone P x) ∧
      ((∃ y, Cone (P.map (MvPolynomial.map e)) y) ↔ ∃ x, Cone P x) ∧
      ((∀ f ∈ P.map (MvPolynomial.map e), ∀ j, homogeneousComponent j f ∈ P.map (MvPolynomial.map e)) ↔
       (∀ f ∈ P, ∀ j, homogeneousComponent j f ∈ P)) := by
  filter_upwards [smallPoly hf hp K (Fin n), ideals hf hp (Forms K n), tuple hf (α := K) (Fin n),
    hp (Ideal (Forms K n)) (Vec K n),
    witness hf (fun (_ : Unit) (z : Ideal (Forms K n) × Vec K n) (f : Forms K n) =>
      f ∈ z.1 ∧ eval z.2 f ≠ 0),
    witness hf (fun (_ : Unit) (P : Ideal (Forms K n)) (y : Vec K n) => Cone P y),
    witness hf (fun (j : ℕ) (P : Ideal (Forms K n)) (f : Forms K n) =>
      f ∈ P ∧ homogeneousComponent j f ∉ P)]
    with s hpol hs ht hpair bad hw bh L _ e he P
  let f : Forms L n →+* Forms K n := MvPolynomial.map e
  have hr := hpol L e he
  obtain ⟨hm,_,hcm,_⟩ := hs _ f (MvPolynomial.map_injective e e.injective) hr
  have mem (a) : f a ∈ P.map f ↔ a ∈ P := by rw [← Ideal.mem_comap, hcm]
  have h (x : Vec L n) : Cone (P.map f) (e ∘ x) ↔ Cone P x := by
    have hx : e ∘ x = (0 : Vec K n) ↔ x = 0 := by
      simp only [funext_iff,Pi.zero_apply,Function.comp_apply,map_eq_zero_iff e e.injective]
    unfold Cone
    rw [ne_eq, hx]
    refine and_congr_right fun _ => ⟨fun h a ha => ?_,fun h a ha => ?_⟩
    · exact (map_eq_zero_iff e e.injective).mp (by rw [map_eval]; exact h _ ((mem a).mpr ha))
    · by_contra hn
      have hy : e ∘ x ∈ s (Vec K n) := (ht _).mpr fun i => he ▸ Set.mem_range_self (x i)
      obtain ⟨b,hb,hm',hne⟩ := bad _ (hpair _ (hm P) _ hy) () ⟨a,ha,hn⟩
      obtain ⟨c,rfl⟩ := show b ∈ Set.range f by rw [show Set.range f = _ from hr]; exact hb
      exact hne (by change eval (e ∘ x) (MvPolynomial.map e c) = 0
                    rw [← map_eval, h _ ((mem c).mp hm'), map_zero])
  refine ⟨h,⟨fun hex => ?_,fun ⟨x,hx⟩ => ⟨_,(h x).mpr hx⟩⟩, ⟨?_,?_⟩⟩
  · obtain ⟨y,hy,hc⟩ := hw _ (hm P) () hex
    obtain ⟨x,rfl⟩ := liftVec e he ((ht y).mp hy)
    exact ⟨x,(h x).mp hc⟩
  · intro g a ha j
    apply (mem _).mp
    rw [show f = _ from (rfl : f = MvPolynomial.map e), mapComponent]
    exact g _ ((mem a).mpr ha) j
  · intro g a ha j
    by_contra hn
    obtain ⟨b,hb,hm',hne⟩ := bh _ (hm P) j ⟨a,ha,hn⟩
    obtain ⟨c,rfl⟩ := show b ∈ Set.range f by rw [show Set.range f = _ from hr]; exact hb
    apply hne
    rw [show f = MvPolynomial.map e from rfl, ← mapComponent]
    exact (mem _).mpr (g _ ((mem _).mp hm') _)

include hp in
private lemma descendSmooth (I : Ideal (Forms K n)) (hI : SmoothProjective I d) :
    ∀ᶠ s in l, ∀ (L : Type) [Field L] (e : L →+* K), Set.range e = s K →
      SmoothProjective (I.comap (MvPolynomial.map e)) d := by
  filter_upwards [keep hf I, smallPoly hf hp K (Fin n), ideals hf hp (Forms K n),
    dimensions hf hp (Forms K n), cones hf hp K n, jacobian hf hp I]
    with s hi hr hs hd hc hj L _ e he
  have h := hr L e he
  let f : Forms L n →+* Forms K n := MvPolynomial.map e
  let J := I.comap f
  have hf' : Function.Injective f := MvPolynomial.map_injective e e.injective
  have heq : J.map f = I := (hs _ f hf' h).2.1 _ hi
  obtain ⟨hpI,hh,hx,hdim,hn⟩ := hI
  have hpJ : J.IsPrime := Ideal.comap_isPrime f I
  have dim := hd _ f hf' h J hpJ
  have cone := hc L e he J
  unfold f at heq dim
  rw [heq] at cone dim
  refine ⟨hpJ,cone.2.2.mp hh,cone.2.1.mp hx,dim.symm.trans hdim,?_⟩
  intro x hc'
  have hn' := hn _ ((cone.1 x).mpr hc')
  dsimp only at hn' ⊢
  rwa [← hj L e he x]

include hp in
private lemma frames (I : Ideal (Forms K n)) (d : ℕ) :
    ∀ᶠ s in l, ∀ (L : Type) [Field L] (e : L →+* K), Set.range e = s K →
      ∀ v : Lift L n d, Frame (I.comap (MvPolynomial.map e)) v → Frame I (fun i => e ∘ v i) := by
  filter_upwards [keep hf I, smallPoly hf hp K (Fin n), ideals hf hp (Forms K n),
    cones hf hp K n, independent hf K n, tuple hf (α := K) (Fin n),hp (Vec K n) (Vec K n),
    witness hf (fun (_ : Unit) (z : Vec K n × Vec K n) (f : Forms K n) =>
      f ∈ I ∧ derivAt f z.1 z.2 ≠ 0)]
    with s hi hr hs hc hl ht hpair hw L _ e he v hv
  have h := hr L e he
  let f : Forms L n →+* Forms K n := MvPolynomial.map e
  have heq : (I.comap f).map f = I :=
    (hs _ f (MvPolynomial.map_injective e e.injective) h).2.1 _ hi
  have cone := (hc L e he (I.comap f)).1 (v 0)
  unfold f at heq
  rw [heq] at cone
  refine ⟨cone.mpr hv.1, (hl L e he _ v).mpr hv.2.1, ?_⟩
  intro j p hp'
  by_contra hn
  have hx (i) : e ∘ v i ∈ s (Vec K n) := (ht _).mpr fun k => he ▸ Set.mem_range_self (v i k)
  obtain ⟨b,hb,hm',hne⟩ := hw _ (hpair _ (hx 0) _ (hx j.succ)) () ⟨p,hp',hn⟩
  obtain ⟨c,rfl⟩ := show b ∈ Set.range (MvPolynomial.map (σ := Fin n) e) by rw [h]; exact hb
  apply hne
  have h0 := congrArg e (hv.2.2 j c hm')
  simpa only [derivAt, map_sum, map_mul, map_eval, pderiv_map, Function.comp_apply,map_zero] using h0

omit hf in
private lemma covariance (e : L →+* K) (I : Ideal (Forms K n)) {m : ℕ}
    {t : Lift K n d → K} (ht : TwistedVolume I m t)
    (g : Lift L n d → L) (hg : ∀ v, e (g v) = t (fun i => e ∘ v i))
    (fr : ∀ v : Lift L n d, Frame (I.comap (MvPolynomial.map e)) v → Frame I (fun i => e ∘ v i))
    (v w : Lift L n d) (hv : Frame (I.comap (MvPolynomial.map e)) v)
    (hw : Frame (I.comap (MvPolynomial.map e)) w)
    (a : L) (A : Matrix (Fin d) (Fin d) L) (b : Vec L d)
    (ha : a ≠ 0) (hA : A.det ≠ 0) (hw0 : w 0 = a • v 0)
    (hw' : ∀ j : Fin d, w j.succ = a • (∑ i, A i j • v i.succ) + b j • v 0) :
    g w = a * A.det ^ m * g v := by
  apply e.injective
  rw [hg, map_mul, map_mul, map_pow, hg, RingHom.map_det]
  refine ht.2 _ _ (fr _ hv) (fr _ hw) (e a) (e.mapMatrix A) (e ∘ b)
    (by simpa using ha) (by rw [← RingHom.map_det]; simpa using hA) ?_ ?_
  · ext i
    simp [hw0]
  · intro j
    ext i
    simp [hw',Finset.sum_apply]

include hp in
private lemma descendVolume (I : Ideal (Forms K n)) {m : ℕ}
    {t : Lift K n d → K} (ht : TwistedVolume I m t) (hn : ∀ v, Frame I v → t v ≠ 0) :
    ∀ᶠ s in l, ∀ (L : Type) [Field L] (e : L →+* K), Set.range e = s K →
      ∃ g : Lift L n d → L, TwistedVolume (I.comap (MvPolynomial.map e)) m g ∧
        ∀ v, Frame (I.comap (MvPolynomial.map e)) v → g v ≠ 0 := by
  let T := MvPolynomial (Fin (d+1) × Fin n) K
  filter_upwards [frames hf hp I d, tuple hf (α := K) (Fin n),
    tuple hf (α := Vec K n) (Fin (d+1)),unary hf t,smallPoly hf hp K (Fin (d+1) × Fin n),
    witness hf (fun (_ : Unit) (v : Lift K n d) (z : T × T) =>
      eval (Function.uncurry v) z.2 ≠ 0 ∧ ∀ w, Frame I w → eval (Function.uncurry w) z.2 ≠ 0 →
      t w * eval (Function.uncurry w) z.2 = eval (Function.uncurry w) z.1),
    unary hf (@Prod.fst T T), unary hf (@Prod.snd T T)]
    with s hf' hx hv hval hpol hw hfst hsnd L _ e he
  let lift (v : Lift L n d) : Lift K n d := fun i => e ∘ v i
  have hv' (v) : lift v ∈ s (Lift K n d) := (hv _).mpr fun i =>
    (hx _).mpr fun j => he ▸ Set.mem_range_self (v i j)
  have hex (v) : ∃ a, e a = t (lift v) :=
    show t (lift v) ∈ Set.range e from he.symm ▸ hval _ (hv' v)
  choose g hg using hex
  have fr := hf' L e he
  refine ⟨g, ⟨?_,covariance e I ht g hg fr⟩,?_⟩
  · intro v hfr
    obtain ⟨P,Q,hQ,hPQ⟩ := ht.1 _ (fr _ hfr)
    obtain ⟨z,hz,hzQ,hzPQ⟩ := hw _ (hv' v) () ⟨(P,Q),hQ,hPQ⟩
    have hr := hpol L e he
    obtain ⟨p,hp'⟩ := show z.1 ∈ Set.range (MvPolynomial.map (σ := Fin (d+1) × Fin n) e) by
      rw [hr]; exact hfst _ hz
    obtain ⟨q,hq'⟩ := show z.2 ∈ Set.range (MvPolynomial.map (σ := Fin (d+1) × Fin n) e) by
      rw [hr]; exact hsnd _ hz
    have ev (w : Lift L n d) (b : MvPolynomial (Fin (d+1) × Fin n) L) :
        e (eval (Function.uncurry w) b) = eval (Function.uncurry (lift w)) (MvPolynomial.map e b) :=
      map_eval _ _ _
    refine ⟨p,q,fun h => hzQ ?_,fun w hw' h => e.injective ?_⟩
    · rw [← hq', ← ev,h,map_zero]
    · rw [map_mul,hg,ev,ev,hp',hq']
      apply hzPQ _ (fr _ hw')
      rw [← hq', ← ev]
      exact fun h0 => h ((map_eq_zero_iff e e.injective).mp h0)
  · intro v hv'' h0
    apply hn _ (fr _ hv'')
    change t (lift v) = 0
    rw [← hg,h0,map_zero]

include hp in
private lemma orders (K : Type u) [Field K] (n : ℕ) :
    ∀ᶠ s in l, ∀ (L : Type) [Field L] (e : L →+* K), Set.range e = s K →
      let f : Forms L n →+* Forms K n := MvPolynomial.map e
      ∀ (I P : Ideal (Forms L n)) (a : Forms L n) (k : ℕ),
        OrderEquals (I.map f) (P.map f) (f a) k ↔ OrderEquals I P a k := by
  let R := Forms K n
  filter_upwards [smallPoly hf hp K (Fin n), ideals hf hp R, hp (Ideal R) (Ideal R),
    hp (Ideal R × Ideal R) R,
    witness hf (fun (k : ℕ) (z : (Ideal R × Ideal R) × R) (u : R) =>
      u ∉ z.1.2 ∧ u * z.2 ∈ z.1.1 ⊔ z.1.2 ^ k)]
    with s hpol hs hp₁ hp₂ hw L _ e he
  intro f I P a k
  have hr : Set.range f = s R := hpol L e he
  obtain ⟨hm,_,hcm,_⟩ := hs _ f (MvPolynomial.map_injective e e.injective) hr
  have mem (J : Ideal (Forms L n)) (x) : f x ∈ J.map f ↔ x ∈ J := by
    rw [← Ideal.mem_comap, hcm]
  have mul (u) (j : ℕ) : f u * f a ∈ I.map f ⊔ P.map f ^ j ↔ u * a ∈ I ⊔ P ^ j := by
    rw [← map_mul, ← Ideal.map_pow, ← Ideal.map_sup, mem]
  have h (j : ℕ) : OrderAtLeast (I.map f) (P.map f) (f a) j ↔ OrderAtLeast I P a j := by
    constructor
    · intro h
      have hz := hp₂ _ (hp₁ _ (hm I) _ (hm P)) _ (show f a ∈ s R by rw [← hr]; exact Set.mem_range_self _)
      obtain ⟨u,hu,hn,hm'⟩ := hw _ hz j h
      obtain ⟨v,rfl⟩ := show u ∈ Set.range f by rw [hr]; exact hu
      exact ⟨v, fun h' => hn ((mem P v).mpr h'), (mul v j).mp hm'⟩
    · rintro ⟨v,hv,hv'⟩
      exact ⟨f v, fun h' => hv ((mem P v).mp h'), (mul v j).mpr hv'⟩
  exact and_congr (h _) (not_congr (h _))

include hp in
private lemma primes (I : Ideal (Forms K n)) (d : ℕ) :
    ∀ᶠ s in l, ∀ (L : Type) [Field L] (e : L →+* K), Set.range e = s K →
      let f : Forms L n →+* Forms K n := MvPolynomial.map e
      let J := I.comap f
      ∃ j : {P // PrimeDivisor J d P} ↪ {P // PrimeDivisor I d P},
        Set.range j = s {P // PrimeDivisor I d P} ∧
        ∀ P a k, OrderEquals I (j P).val (f a) k ↔ OrderEquals J P.val a k := by
  let R := Forms K n
  let D := {P // PrimeDivisor I d P}
  filter_upwards [keep hf I,smallPoly hf hp K (Fin n), ideals hf hp R, dimensions hf hp R,
    cones hf hp K n, orders hf hp K n,unary hf (fun x : D => x.val),
    witness hf (fun (_ : Unit) (P : Ideal R) (x : D) => x.val = P)]
    with s hi hpol hs hd hc ho hv hw L _ e he
  intro f J
  have hr : Set.range f = s R := hpol L e he
  have hinj : Function.Injective f := MvPolynomial.map_injective e e.injective
  obtain ⟨hm,hmc,hcm,pr⟩ := hs _ f hinj hr
  have hJ : J.map f = I := hmc _ hi
  have h (P : Ideal (Forms L n)) : PrimeDivisor I d (P.map f) ↔ PrimeDivisor J d P := by
    have hl : I ≤ P.map f ↔ J ≤ P := by
      rw [← hJ, Ideal.map_le_iff_le_comap,hcm]
    obtain ⟨_,hx,hh⟩ := hc L e he P
    unfold PrimeDivisor
    rw [hl,pr,hh,hx]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro hP
    rw [hd _ f hinj hr P hP]
  let j : {P // PrimeDivisor J d P} ↪ D :=
    ⟨fun P => ⟨P.val.map f,(h P.val).mpr P.property⟩,by
      intro x y hxy
      apply Subtype.ext
      have hh := congrArg (fun z : D => Ideal.comap f z.val) hxy
      change Ideal.comap f (x.val.map f) = Ideal.comap f (y.val.map f) at hh
      rwa [hcm,hcm] at hh⟩
  refine ⟨j, Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨P,rfl⟩
    obtain ⟨x,hx,hx'⟩ := hw _ (hm P.val) () ⟨j P,rfl⟩
    exact (show x = j P from Subtype.ext hx') ▸ hx
  · intro x hx
    have h' := hmc x.val (hv _ hx)
    exact ⟨⟨x.val.comap f,(h _).mp (h'.symm ▸ x.property)⟩,Subtype.ext h'⟩
  · intro P a k
    have h' := ho L e he J P.val a k
    change OrderEquals (J.map f) (j P).val (f a) k ↔ _ at h'
    rwa [hJ] at h'

include hp in
private lemma freeGroups (α : Type u) :
    ∀ᶠ s in l, ∀ (β : Type) (j : β ↪ α), Set.range j = s α →
      Set.range (Finsupp.embDomain.addMonoidHom (M := ℤ) j) = s (α →₀ ℤ) := by
  filter_upwards [keep hf (0 : α →₀ ℤ), binary hf hp ((· + ·) : (α →₀ ℤ) → (α →₀ ℤ) → (α →₀ ℤ)),
    liftSet hf (fun a : α => Set.range (Finsupp.single (M := ℤ) a)) (fun _ => Set.countable_range _),
    liftSet hf (fun D : α →₀ ℤ => (D.support : Set α)) (fun D => D.support.finite_toSet.countable)]
    with s hz ha hsing hs β j hj
  apply Set.Subset.antisymm
  · rintro _ ⟨D,rfl⟩
    change Finsupp.embDomain j D ∈ s _
    induction D using Finsupp.induction with
    | zero => rwa [Finsupp.embDomain_zero]
    | single_add a b D _ _ ih =>
      rw [Finsupp.embDomain_add, Finsupp.embDomain_single]
      exact ha _ (hsing _ (hj ▸ Set.mem_range_self a) ⟨b,rfl⟩) _ ih
  · intro D hD
    have h : (D.support : Set α) ⊆ Set.range j := hj.symm ▸ hs _ hD
    exact ⟨_,Finsupp.embDomain_comapDomain h⟩

include hp in
private lemma relations (I : Ideal (Forms K n)) (d : ℕ) :
    ∀ᶠ s in l, ∀ (L : Type) [Field L] (e : L →+* K), Set.range e = s K →
      let J := I.comap (MvPolynomial.map e)
      ∃ F : Divisors J d →+ Divisors I d, Set.range F = s (Divisors I d) ∧
        ∀ D, Principal (F D) ↔ Principal D := by
  let R := Forms K n
  let A := {P // PrimeDivisor I d P}
  let M := Divisors I d
  let ord (D : M) (p : R × R) (P : A) := ∃ a b : ℕ,
    OrderEquals I P.val p.1 a ∧ OrderEquals I P.val p.2 b ∧ D P = (a : ℤ) - (b : ℤ)
  filter_upwards [smallPoly hf hp K (Fin n),primes hf hp I d,freeGroups hf hp A,hp M (R × R),hp R R,
    unary hf (@Prod.fst R R),unary hf (@Prod.snd R R),
    witness hf (fun (r : ℕ) (D : M) (p : R × R) => p.1.IsHomogeneous r ∧ p.2.IsHomogeneous r ∧
      p.1 ∉ I ∧ p.2 ∉ I ∧ ∀ P, ord D p P),
    witness hf (fun (_ : Unit) (z : M × (R × R)) (P : A) => ¬ord z.1 z.2 P)]
    with s hpol hpr hfree hpair hpair' hfst hsnd hw hbad L _ e he
  intro J
  let f : Forms L n →+* R := MvPolynomial.map e
  have hr : Set.range f = s R := hpol L e he
  obtain ⟨j,hj,ho⟩ := hpr L e he
  let F : Divisors J d →+ M := Finsupp.embDomain.addMonoidHom j
  have hF : Set.range F = s M := hfree _ j hj
  refine ⟨F,hF,fun D => ?_⟩
  have hD : F D ∈ s M := hF ▸ Set.mem_range_self D
  have ord_iff (a b : Forms L n) (P : {P // PrimeDivisor J d P}) :
      ord (F D) (f a,f b) (j P) ↔ ∃ i k : ℕ,
        OrderEquals J P.val a i ∧ OrderEquals J P.val b k ∧ D P = (i : ℤ) - (k : ℤ) := by
    have hv : F D (j P) = D P := Finsupp.embDomain_apply_self j D P
    simp only [ord,hv,f,ho,J]
  constructor
  · rintro ⟨r,a,b,ha,hb,ha',hb',hv⟩
    obtain ⟨z,hz,hza,hzb,hza',hzb',hzo⟩ := hw _ hD r ⟨(a,b),ha,hb,ha',hb',hv⟩
    obtain ⟨x,hx⟩ := show z.1 ∈ Set.range f by rw [hr]; exact hfst _ hz
    obtain ⟨y,hy⟩ := show z.2 ∈ Set.range f by rw [hr]; exact hsnd _ hz
    rw [← hx] at hza hza'
    rw [← hy] at hzb hzb'
    refine ⟨r,x,y,(homo_iff e _ _).mp hza,(homo_iff e _ _).mp hzb,hza',hzb', fun P => ?_⟩
    apply (ord_iff x y P).mp
    rw [hx,hy]
    exact hzo (j P)
  · rintro ⟨r,x,y,hx,hy,hx',hy',hv⟩
    refine ⟨r,f x,f y,hx.map e,hy.map e,hx',hy',fun P => ?_⟩
    by_contra hn
    have hf' (a) : f a ∈ s R := hr ▸ Set.mem_range_self a
    obtain ⟨Q,hQ,hQ'⟩ := hbad _ (hpair _ hD _ (hpair' _ (hf' x) _ (hf' y))) () ⟨P,hn⟩
    obtain ⟨p,rfl⟩ := show Q ∈ Set.range j by rw [hj]; exact hQ
    exact hQ' ((ord_iff _ _ _).mpr (hv p))

include hp in
private lemma reflectFailure (I : Ideal (Forms K n)) (d : ℕ) (h : ¬ PicardFreeFinite I d) :
    ∀ᶠ s in l, ∀ (L : Type) [Field L] (e : L →+* K), Set.range e = s K →
      ¬ PicardFreeFinite (I.comap (MvPolynomial.map e)) d := by
  let M := Divisors I d
  filter_upwards [relations hf hp I d, family hf (α := M),
    witness hf (fun (_ : Unit) (v : Σ r, Fin r → M) (D : M) =>
      ¬ ∃! a : Fin v.1 → ℤ, Principal (D - ∑ i, a i • v.2 i))]
    with s hs hv hw L _ e he
  obtain ⟨F,hF,hP⟩ := hs L e he
  rintro ⟨r,B,hB⟩
  have hbad : ∃ D : M, ¬ ∃! a : Fin r → ℤ, Principal (D - ∑ i, a i • F (B i)) := by
    exact not_forall.mp fun h' => h ⟨r,F ∘ B,h'⟩
  have hb := (hv r (F ∘ B)).mpr fun i => hF ▸ Set.mem_range_self (B i)
  obtain ⟨D,hD,hD'⟩ := hw _ hb () hbad
  obtain ⟨E,rfl⟩ := show D ∈ Set.range F by rw [hF]; exact hD
  apply hD'
  have H (a : Fin r → ℤ) :
      Principal (F E - ∑ i, a i • F (B i)) ↔ Principal (E - ∑ i, a i • B i) := by
    simpa only [map_sub,map_sum,map_zsmul] using hP (E - ∑ i, a i • B i)
  exact (existsUnique_congr H).mpr (hB E)

include hp in
private lemma countableDescent [IsAlgClosed K] (hc : ∀ α, ∀ᶠ s in l, (s α).Countable) [l.NeBot]
    (p : ℕ) [CharP K p] (I : Ideal (Forms K n)) (hI : SmoothProjective I d)
    (hV : ∃ m : ℕ, 0 < m ∧ ∃ t : Lift K n d → K, TwistedVolume I m t ∧ ∀ v, Frame I v → t v ≠ 0)
    (h : ¬ PicardFreeFinite I d) :
    ∃ (L : Type) (_ : Field L) (_ : Countable L) (_ : IsAlgClosed L) (_ : CharP L p)
      (J : Ideal (Forms L n)), SmoothProjective J d ∧
      (∃ m : ℕ, 0 < m ∧ ∃ t : Lift L n d → L, TwistedVolume J m t ∧ ∀ v, Frame J v → t v ≠ 0) ∧
      ¬ PicardFreeFinite J d := by
  obtain ⟨m,hm,t,ht,hn⟩ := hV
  obtain ⟨s,⟨L,hL,hcnt,hacl,e,he⟩,hs,hv,hf'⟩ :=
    ((smallField hf hp K (hc K)).and ((descendSmooth hf hp I hI).and
      ((descendVolume hf hp I ht hn).and (reflectFailure hf hp I d h)))).exists
  exact ⟨L,hL,hcnt,hacl,(e.charP_iff e.injective p).mpr inferInstance,_,hs L e he,
    ⟨m,hm,hv L e he⟩,hf' L e he⟩

end

/- A local equation z, with a common denominator t for the ideal generators,
   controls every power of P modulo I. To show the order is finite, stabilize
   the ascending chain (I + (x)) : z^k and cancel x modulo I. -/

section

variable {K : Type*} [Field K] {n d : ℕ} {I P : Ideal (Forms K n)} {x y z t u : Forms K n}
  {a b : ℕ}

private lemma supOne {R : Type*} [CommRing R] (J : Ideal R) (f g : R) :
    f ∈ J ⊔ Ideal.span {g} ↔ ∃ c, Ideal.Quotient.mk J f =
      Ideal.Quotient.mk J g * Ideal.Quotient.mk J c := by
  simp only [← map_mul,Ideal.Quotient.eq,Submodule.mem_sup,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨v,hv,_,⟨c,rfl⟩,rfl⟩
    exact ⟨c,by simpa⟩
  · rintro ⟨c,hc⟩
    exact ⟨_,hc,g*c,dvd_mul_right g c,sub_add_cancel _ _⟩

private lemma powControl {R : Type*} [CommRing R] {J Q : Ideal R} {z t : R}
    (h : ∀ a ∈ Q, t*a ∈ J ⊔ Ideal.span {z}) (k : ℕ) :
    Ideal.span {t^k} * (J ⊔ Q^k) ≤ J ⊔ Ideal.span {z^k} := by
  have ht : Ideal.span {t} * Q ≤ J ⊔ Ideal.span {z} := by
    apply Ideal.mul_le.mpr
    intro r hr a ha
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [mul_right_comm]
    exact Ideal.mul_mem_right _ _ (h a ha)
  rw [Ideal.mul_sup]
  refine sup_le (Ideal.mul_le_right.trans le_sup_left) ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,pow_succ, ← Ideal.span_singleton_mul_span_singleton, mul_mul_mul_comm]
    apply (Ideal.mul_mono ih ht).trans
    rw [Ideal.sup_mul,Ideal.mul_sup (Ideal.span {z^k}),Ideal.span_singleton_mul_span_singleton]
    exact sup_le (Ideal.mul_le_left.trans le_sup_left)
      (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)

private lemma factorAtLeast (hP : P.IsPrime) (ht : t ∉ P)
    (h : ∀ a ∈ P, t*a ∈ I ⊔ Ideal.span {z}) (ha : OrderAtLeast I P x a) :
    ∃ v ∉ P, ∃ c, Ideal.Quotient.mk I v * Ideal.Quotient.mk I x =
      Ideal.Quotient.mk I z ^ a * Ideal.Quotient.mk I c := by
  obtain ⟨w, hw, hx⟩ := ha
  have hc := powControl h a (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton (t^a))) hx)
  rw [← mul_assoc, supOne] at hc
  refine ⟨t^a*w, hP.mul_notMem (fun h' => ht (hP.mem_of_pow_mem _ h')) hw,?_⟩
  simpa only [map_mul,map_pow] using hc

private lemma lowerOfFactor (hz : z ∈ P) (hu : u ∉ P)
    (h : Ideal.Quotient.mk I u * Ideal.Quotient.mk I x =
      Ideal.Quotient.mk I z ^ a * Ideal.Quotient.mk I y) : OrderAtLeast I P x a := by
  refine ⟨u,hu,?_⟩
  have hs : Ideal.span {z^a} ≤ P^a :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hz _)
  exact (sup_le_sup_left hs I) ((supOne I (u*x) (z^a)).mpr ⟨y, by rw [map_mul,map_pow,h]⟩)

private lemma factorExact (hP : P.IsPrime) (hz : z ∈ P) (ht : t ∉ P)
    (h : ∀ a ∈ P, t*a ∈ I ⊔ Ideal.span {z}) (ha : OrderEquals I P x a) :
    ∃ v ∉ P, ∃ c ∉ P, Ideal.Quotient.mk I v * Ideal.Quotient.mk I x =
      Ideal.Quotient.mk I z ^ a * Ideal.Quotient.mk I c := by
  obtain ⟨v,hv,c,hc⟩ := factorAtLeast hP ht h ha.1
  refine ⟨v,hv,c,fun hc' => ha.2 ?_,hc⟩
  refine ⟨v,hv,?_⟩
  rw [← map_mul, ← map_pow, ← map_mul, Ideal.Quotient.eq] at hc
  have hy : z^a * c ∈ P^(a+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hz _) hc'
  exact Submodule.mem_sup.mpr ⟨_,hc,_,hy,sub_add_cancel _ _⟩

private lemma exactOfFactor (hI : I.IsPrime) (hIP : I ≤ P) (hP : P.IsPrime)
    (hz : z ∈ P) (hn : z ∉ I) (ht : t ∉ P)
    (h : ∀ a ∈ P, t*a ∈ I ⊔ Ideal.span {z})
    (hu : u ∉ P) (hy : y ∉ P)
    (hx : Ideal.Quotient.mk I u * Ideal.Quotient.mk I x =
      Ideal.Quotient.mk I z ^ a * Ideal.Quotient.mk I y) : OrderEquals I P x a := by
  refine ⟨lowerOfFactor hz hu hx, fun ha => ?_⟩
  obtain ⟨v,hv,c,hc⟩ := factorAtLeast hP ht h ha
  let q := Ideal.Quotient.mk I
  have hq : q z ≠ 0 := fun he => hn (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have he : q (v*y) = q (u*(z*c)) := by
    rw [map_mul,map_mul,map_mul]
    apply mul_left_cancel₀ (pow_ne_zero a hq)
    change q u * q x = q z ^ a * q y at hx
    change q v * q x = q z ^ (a+1) * q c at hc
    calc
      _ = q v * (q z ^ a * q y) := by ring
      _ = q u * (q v * q x) := by rw [← hx]; ring
      _ = _ := by rw [hc,pow_succ]; ring
  have h' := hIP (Ideal.Quotient.eq.mp he)
  exact hP.mul_notMem hv hy ((P.sub_mem_iff_left
    (P.mul_mem_left u (P.mul_mem_right c hz))).mp h')

private lemma existsOrder (hI : I.IsPrime) (hIP : I ≤ P) (hP : P.IsPrime)
    (hz : z ∈ P) (ht : t ∉ P) (h : ∀ a ∈ P, t*a ∈ I ⊔ Ideal.span {z})
    (hx : x ∉ I) : ∃ k, OrderEquals I P x k := by
  classical
  by_contra bad
  have all (k : ℕ) : OrderAtLeast I P x k := by
    induction k with
    | zero => exact ⟨1,hP.one_notMem,by simp⟩
    | succ n ih => exact by_contra fun hn => bad ⟨n,ih,hn⟩
  let J := I ⊔ Ideal.span {x}
  let F (k : ℕ) := Submodule.comap (LinearMap.mul (Forms K n) (Forms K n) (z^k)) J
  have mem (k : ℕ) (b) : b ∈ F k ↔ z^k * b ∈ J := Iff.rfl
  have hm : Monotone F := monotone_nat_of_le_succ fun k b hb => by
    rw [mem,pow_succ',mul_assoc]
    exact J.mul_mem_left z ((mem _ _).mp hb)
  obtain ⟨m,hstab⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (Forms K n) (Forms K n)) ⟨F,hm⟩
  have heq : F m = F (m+1) := hstab _ m.le_succ
  obtain ⟨w,hw,c,hc⟩ := factorAtLeast hP ht h (all (m+1))
  let q := Ideal.Quotient.mk I
  change q w * q x = q z ^ (m+1) * q c at hc
  have hm' : c ∈ F m := by
    rw [heq,mem]
    apply (supOne I _ x).mpr
    exact ⟨w,by rw [map_mul,map_pow,← hc,mul_comm]⟩
  obtain ⟨b,hb⟩ := (supOne I _ x).mp ((mem _ _).mp hm')
  have he : q w = q (z*b) := by
    apply mul_right_cancel₀ (show q x ≠ 0 from fun he => hx (Ideal.Quotient.eq_zero_iff_mem.mp he))
    change q (z^m*c) = q x * q b at hb
    rw [map_mul,map_pow] at hb
    rw [hc,pow_succ',mul_assoc,hb,map_mul]
    ring
  exact hw ((P.sub_mem_iff_left (P.mul_mem_right b hz)).mp (hIP (Ideal.Quotient.eq.mp he)))

private lemma orderMul (hI : I.IsPrime) (hIP : I ≤ P) (hP : P.IsPrime)
    (hz : z ∈ P) (hn : z ∉ I) (ht : t ∉ P)
    (h : ∀ a ∈ P, t*a ∈ I ⊔ Ideal.span {z}) (hx : OrderEquals I P x a) (hy : OrderEquals I P y b) :
    OrderEquals I P (x*y) (a+b) := by
  obtain ⟨v,hv,c,hc,h₁⟩ := factorExact hP hz ht h hx
  obtain ⟨w,hw,g,hg,h₂⟩ := factorExact hP hz ht h hy
  apply exactOfFactor hI hIP hP hz hn ht h (hP.mul_notMem hv hw) (hP.mul_notMem hc hg)
  rw [map_mul,map_mul,map_mul,pow_add,mul_mul_mul_comm,h₁,h₂,mul_mul_mul_comm]

private lemma orderUnit (hIP : I ≤ P) (hP : P.IsPrime) (hx : x ∉ P) : OrderEquals I P x 0 := by
  refine ⟨⟨1,hP.one_notMem,by simp⟩,?_⟩
  rintro ⟨w,hw,hw'⟩
  rw [zero_add,pow_one,sup_eq_right.mpr hIP] at hw'
  exact hP.mul_notMem hw hx hw'

private lemma orderUnique (hx : OrderEquals I P x a) (hy : OrderEquals I P x b) : a = b := by
  have mono {r s : ℕ} (hrs : r ≤ s) (h : OrderAtLeast I P x s) : OrderAtLeast I P x r := by
    obtain ⟨v,hv,h'⟩ := h
    exact ⟨v,hv,(sup_le_sup_left (Ideal.pow_le_pow_right hrs) I) h'⟩
  exact le_antisymm (le_of_not_gt fun h => hy.2 (mono h hx.1))
    (le_of_not_gt fun h => hx.2 (mono h hy.1))

private lemma orderCongr (h : x - y ∈ I) (hx : OrderEquals I P x a) :
    OrderEquals I P y a := by
  have eq (m : ℕ) : OrderAtLeast I P x m ↔ OrderAtLeast I P y m := by
    unfold OrderAtLeast
    apply exists_congr
    intro v
    apply and_congr_right
    intro _
    have hv : v*x - v*y ∈ I ⊔ P^m := by
      rw [← mul_sub]
      exact (show I ≤ I ⊔ P^m from le_sup_left) (I.mul_mem_left v h)
    exact ⟨fun h' => by simpa using sub_mem h' hv, fun h' => by simpa using add_mem hv h'⟩
  exact ⟨(eq _).mp hx.1,fun hy => hx.2 ((eq _).mpr hy)⟩

private lemma powOrder (hIP : I ≤ P) (hP : P.IsPrime)
    (mul : ∀ {f g : Forms K n} {i j}, OrderEquals I P f i → OrderEquals I P g j →
      OrderEquals I P (f*g) (i+j)) (hx : OrderEquals I P x a) (q : ℕ) :
    OrderEquals I P (x^q) (a*q) := by
  induction q with
  | zero => rw [pow_zero,mul_zero]; exact orderUnit hIP hP hP.one_notMem
  | succ q ih => rw [pow_succ,Nat.mul_succ]; exact mul ih hx

private lemma localRoot (hI : I.IsPrime) (hP : P.IsPrime)
    (hz : z ∈ P) (hn : z ∉ I) (ht : t ∉ P) (h : ∀ a ∈ P, t*a ∈ I ⊔ Ideal.span {z})
    (hx : OrderEquals I P x a) (hy : OrderEquals I P y b)
    (q : ℕ) (m : ℤ) (he : (a : ℤ) - b = q*m) :
    ∃ u ∉ P, ∃ v ∉ P, ∃ A ∉ I, ∃ B ∉ I, x*v*B^q - y*u*A^q ∈ I := by
  obtain ⟨v,hv,c,hc,h₁⟩ := factorExact hP hz ht h hx
  obtain ⟨w,hw,g,hg,h₂⟩ := factorExact hP hz ht h hy
  have nn (k : ℕ) : z^k ∉ I := fun h' => hn (hI.mem_of_pow_mem k h')
  have heq : a + (-m).toNat*q = b + m.toNat*q := by
    have ht' : (m.toNat : ℤ) - (-m).toNat = m := by omega
    have he' := congrArg (fun r : ℤ => (q : ℤ)*r) ht'
    zify
    linarith
  refine ⟨w*c,hP.mul_notMem hw hc,v*g,hP.mul_notMem hv hg,_,nn m.toNat,_,nn (-m).toNat, ?_⟩
  rw [← Ideal.Quotient.eq]
  let φ := Ideal.Quotient.mk I
  change φ v * φ x = φ z ^ a * φ c at h₁
  change φ w * φ y = φ z ^ b * φ g at h₂
  change φ _ = φ _
  simp only [map_mul,map_pow,← pow_mul]
  calc
    _ = (φ v * φ x) * φ z ^ ((-m).toNat*q) * φ g := by ring
    _ = φ z ^ (a+(-m).toNat*q) * (φ c * φ g) := by rw [h₁,pow_add]; ring
    _ = (φ w * φ y) * φ z ^ (m.toNat*q) * φ c := by rw [heq,h₂,pow_add]; ring
    _ = _ := by ring

private lemma differentialPower (p : ℕ) [CharP K p] (f g : Forms K n) (v w : Vec K n) :
    derivAt (f*g^p) v w = derivAt f v w * eval v g ^ p := by
  unfold derivAt
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pderiv_mul,pderiv_pow,map_add,map_mul,map_natCast,map_pow,CharP.cast_eq_zero K p,
    zero_mul,mul_zero,add_zero]
  ring

private lemma regularLog (p : ℕ) [CharP K p] {f g A B : Forms K n}
    (h : f*B^p - g*A^p ∈ I) (v : Vec K n) (hv : Cone I v) (hb : eval v B ≠ 0)
    (w : Vec K n) (hw : ∀ a ∈ I, derivAt a v w = 0) :
    eval v g * derivAt f v w = eval v f * derivAt g v w := by
  have h₁ := hv.2 _ h
  have h₂ := hw _ h
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,sub_eq_zero] at h₁
  have sub (l m : Forms K n) : derivAt (l-m) v w = derivAt l v w - derivAt m v w := by
    simp only [derivAt,map_sub,sub_mul,Finset.sum_sub_distrib]
  rw [sub,differentialPower,differentialPower,sub_eq_zero] at h₂
  apply mul_right_cancel₀ (pow_ne_zero p hb)
  calc
    _ = eval v g * (derivAt g v w * eval v A ^ p) := by rw [mul_assoc,h₂]
    _ = eval v g * eval v A ^ p * derivAt g v w := by ring
    _ = _ := by rw [← h₁]; ring

/- The prime divisor generators span the quotient. Saturation at each
   prime gives torsion freeness by multiplicative induction. Lift a basis
   of the quotient to obtain the requested unique integer coordinates. -/

private lemma picardBasis
    (zero : Principal (0 : Divisors I d))
    (neg : ∀ D : Divisors I d, Principal D → Principal (-D))
    (add : ∀ D E : Divisors I d, Principal D → Principal E → Principal (D+E))
    (gen : ∃ (r : ℕ) (B : Fin r → Divisors I d), ∀ P : {P // PrimeDivisor I d P},
      ∃ a : Fin r → ℤ, Principal (Finsupp.single P 1 - ∑ i, a i • B i))
    (sat : ∀ (q : ℕ), q.Prime → ∀ D : Divisors I d, Principal ((q : ℤ) • D) → Principal D) :
    PicardFreeFinite I d := by
  classical
  let M := Divisors I d
  let H : AddSubgroup M := {
    carrier := {D | Principal D}
    zero_mem' := zero
    add_mem' := fun hx hy => add _ _ hx hy
    neg_mem' := fun hx => neg _ hx }
  let N : Submodule ℤ M := AddSubgroup.toIntSubmodule H
  let G := M ⧸ N
  let π : M →ₗ[ℤ] G := N.mkQ
  have ker (D : M) : π D = 0 ↔ Principal D := Submodule.Quotient.mk_eq_zero N
  have surj : Function.Surjective π := Submodule.Quotient.mk_surjective N
  have tf (n : ℕ) : n ≠ 0 → ∀ x : G, (n : ℤ) • x = 0 → x = 0 := by
    induction n using Nat.recOnMul with
    | zero => exact fun h => (h rfl).elim
    | one => simp
    | prime q hq =>
      intro _ x hx
      obtain ⟨D,rfl⟩ := surj x
      apply (ker D).mpr
      apply sat q hq
      rw [← ker,map_smul]
      exact hx
    | mul a b ha hb =>
      intro h x hx
      rw [Nat.cast_mul,mul_smul] at hx
      exact hb (right_ne_zero_of_mul h) x (ha (left_ne_zero_of_mul h) _ hx)
  have tf' : Module.IsTorsionFree ℤ G := Module.IsTorsionFree.of_smul_eq_zero fun r x hx => by
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    apply tf r.natAbs (mt Int.natAbs_eq_zero.mp hr)
    rcases Int.natAbs_eq_iff.mp (rfl : r.natAbs = r.natAbs) with h | h
    · rwa [← h]
    · rwa [h,neg_smul,neg_eq_zero] at hx
  obtain ⟨r,B,hg⟩ := gen
  let T := Submodule.span ℤ (Set.range (π ∘ B))
  have span : T = ⊤ := by
    refine top_unique fun x hx => ?_
    clear hx
    obtain ⟨D,rfl⟩ := surj x
    change Divisors I d at D
    induction D using Finsupp.induction with
    | zero => rw [map_zero]; exact T.zero_mem
    | single_add a b D _ _ ih =>
      rw [map_add]
      refine T.add_mem ?_ ih
      obtain ⟨c,hc⟩ := hg a
      rw [← ker,map_sub,sub_eq_zero,map_sum] at hc
      rw [show Finsupp.single a b = b • (Finsupp.single a 1 : M) by
        rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,hc]
      apply T.smul_mem
      apply T.sum_mem
      intro i _
      rw [map_smul]
      exact T.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have fg : Module.Finite ℤ G := Module.Finite.of_fg_top (span ▸
    (show T.FG from Submodule.fg_span (Set.finite_range (π ∘ B))))
  have free : Module.Free ℤ G := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ G
  choose C hC using fun i => surj (b i)
  refine ⟨Module.finrank ℤ G,C,fun D => ?_⟩
  have h (a : Fin (Module.finrank ℤ G) → ℤ) :
      Principal (D - ∑ i, a i • C i) ↔ b.equivFun (π D) = a := by
    rw [← ker,map_sub,sub_eq_zero,map_sum,← b.equivFun.eq_symm_apply,Module.Basis.equivFun_symm_apply]
    simp only [map_smul,hC]
  exact ⟨_,(h _).mpr rfl,fun _ ha => ((h _).mp ha).symm⟩

private lemma principalAdd (hI : I.IsPrime)
    (mul : ∀ P, PrimeDivisor I d P →
      ∀ {f g : Forms K n} {i j}, OrderEquals I P f i → OrderEquals I P g j → OrderEquals I P (f*g) (i+j))
    (D E : Divisors I d) (hD : Principal D) (hE : Principal E) : Principal (D+E) := by
  obtain ⟨r,f,g,hf,hg,nf,ng,h⟩ := hD
  obtain ⟨s,u,v,hu,hv,nu,nv,h'⟩ := hE
  refine ⟨r+s,f*u,g*v,hf.mul hu,hg.mul hv,hI.mul_notMem nf nu,hI.mul_notMem ng nv,fun P => ?_⟩
  obtain ⟨a,b,ha,hb,h₁⟩ := h P
  obtain ⟨c,d,hc,hd,h₂⟩ := h' P
  exact ⟨_,_,mul _ P.property ha hc,mul _ P.property hb hd,
    by rw [Finsupp.add_apply,h₁,h₂]; push_cast; ring⟩

private lemma principalNeg (D : Divisors I d) (hD : Principal D) : Principal (-D) := by
  obtain ⟨r,f,g,hf,hg,nf,ng,h⟩ := hD
  refine ⟨r,g,f,hg,hf,ng,nf,fun P => ?_⟩
  obtain ⟨a,b,ha,hb,h₁⟩ := h P
  exact ⟨b,a,hb,ha,by rw [Finsupp.neg_apply,h₁,neg_sub]⟩

private lemma principalZero (hI : I.IsPrime) : Principal (0 : Divisors I d) := by
  refine ⟨0,1,1,isHomogeneous_one _ _,isHomogeneous_one _ _,hI.one_notMem,hI.one_notMem,fun P => ?_⟩
  have h := orderUnit P.property.1 P.property.2.1 P.property.2.1.one_notMem
  exact ⟨0,0,h,h,by simp⟩

private lemma quotientRoot (q : ℕ) (hq : q.Prime) (D : Divisors I d) {f g A B : Forms K n}
    (hex : ∀ P, PrimeDivisor I d P → ∀ x ∉ I, ∃ k, OrderEquals I P x k)
    (mul : ∀ P, PrimeDivisor I d P →
      ∀ {f g : Forms K n} {i j}, OrderEquals I P f i → OrderEquals I P g j → OrderEquals I P (f*g) (i+j))
    (hD : ∀ P, ∃ a b : ℕ, OrderEquals I P.val f a ∧ OrderEquals I P.val g b ∧
      ((q : ℤ) • D) P = (a : ℤ) - b)
    (hA : A ∉ I) (hB : B ∉ I) (h : f*B^q - g*A^q ∈ I) :
    ∀ P, ∃ a b : ℕ, OrderEquals I P.val A a ∧ OrderEquals I P.val B b ∧ D P = (a : ℤ) - b := by
  intro P
  obtain ⟨i,j,hi,hj,hij⟩ := hD P
  obtain ⟨a,ha⟩ := hex _ P.property A hA
  obtain ⟨b,hb⟩ := hex _ P.property B hB
  have hm := @mul P.val P.property
  have he := orderUnique (orderCongr h (hm hi (powOrder P.property.1 P.property.2.1 hm hb q)))
    (hm hj (powOrder P.property.1 P.property.2.1 hm ha q))
  refine ⟨a,b,ha,hb,?_⟩
  rw [Finsupp.smul_apply,smul_eq_mul] at hij
  apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne_zero)
  zify at he
  linarith
end

/- Differential criterion in characteristic p. For a non-power x, take a
   maximal subfield L containing all p-th powers and omitting x. Every
   element outside L generates the same degree-p extension. Differentiation
   in x descends because its minimal polynomial has zero derivative. -/

section
open IntermediateField
variable {E : Type} [Field E] {p : ℕ} [CharP E p]

private lemma oneGenerator (hp : p.Prime) (x : E) (hn : ¬ ∃ a : E, a^p = x) :
    ∃ L : Subfield E, x ∉ L ∧ (∀ y : E, y^p ∈ L) ∧
      ∀ y : E, ∃ f : Polynomial L, Polynomial.aeval x f = y := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S := {L : Subfield E | x ∉ L}
  have hc (c : Set (Subfield E)) (hc : c ⊆ S) (hd : IsChain (· ≤ ·) c) (y) (hy : y ∈ c) :
      ∃ U ∈ S, ∀ z ∈ c, z ≤ U := by
    have hne : Nonempty c := ⟨⟨y,hy⟩⟩
    have d : Directed (· ≤ ·) (fun t : c => t.val) := by
      intro i j
      obtain ⟨a,ha,hi,hj⟩ := hd.directedOn _ i.property _ j.property
      exact ⟨⟨a,ha⟩,hi,hj⟩
    refine ⟨⨆ i : c, i.val,fun hx => ?_, fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩⟩
    obtain ⟨i,hi⟩ := (Subfield.mem_iSup_of_directed d).mp hx
    exact hc i.property hi
  obtain ⟨L,hL,hmax⟩ := zorn_le_nonempty₀ S hc (frobenius E p).fieldRange hn
  have hx : x ∉ L := hmax.1
  have hall (y : E) : y^p ∈ L := hL (show y^p ∈ (frobenius E p).fieldRange from ⟨y,rfl⟩)
  have hdeg (y : E) (hy : y ∉ L) :
      IsIntegral L y ∧ Module.finrank L (IntermediateField.adjoin L {y}) = p := by
    let a : L := ⟨y^p,hall y⟩
    have hirr := X_pow_sub_C_irreducible_of_prime hp (a := a) (by
      intro b he
      have hby : (b.val : E)^p = y^p := congrArg Subtype.val he
      have heq : b.val = y := frobenius_inj E p hby
      exact hy (heq ▸ b.property))
    have hroot : Polynomial.aeval y (Polynomial.X^p - Polynomial.C a) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      exact sub_self _
    have hi : IsIntegral L y := ⟨_,Polynomial.monic_X_pow_sub_C a hp.ne_zero,hroot⟩
    refine ⟨hi,?_⟩
    rw [IntermediateField.adjoin.finrank hi, ← minpoly.eq_of_irreducible hirr hroot,
      (Polynomial.monic_X_pow_sub_C a hp.ne_zero).leadingCoeff,inv_one,map_one,mul_one,
      Polynomial.natDegree_X_pow_sub_C]
  refine ⟨L,hx,hall,fun y => ?_⟩
  obtain ⟨hi,hxdeg⟩ := hdeg x hx
  have hymem : y ∈ IntermediateField.adjoin L {x} := by
    by_cases hy : y ∈ L
    · exact (IntermediateField.adjoin L {x}).algebraMap_mem (⟨y,hy⟩ : L)
    have hxy : x ∈ IntermediateField.adjoin L {y} := by
      by_contra hn'
      have le : L ≤ (IntermediateField.adjoin L {y}).toSubfield := fun b hb =>
        (IntermediateField.adjoin L {y}).algebraMap_mem (⟨b,hb⟩ : L)
      have hmax' := hmax.2 (show (IntermediateField.adjoin L {y}).toSubfield ∈ S from hn') le
      exact hy (hmax' (mem_adjoin_simple_self L y))
    obtain ⟨hyint,hydeg⟩ := hdeg y hy
    have hd := IntermediateField.adjoin.finiteDimensional hyint
    rw [IntermediateField.eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hxy) (hxdeg.trans hydeg.symm)]
    exact mem_adjoin_simple_self L y
  change y ∈ (IntermediateField.adjoin L {x}).toSubalgebra at hymem
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hymem
  exact hymem

private lemma detectPower (hp : p.Prime) (x : E)
    (h : ∀ D : E →+ E, (∀ a b, D (a*b) = D a*b + a*D b) → D x = 0) :
    ∃ y : E, y^p = x := by
  classical
  by_contra hn
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨L,hx,hall,hgen⟩ := oneGenerator hp x hn
  let a : L := ⟨x^p,hall x⟩
  let m := (Polynomial.X : Polynomial L)^p - Polynomial.C a
  let ev : Polynomial L →ₐ[L] E := Polynomial.aeval x
  have hm : ev m = 0 := by
    dsimp [ev,m]
    rw [map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
    exact sub_self _
  have hmin : m = minpoly L x := by
    have hirr : Irreducible m := X_pow_sub_C_irreducible_of_prime hp (by
      intro b he
      have hbx : (b.val : E)^p = x^p := congrArg Subtype.val he
      have heq : b.val = x := frobenius_inj E p hbx
      exact hx (heq ▸ b.property))
    have hmon : m.Monic := Polynomial.monic_X_pow_sub_C a hp.ne_zero
    simpa only [hmon.leadingCoeff,inv_one,map_one,mul_one] using minpoly.eq_of_irreducible hirr hm
  have hChar : CharP L p := (L.subtype.charP_iff L.subtype.injective p).mpr inferInstance
  have hd : Polynomial.derivative m = 0 := by
    simp [m,Polynomial.derivative_X_pow]
  have zero (f : Polynomial L) (hf : ev f = 0) : ev (Polynomial.derivative f) = 0 := by
    have hdv : m ∣ f := hmin.symm ▸ minpoly.dvd L x hf
    obtain ⟨g,rfl⟩ := hdv
    rw [Polynomial.derivative_mul,hd,zero_mul,zero_add,map_mul,hm,zero_mul]
  have reps := hgen
  choose rep hrep using reps
  let d (y : E) := ev (Polynomial.derivative (rep y))
  have d_ev (f : Polynomial L) : d (ev f) = ev (Polynomial.derivative f) := by
    have h0 := zero (rep (ev f)-f) (by rw [map_sub,show ev (rep (ev f)) = ev f from hrep _,sub_self])
    rwa [Polynomial.derivative_sub,map_sub,sub_eq_zero] at h0
  have da (y z : E) : d (y+z) = d y+d z := by
    obtain ⟨f,rfl⟩ := hgen y
    obtain ⟨g,rfl⟩ := hgen z
    change d (ev f + ev g) = d (ev f) + d (ev g)
    rw [← map_add,d_ev,d_ev,d_ev,map_add,map_add]
  let D : E →+ E := AddMonoidHom.mk' d da
  have hm' (y z : E) : D (y*z) = D y*z+y*D z := by
    obtain ⟨f,rfl⟩ := hgen y
    obtain ⟨g,rfl⟩ := hgen z
    change d (ev f * ev g) = d (ev f) * ev g + ev f * d (ev g)
    rw [← map_mul,d_ev,d_ev,d_ev,Polynomial.derivative_mul,map_add,map_mul,map_mul]
  have hx0 : d x = 0 := h D hm'
  have hde := d_ev Polynomial.X
  rw [show ev Polynomial.X = x from Polynomial.aeval_X _,hx0,Polynomial.derivative_X,map_one] at hde
  exact zero_ne_one hde
end

section
variable {K : Type} [Field K] {n : ℕ} {p r : ℕ} [CharP K p]
  {I : Ideal (Forms K n)} {f g : Forms K n}

private lemma componentPower (hp : p.Prime) (hf : f.IsHomogeneous r) (b : Forms K n) (k : ℕ) :
    homogeneousComponent (r+k*p) (f*b^p) = f * (homogeneousComponent k b)^p := by
  have : Fact p.Prime := ⟨hp⟩
  have he : f*b^p = ∑ i ∈ Finset.range (b.totalDegree+1), f * (homogeneousComponent i b)^p := by
    rw [← Finset.mul_sum, ← sum_pow_char, sum_homogeneousComponent]
  rw [he,map_sum]
  have h (i : ℕ) := hf.mul ((homogeneousComponent_isHomogeneous i b).pow p)
  rw [Finset.sum_eq_single k]
  · exact homogeneousComponent_eq_self (h k)
  · intro i _ hi
    apply homogeneousComponent_eq_zero'
    intro m hm
    have hm' : Finsupp.degree m = r + i*p := by
      have hw := h i (mem_support_iff.mp hm)
      rw [Finsupp.degree_eq_weight_one (R := ℕ)]
      exact hw
    rw [hm']
    exact fun eq => hi (Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_left_cancel eq))
  · intro hk
    have hb : b.totalDegree < k := by simp at hk; omega
    rw [homogeneousComponent_eq_zero k b hb,zero_pow hp.ne_zero,mul_zero,map_zero]

private lemma equalDegree (hp : p.Prime) (hI : I.IsPrime)
    (hi : ∀ h ∈ I, ∀ i, homogeneousComponent i h ∈ I) (hf : f.IsHomogeneous r)
    (hg : g.IsHomogeneous r) (nf : f ∉ I)
    {a b : Forms K n} (nb : b ∉ I) (h : f*b^p - g*a^p ∈ I) :
    ∃ (k : ℕ) (A B : Forms K n), A.IsHomogeneous k ∧ B.IsHomogeneous k ∧
      A ∉ I ∧ B ∉ I ∧ f*B^p - g*A^p ∈ I := by
  obtain ⟨k,hk⟩ : ∃ k, homogeneousComponent k b ∉ I := by
    by_contra! hc
    apply nb
    rw [← sum_homogeneousComponent b]
    exact I.sum_mem fun i _ => hc i
  have hr := hi _ h (r+k*p)
  rw [map_sub,componentPower hp hf,componentPower hp hg] at hr
  refine ⟨k,_,_,homogeneousComponent_isHomogeneous k a,homogeneousComponent_isHomogeneous k b,?_,hk,hr⟩
  intro ha
  have hm : g*(homogeneousComponent k a)^p ∈ I := I.mul_mem_left _ (I.pow_mem_of_mem ha p hp.pos)
  exact hI.mul_notMem nf (fun h' => hk (hI.mem_of_pow_mem _ h')) ((I.sub_mem_iff_left hm).mp hr)

private lemma rootOfZero (hp : p.Prime) (hI : I.IsPrime)
    (hi : ∀ h ∈ I, ∀ i, homogeneousComponent i h ∈ I) (hf : f.IsHomogeneous r)
    (hg : g.IsHomogeneous r) (nf : f ∉ I) (ng : g ∉ I)
    (h : ∀ (E : Type) [Field E] (e : Forms K n →+* E), RingHom.ker e = I →
      ∀ D : E →+ E, (∀ a b, D (a*b) = D a*b + a*D b) → D (e f / e g) = 0) :
    ∃ (k : ℕ) (A B : Forms K n), A.IsHomogeneous k ∧ B.IsHomogeneous k ∧
      A ∉ I ∧ B ∉ I ∧ f*B^p - g*A^p ∈ I := by
  let R := Forms K n ⧸ I
  let E := FractionRing R
  let j : R →+* E := algebraMap R E
  let e := j.comp (Ideal.Quotient.mk I)
  have hj : Function.Injective j := IsFractionRing.injective R E
  have HE : CharP E p := CharP.of_ringHom_of_ne_zero (e.comp C) p hp.ne_zero
  have he (a) : e a = 0 ↔ a ∈ I := by
    rw [RingHom.comp_apply, map_eq_zero_iff j hj, Ideal.Quotient.eq_zero_iff_mem]
  have ker : RingHom.ker e = I := Ideal.ext fun a => RingHom.mem_ker.trans (he a)
  obtain ⟨y,hy⟩ := detectPower hp _ (h E e ker)
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R y
  obtain ⟨A,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨B,rfl⟩ := Ideal.Quotient.mk_surjective b
  have nb : B ∉ I := fun hB => nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.mpr hB)
  have ng' := mt (he g).mp ng
  have nb' := mt (he B).mp nb
  change (e A / e B)^p = e f / e g at hy
  rw [div_pow] at hy
  have hfg := (div_eq_div_iff ng' (pow_ne_zero p nb')).mp hy.symm
  apply equalDegree hp hI hi hf hg nf nb (a := A)
  rw [← he,map_sub,map_mul,map_mul,map_pow,map_pow,sub_eq_zero,mul_comm (e g)]
  exact hfg
end

private lemma smallCase (fg : H1) (loc : H2) (tame : H3) (wild : H4) :
    ∀ (K : Type) [Field K] [Countable K] [IsAlgClosed K] (p : ℕ) [CharP K p],
      p.Prime → ∀ (n d : ℕ) (I : Ideal (Forms K n)), SmoothProjective I d →
        (∃ m : ℕ, 0 < m ∧ ∃ s : Lift K n d → K,
          TwistedVolume I m s ∧ ∀ v, Frame I v → s v ≠ 0) →
        PicardFreeFinite I d := by
  intro K _ _ _ p _ hp n d I hs hv
  have hI := hs.1
  have hloc := loc K p hp n d I hs
  have hex (P) (hP : PrimeDivisor I d P) (x) (hx : x ∉ I) : ∃ k, OrderEquals I P x k := by
    obtain ⟨z,hz,_,t,ht,h⟩ := hloc P hP
    exact existsOrder hI hP.1 hP.2.1 hz ht h hx
  have mul (P) (hP : PrimeDivisor I d P) {f g : Forms K n} {i j}
      (hi : OrderEquals I P f i) (hj : OrderEquals I P g j) : OrderEquals I P (f*g) (i+j) := by
    obtain ⟨z,hz,hn,t,ht,h⟩ := hloc P hP
    exact orderMul hI hP.1 hP.2.1 hz hn ht h hi hj
  refine picardBasis (principalZero hI) principalNeg (principalAdd hI mul)
    (fg K p hp n d I hs hv) ?_
  rintro q hq D ⟨r,f,g,hf,hg,nf,ng,hD⟩
  have units (P) (hP : PrimeDivisor I d P) :
      ∃ u ∉ P, ∃ v ∉ P, ∃ A ∉ I, ∃ B ∉ I, f*v*B^q - g*u*A^q ∈ I := by
    obtain ⟨z,hz,hn,t,ht,h⟩ := hloc P hP
    obtain ⟨i,j,hi,hj,hij⟩ := hD ⟨P,hP⟩
    rw [Finsupp.smul_apply,smul_eq_mul] at hij
    exact localRoot hI hP.2.1 hz hn ht h hi hj q _ hij.symm
  have root : ∃ (k : ℕ) (A B : Forms K n), A.IsHomogeneous k ∧ B.IsHomogeneous k ∧
      A ∉ I ∧ B ∉ I ∧ f*B^q - g*A^q ∈ I := by
    by_cases he : q = p
    · subst q
      apply rootOfZero hp hs.1 hs.2.1 hf hg nf ng
      apply wild K p hp n d I hs hv r f g hf hg nf ng
      intro P hP
      obtain ⟨u,hu,v,hv',A,_,B,hB,h⟩ := units P hP
      exact ⟨u,hu,v,hv',B,hB,regularLog p h⟩
    · exact tame K p hp n d I hs hv q hq he r f g hf hg nf ng units
  obtain ⟨k,A,B,hA,hB,nA,nB,h⟩ := root
  exact ⟨k,A,B,hA,hB,nA,nB,quotientRoot q hq D hex mul hD nA nB h⟩

private lemma arbitraryCase : H1 → H2 → H3 → H4 →
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p],
      p.Prime → ∀ (n d : ℕ) (I : Ideal (Forms K n)), SmoothProjective I d →
        (∃ m : ℕ, 0 < m ∧ ∃ s : Lift K n d → K,
          TwistedVolume I m s ∧ ∀ v, Frame I v → s v ≠ 0) →
        PicardFreeFinite I d := by
  intro fg loc tame wild K _ _ p _ hp n d I hs hv
  by_contra h
  obtain ⟨l,hl,hc,hf,hp'⟩ := reflection.{u}
  obtain ⟨L,hL,hcnt,hacl,hchar,J,hJ,hV,hbad⟩ := countableDescent hf hp' hc p I hs hv h
  exact hbad (smallCase fg loc tame wild L p hp n d J hJ hV)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_441495.main := by
  exact arbitraryCase

end OMA.R_mo_441495_R1
