import OMAStatements.S_mo_136103_c2

open MvPolynomial OMA.S_mo_136103_c2

namespace ProjectiveCriterion

variable {K ι : Type} [Field K]
variable {Q R : Set (Projectivization K (ι → K))}

private lemma point_iff (v : ι → K) (hv : v ≠ 0) :
    v ∈ reps Q ↔ Projectivization.mk K v hv ∈ Q :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hv, h⟩⟩

private lemma image_iff (e : (ι → K) ≃ₗ[K] (ι → K)) :
    Projectivization.map e.toLinearMap e.injective '' Q = R ↔
      ∀ v, v ∈ reps Q ↔ e v ∈ reps R := by
  constructor
  · intro h v
    by_cases hv : v = 0
    · simp [hv, reps]
    have he : e v ≠ 0 := e.map_ne_zero_iff.mpr hv
    rw [point_iff v hv, point_iff (e v) he, ← h]
    change _ ↔ Projectivization.map e.toLinearMap e.injective
      (Projectivization.mk K v hv) ∈ _
    constructor
    · exact fun hp => ⟨_, hp, rfl⟩
    · rintro ⟨p, hp, heq⟩
      exact (Projectivization.map_injective e.toLinearMap e.injective heq) ▸ hp
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      induction p using Projectivization.ind with
      | h v hv =>
        exact (point_iff (e v) (e.map_ne_zero_iff.mpr hv)).mp
          ((h v).mp ⟨hv, hp⟩)
    · intro p hp
      induction p using Projectivization.ind with
      | h w hw =>
        obtain ⟨v, rfl⟩ := e.surjective w
        obtain ⟨hv, hq⟩ := (h v).mpr ⟨hw, hp⟩
        exact ⟨Projectivization.mk K v hv, hq, rfl⟩

private lemma subst_hom {F : ι → MvPolynomial ι K} (hF : ∀ i, (F i).IsHomogeneous 1)
    {p : MvPolynomial ι K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (aeval F p).IsHomogeneous d := by
  simpa only [one_mul] using hp.aeval F hF

section Forward

variable [Fintype ι] [DecidableEq ι]

/-- 线性映射各分量的坐标式。 -/
private noncomputable def forms (f : (ι → K) →ₗ[K] (ι → K)) (i : ι) :
    MvPolynomial ι K :=
  ∑ j, X j * C (f (fun k => if j = k then 1 else 0) i)

private lemma forms_hom (f : (ι → K) →ₗ[K] (ι → K)) (i : ι) :
    (forms f i).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  rw [mul_comm]
  exact (isHomogeneous_X K j).C_mul _

private lemma eval_forms (f : (ι → K) →ₗ[K] (ι → K)) (v : ι → K) (i : ι) :
    aeval v (forms f i) = f v i := by
  conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ f v]
  simp [forms, Finset.sum_apply]

private lemma eval_subst (f : (ι → K) →ₗ[K] (ι → K)) (v : ι → K)
    (p : MvPolynomial ι K) : aeval v (aeval (forms f) p) = aeval (f v) p := by
  rw [comp_aeval_apply]
  simp only [eval_forms]

private noncomputable def pull (f : (ι → K) →ₗ[K] (ι → K))
    (hf : Set.MapsTo f (reps Q) (reps R)) : Coord R →ₐ[K] Coord Q :=
  Ideal.quotientMapₐ (formsIdeal Q) (aeval (forms f)) (by
    apply Ideal.span_le.mpr
    rintro p ⟨⟨d, hd⟩, hp⟩
    change aeval (forms f) p ∈ formsIdeal Q
    refine Ideal.subset_span ⟨⟨d, subst_hom (forms_hom f) hd⟩, ?_⟩
    apply mem_vanishingIdeal_iff.mpr
    intro v hv
    rw [eval_subst]
    exact mem_vanishingIdeal_iff.mp hp _ (hf hv))

private lemma pull_piece (f : (ι → K) →ₗ[K] (ι → K))
    (hf : Set.MapsTo f (reps Q) (reps R)) (d : ℕ) :
    Set.MapsTo (pull f hf) (piece R d) (piece Q d) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨aeval (forms f) p, subst_hom (forms_hom f) hp, rfl⟩

private lemma pull_comp (f g : (ι → K) →ₗ[K] (ι → K))
    (hf : Set.MapsTo f (reps Q) (reps R)) (hg : Set.MapsTo g (reps R) (reps Q))
    (hgf : Function.LeftInverse g f) :
    (pull f hf).comp (pull g hg) = AlgHom.id K (Coord Q) := by
  let π := Ideal.Quotient.mkₐ K (formsIdeal Q)
  suffices h : ((pull f hf).comp (pull g hg)).comp π = π by
    apply AlgHom.ext
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (formsIdeal Q) a
    exact DFunLike.congr_fun h p
  apply MvPolynomial.algHom_ext
  intro i
  change Ideal.Quotient.mk (formsIdeal Q) (aeval (forms f) (aeval (forms g) (X i))) =
    Ideal.Quotient.mk (formsIdeal Q) (X i)
  apply Ideal.Quotient.eq.mpr
  have hi := isHomogeneous_X K i
  refine Ideal.subset_span ⟨⟨1, (subst_hom (forms_hom f)
    (subst_hom (forms_hom g) hi)).sub hi⟩, ?_⟩
  apply mem_vanishingIdeal_iff.mpr
  intro v _
  rw [map_sub, eval_subst, eval_subst, hgf v, sub_self]

lemma forward (e : (ι → K) ≃ₗ[K] (ι → K))
    (h : Projectivization.map e.toLinearMap e.injective '' Q = R) :
    ∃ φ : Coord R ≃ₐ[K] Coord Q, ∀ (d : ℕ) (a : Coord R),
      a ∈ piece R d ↔ φ a ∈ piece Q d := by
  have he := (image_iff e).mp h
  have hf : Set.MapsTo e.toLinearMap (reps Q) (reps R) := fun {v} hv => (he v).mp hv
  have hg : Set.MapsTo e.symm.toLinearMap (reps R) (reps Q) := by
    intro w hw
    exact (he (e.symm w)).mpr (by simpa using hw)
  let φ := AlgEquiv.ofAlgHom (pull _ hf) (pull _ hg)
    (pull_comp _ _ hf hg e.symm_apply_apply) (pull_comp _ _ hg hf e.apply_symm_apply)
  refine ⟨φ, fun d a => ⟨fun ha => pull_piece _ hf d ha, ?_⟩⟩
  intro ha
  have hb : φ.symm (φ a) ∈ piece R d := pull_piece _ hg d ha
  rwa [φ.symm_apply_apply] at hb

end Forward

/-- 一次齐次式求值给出线性泛函。 -/
private lemma linear_form (p : MvPolynomial ι K) (hp : p.IsHomogeneous 1) :
    ∃ l : (ι → K) →ₗ[K] K, ∀ v, aeval v p = l v := by
  change p ∈ homogeneousSubmodule ι K 1 at hp
  rw [homogeneousSubmodule_one_eq_span_X] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    exact ⟨LinearMap.proj i, fun v => aeval_X v i⟩
  | zero => exact ⟨0, fun v => map_zero _⟩
  | add p q _ _ ihp ihq =>
    obtain ⟨l, hl⟩ := ihp
    obtain ⟨m, hm⟩ := ihq
    exact ⟨l + m, fun v => by rw [map_add, hl, hm]; rfl⟩
  | smul a p _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨a • l, fun v => by rw [map_smul, hl]; rfl⟩

/-- 每个多项式沿 f 的拉回都有代表元，且其商类由 φ 给出。 -/
private def Realizes (φ : Coord R ≃ₐ[K] Coord Q) (f : (ι → K) →ₗ[K] (ι → K)) : Prop :=
  ∀ p : MvPolynomial ι K, ∃ q : MvPolynomial ι K,
    Ideal.Quotient.mk (formsIdeal Q) q = φ (Ideal.Quotient.mk (formsIdeal R) p) ∧
    ∀ v : ι → K, aeval v q = aeval (f v) p

private lemma lift_coordinates (φ : Coord R ≃ₐ[K] Coord Q)
    (hφ : ∀ a ∈ piece R 1, φ a ∈ piece Q 1) :
    ∃ f : (ι → K) →ₗ[K] (ι → K), Realizes φ f := by
  have hX (i : ι) : ∃ p : MvPolynomial ι K, p.IsHomogeneous 1 ∧
      Ideal.Quotient.mk (formsIdeal Q) p = φ (Ideal.Quotient.mk (formsIdeal R) (X i)) :=
    hφ _ ⟨X i, isHomogeneous_X K i, rfl⟩
  choose F hF hclass using hX
  choose l hl using fun i => linear_form (F i) (hF i)
  refine ⟨LinearMap.pi l, ?_⟩
  have h : (Ideal.Quotient.mkₐ K (formsIdeal Q)).comp (aeval F) =
      φ.toAlgHom.comp (Ideal.Quotient.mkₐ K (formsIdeal R)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X]
    exact hclass i
  intro p
  refine ⟨aeval F p, DFunLike.congr_fun h p, ?_⟩
  intro v
  have hv : (fun i => aeval v (F i)) = (LinearMap.pi l) v := funext fun i => hl i v
  rw [comp_aeval_apply, hv]

private lemma ideal_vanishes : formsIdeal Q ≤ vanishingIdeal K (reps Q) :=
  Ideal.span_le.mpr fun _ hp => hp.2

private lemma inverse_on_reps {φ : Coord R ≃ₐ[K] Coord Q}
    {f g : (ι → K) →ₗ[K] (ι → K)} (hf : Realizes φ f) (hg : Realizes φ.symm g)
    (v : ι → K) (hv : v ∈ reps Q) : g (f v) = v := by
  funext i
  obtain ⟨q, hq, eq⟩ := hg (X i)
  obtain ⟨p, hp, ep⟩ := hf q
  rw [hq, φ.apply_symm_apply] at hp
  have h := mem_vanishingIdeal_iff.mp (ideal_vanishes (Ideal.Quotient.eq.mp hp)) v hv
  rwa [map_sub, ep, eq, aeval_X, aeval_X, sub_eq_zero] at h

private lemma maps_reps (hR : IsProjectiveAlgebraic R) {φ : Coord R ≃ₐ[K] Coord Q}
    {f g : (ι → K) →ₗ[K] (ι → K)} (hf : Realizes φ f) (hg : Realizes φ.symm g) :
    Set.MapsTo f (reps Q) (reps R) := by
  obtain ⟨S, hS, hR⟩ := hR
  intro v hv
  apply (hR (f v)).mpr
  constructor
  · intro hz
    have h := inverse_on_reps hf hg v hv
    rw [hz, map_zero] at h
    exact hv.choose h.symm
  · intro p hp
    have hI : p ∈ formsIdeal R := by
      refine Ideal.subset_span ⟨hS p hp, mem_vanishingIdeal_iff.mpr ?_⟩
      exact fun w hw => ((hR w).mp hw).2 p hp
    obtain ⟨q, hq, heval⟩ := hf p
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hI, map_zero] at hq
    rw [← heval]
    exact mem_vanishingIdeal_iff.mp (ideal_vanishes (Ideal.Quotient.eq_zero_iff_mem.mp hq)) v hv

/-- 在代表元的线性包上可逆即可，无须假设代数集非退化。 -/
private lemma extend_on_span [Fintype ι] (f g : (ι → K) →ₗ[K] (ι → K))
    (s : Set (ι → K)) (h : ∀ v ∈ s, g (f v) = v) :
    ∃ e : (ι → K) ≃ₗ[K] (ι → K), ∀ v ∈ s, e v = f v := by
  let W := Submodule.span K s
  let t := f.comp W.subtype
  have hinj : Function.Injective t := by
    have ha : Set.EqOn (g.comp f) (LinearMap.id : (ι → K) →ₗ[K] (ι → K)) s :=
      fun {v} hv => h v hv
    have hb (x : W) : g (t x) = x := LinearMap.eqOn_span ha x.property
    intro x y hxy
    exact Subtype.ext ((hb x).symm.trans ((congrArg g hxy).trans (hb y)))
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective t hinj)
  exact ⟨e, fun v hv => (he ⟨v, Submodule.subset_span hv⟩).symm⟩

lemma backward [Fintype ι] (hQ : IsProjectiveAlgebraic Q) (hR : IsProjectiveAlgebraic R)
    (φ : Coord R ≃ₐ[K] Coord Q) (hφ : ∀ (d : ℕ) (a : Coord R), a ∈ piece R d ↔ φ a ∈ piece Q d) :
    ∃ e : (ι → K) ≃ₗ[K] (ι → K), Projectivization.map e.toLinearMap e.injective '' Q = R := by
  obtain ⟨f, hf⟩ := lift_coordinates φ (fun a => (hφ 1 a).mp)
  obtain ⟨g, hg⟩ := lift_coordinates φ.symm (by
    intro b hb
    exact (hφ 1 (φ.symm b)).mpr (by simpa using hb))
  obtain ⟨e, he⟩ := extend_on_span f g (reps Q) (inverse_on_reps hf hg)
  refine ⟨e, (image_iff e).mpr ?_⟩
  intro v
  constructor
  · intro hv
    rw [he v hv]
    exact maps_reps hR hf hg hv
  · intro hv
    have hw : g (e v) ∈ reps Q := maps_reps hQ hg hf hv
    have h : g (e v) = v := e.injective ((he _ hw).trans (inverse_on_reps hg hf _ hv))
    rwa [h] at hw

end ProjectiveCriterion

theorem OMA.solution : type_of% @OMA.S_mo_136103_c2.main := by
  intro K _ n Q R hQ hR
  constructor
  · rintro ⟨e, he⟩
    exact ProjectiveCriterion.forward e he
  · rintro ⟨φ, hφ⟩
    exact ProjectiveCriterion.backward hQ hR φ hφ
