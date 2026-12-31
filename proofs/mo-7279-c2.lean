import OMAStatements.S_mo_7279_c2

open OMA.S_mo_7279_c2

variable {R : Type} [Ring R]

private theorem sumFP (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, Module.Injective R (M i)) : FPInjective R (DirectSum ℕ M) := by
  classical
  intro n K hK f
  let : Module.Finite R K := Module.Finite.iff_fg.mpr hK
  obtain ⟨m, a, ha⟩ := Module.Finite.exists_fin (R := R) (M := K)
  let S := Finset.univ.biUnion fun j => DFinsupp.support (f (a j))
  choose g hg using fun i => (h i).out K.subtype K.subtype_injective
    ((DirectSum.component R ℕ M i).comp f)
  refine ⟨∑ i ∈ S, (DirectSum.lof R ℕ M i).comp (g i), LinearMap.ext_on_range ha ?_⟩
  intro j
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, hg]
  change ∑ i ∈ S, DirectSum.of M i (f (a j) i) = f (a j)
  refine Eq.trans (Finset.sum_subset (s₁ := DFinsupp.support (f (a j))) ?_ ?_).symm
    (DirectSum.sum_support_of (f (a j)))
  · exact fun _ hi => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
  · intro i _ hi
    have hz : f (a j) i = 0 := by simpa [DFinsupp.mem_support_iff] using hi
    rw [hz, map_zero]

-- A generating family of the right dual gives one map that works for all targets.
private theorem factorProjective {A : Type} [AddCommGroup A] [Module R A] [Module.Finite R A]
    {n : ℕ} (u : A →ₗ[R] (Fin n → R))
    (hu : ∀ l : A →ₗ[R] R, ∃ b : (Fin n → R) →ₗ[R] R, b.comp u = l)
    {P : Type} [AddCommGroup P] [Module R P] (hP : Module.Projective R P)
    (f : A →ₗ[R] P) : ∃ v : (Fin n → R) →ₗ[R] P, v.comp u = f := by
  classical
  obtain ⟨s, hs⟩ := hP.out
  obtain ⟨m, a, ha⟩ := Module.Finite.exists_fin (R := R) (M := A)
  let S := Finset.univ.biUnion fun j => (s (f (a j))).support
  choose b hb using fun p : P => hu ((Finsupp.lapply p).comp (s.comp f))
  let g : (Fin n → R) →ₗ[R] (P →₀ R) := ∑ p ∈ S, (Finsupp.lsingle p).comp (b p)
  refine ⟨(Finsupp.linearCombination R (id : P → P)).comp g, LinearMap.ext_on_range ha ?_⟩
  intro j
  have e : g (u (a j)) = s (f (a j)) := by
    have hb' (p : P) : b p (u (a j)) = s (f (a j)) p := DFunLike.congr_fun (hb p) (a j)
    simp only [g, LinearMap.sum_apply, LinearMap.comp_apply, hb', Finsupp.lsingle_apply]
    refine Eq.trans (Finset.sum_subset (s₁ := (s (f (a j))).support) ?_ ?_).symm
      (Finsupp.sum_single _)
    · exact fun _ hi => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
    · intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp, Finsupp.single_zero]
  simp only [LinearMap.comp_apply, e]
  exact hs _

theorem OMA.solution : type_of% @OMA.S_mo_7279_c2.main := by
  intro R inst
  constructor
  · intro hd M _ _ h
    exact hd _ (sumFP M h)
  · intro hc hd M _ _ h
    apply hd
    intro A _ _ fp f
    let := hc A
    obtain ⟨n, l, hl⟩ := Module.Finite.exists_fin (R := Rᵐᵒᵖ) (M := A →ₗ[R] R)
    let u := LinearMap.pi l
    have hu : ∀ t : A →ₗ[R] R, ∃ b : (Fin n → R) →ₗ[R] R, b.comp u = t := by
      have he : ⊤ ≤ LinearMap.range (LinearMap.lcomp Rᵐᵒᵖ R u) := by
        rw [← hl, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨LinearMap.proj i, rfl⟩
      exact fun t => he (Submodule.mem_top : t ∈ ⊤)
    choose v hv using fun i => factorProjective u hu (h i) ((LinearMap.proj i).comp f)
    refine ⟨n, u, LinearMap.pi v, ?_⟩
    exact LinearMap.ext fun x => funext fun i => DFunLike.congr_fun (hv i) x
