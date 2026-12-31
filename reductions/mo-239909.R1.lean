import OMAStatements.S_mo_239909

/-!
# Splitting algebra, diffeomorphism tangent invertibility, adapted scaling, and local-to-global uniqueness for dynamically coherent center foliations

Source: https://mathoverflow.net/questions/239909

Splits `mo-239909` into two hypotheses:
* `H1`: Existence of an invariant center foliation `∃ R, Foliates f c C R` on a nonempty compact
  smooth manifold `M` from dynamical coherence (transverse intersection of the invariant `cs`- and
  `cu`-foliations).
* `H2`: Local plaque agreement — on a nonempty compact smooth manifold `M`, for any two invariant
  center foliations `R₁, R₂` tangent to `C` and any box atlas `boxes₁` witnessing `R₁`, every
  plaque of `boxes₁` is locally contained in a single `R₂`-leaf.

Unconditionally proved here:
1. Complete closure of the empty manifold case (`IsEmpty M`).
2. Full linear-algebraic decomposition of the three-way invariant splitting:
   `Disjoint (S x) (U x)`, `Disjoint (C x) (U x)`, modular intersection
   `(S x ⊔ C x) ⊓ (C x ⊔ U x) = C x`, transversality `(S x ⊔ C x) ⊔ (C x ⊔ U x) = ⊤`,
   exact `Module.finrank ℝ` formulas (`s`, `c`, `u`, `s + c`, `c + u`), and `3 ≤ n`.
3. Invertibility of `mfderiv f x` (with explicit inverse `mfderiv f.symm (f x)`), invariance of
   `S ⊔ C` and `C ⊔ U`, and `f.symm`-invariance of `S`, `C`, `U`.
4. Rescaling of `Adapted f S C U` to all nonzero vectors: strict contraction on `S`, strict
   expansion on `U`, and strict pointwise ratio domination `S < C < U`.
5. Basic foliation properties (`Equivalence R`, plaque immersion injectivity via rank-nullity,
   forward/backward `f`-iteration invariance) and the topological local-to-global uniqueness
   theorem: using connectedness of `E c` (`IsClopen`), local plaque containment in both
   directions forces global equality `R₁ = R₂`.
-/

namespace OMA.R_mo_239909_R1

open scoped Manifold ContDiff
open Set OMA.S_mo_239909

/-! ### 1. Empty manifold closure -/

private lemma main_of_isEmpty {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [IsEmpty M]
    (f : Dynamics n M) (c : ℕ) (C : Distribution n M) :
    ∃! R, Foliates f c C R := by
  refine ⟨fun x _ => isEmptyElim x, ?_, ?_⟩
  · refine ⟨∅, fun x => isEmptyElim x, fun _ hb => hb.elim, fun _ hb => hb.elim,
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  · intro R _
    funext x y
    exact isEmptyElim x

/-! ### 2. Linear algebra of the three-way invariant splitting -/

private lemma disjoint_SU {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    {S C U : Distribution n M} {x : M}
    (hsplit : Disjoint (S x) (C x) ∧ IsCompl (S x ⊔ C x) (U x)) :
    Disjoint (S x) (U x) :=
  hsplit.2.disjoint.mono_left le_sup_left

private lemma disjoint_CU {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    {S C U : Distribution n M} {x : M}
    (hsplit : Disjoint (S x) (C x) ∧ IsCompl (S x ⊔ C x) (U x)) :
    Disjoint (C x) (U x) :=
  hsplit.2.disjoint.mono_left le_sup_right

private lemma cs_inf_cu_eq_c {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    {S C U : Distribution n M} {x : M}
    (hsplit : Disjoint (S x) (C x) ∧ IsCompl (S x ⊔ C x) (U x)) :
    (S x ⊔ C x) ⊓ (C x ⊔ U x) = C x := by
  apply le_antisymm
  · intro v ⟨hvSC, hvCU⟩
    rcases Submodule.mem_sup.mp hvCU with ⟨c₁, hc₁, u₁, hu₁, rfl⟩
    have hu_in_SC : u₁ ∈ S x ⊔ C x := by
      have hc₁_in : c₁ ∈ S x ⊔ C x := Submodule.mem_sup_right hc₁
      simpa [add_sub_cancel_left] using (S x ⊔ C x).sub_mem hvSC hc₁_in
    have hu_zero : u₁ = 0 := by
      have hmem : u₁ ∈ (S x ⊔ C x) ⊓ U x := ⟨hu_in_SC, hu₁⟩
      rw [hsplit.2.inf_eq_bot] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem
    simpa [hu_zero] using hc₁
  · exact le_inf le_sup_right le_sup_left

private lemma cs_sup_cu_eq_top {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    {S C U : Distribution n M} {x : M}
    (hsplit : Disjoint (S x) (C x) ∧ IsCompl (S x ⊔ C x) (U x)) :
    (S x ⊔ C x) ⊔ (C x ⊔ U x) = ⊤ := by
  rw [eq_top_iff, ← hsplit.2.sup_eq_top]
  exact sup_le le_sup_left (le_sup_right.trans le_sup_right)

private lemma finrank_of_invariantBundle {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {k : ℕ} {D : Distribution n M}
    (hD : InvariantBundle f k D) (x : M) :
    Module.finrank ℝ (D x) = k := by
  obtain ⟨U, _, hxU, v, _, hframe⟩ := hD.2 x
  obtain ⟨hlin, hspan⟩ := hframe x hxU
  rw [← hspan, finrank_span_eq_card hlin, Fintype.card_fin]

private lemma finrank_cs {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {s c : ℕ} {S C : Distribution n M}
    (hS : InvariantBundle f s S) (hC : InvariantBundle f c C)
    {x : M} (hdisj : Disjoint (S x) (C x)) :
    Module.finrank ℝ (S x ⊔ C x : Submodule ℝ (TangentSpace 𝓘(ℝ, E n) x)) = s + c := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (E n))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (S x) (C x)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_of_invariantBundle hS x,
    finrank_of_invariantBundle hC x] at h
  exact h

private lemma finrank_cu {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {c u : ℕ} {S C U : Distribution n M}
    (hC : InvariantBundle f c C) (hU : InvariantBundle f u U)
    {x : M} (hsplit : Disjoint (S x) (C x) ∧ IsCompl (S x ⊔ C x) (U x)) :
    Module.finrank ℝ (C x ⊔ U x : Submodule ℝ (TangentSpace 𝓘(ℝ, E n) x)) = c + u := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (E n))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (C x) (U x)
  rw [(disjoint_CU hsplit).eq_bot, finrank_bot, add_zero, finrank_of_invariantBundle hC x,
    finrank_of_invariantBundle hU x] at h
  exact h

/-! ### 3. Diffeomorphism tangent-map invertibility and inverse bundle invariance -/

private lemma mfderiv_symm_comp_mfderiv {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (f : Dynamics n M) (x : M) :
    (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f.symm (f x)).comp
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E n) x) := by
  have hf : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x :=
    (f.mdifferentiable (by decide)) x
  have hfs : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) f.symm (f x) :=
    (f.symm.mdifferentiable (by decide)) (f x)
  rw [← mfderiv_comp x hfs hf]
  have hcomp : (f.symm ∘ f) = id := by
    funext y
    exact f.symm_apply_apply y
  rw [hcomp, mfderiv_id]

private lemma mfderiv_comp_mfderiv_symm {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (f : Dynamics n M) (x : M) :
    (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f (f.symm x)).comp
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f.symm x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E n) x) := by
  have hf : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) f (f.symm x) :=
    (f.mdifferentiable (by decide)) (f.symm x)
  have hfs : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) f.symm x :=
    (f.symm.mdifferentiable (by decide)) x
  rw [← mfderiv_comp x hf hfs]
  have hcomp : (f ∘ f.symm) = id := by
    funext y
    exact f.apply_symm_apply y
  rw [hcomp, mfderiv_id]

private lemma invariantBundle_symm_map {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {k : ℕ} {D : Distribution n M}
    (hD : InvariantBundle f k D) (x : M) :
    (D x).map (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f.symm x).toLinearMap = D (f.symm x) := by
  suffices h : ∀ y z : M, f y = z →
      (D z).map (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f.symm z).toLinearMap = D (f.symm z) by
    exact h (f.symm x) x (f.apply_symm_apply x)
  rintro y _ rfl
  have hsy : f.symm (f y) = y := f.symm_apply_apply y
  have hmem_iff : ∀ u : E n,
      (u : TangentSpace 𝓘(ℝ, E n) (f.symm (f y))) ∈ D (f.symm (f y)) ↔
        (u : TangentSpace 𝓘(ℝ, E n) y) ∈ D y :=
    fun u => iff_of_eq (congrArg (fun p : M => (u : TangentSpace 𝓘(ℝ, E n) p) ∈ D p) hsy)
  have hcomp := mfderiv_symm_comp_mfderiv f y
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [← hD.1 y] at hv
    rcases hv with ⟨u, hu, rfl⟩
    have hu_eq : (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f.symm (f y))
        ((mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f y) u) = u :=
      congrArg (fun L => L u) hcomp
    have hmem : (u : TangentSpace 𝓘(ℝ, E n) (f.symm (f y))) ∈ D (f.symm (f y)) :=
      (hmem_iff u).mpr hu
    exact hu_eq.symm ▸ hmem
  · intro hw
    have hwy : (w : TangentSpace 𝓘(ℝ, E n) y) ∈ D y := (hmem_iff w).mp hw
    refine ⟨(mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f y) w, ?_, ?_⟩
    · rw [← hD.1 y]
      exact Submodule.mem_map_of_mem hwy
    · exact congrArg (fun L => L w) hcomp

private lemma invariant_sup_map {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {k₁ k₂ : ℕ} {D₁ D₂ : Distribution n M}
    (h₁ : InvariantBundle f k₁ D₁) (h₂ : InvariantBundle f k₂ D₂) (x : M) :
    (D₁ x ⊔ D₂ x).map (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x).toLinearMap =
      D₁ (f x) ⊔ D₂ (f x) := by
  rw [Submodule.map_sup, h₁.1 x, h₂.1 x]

/-! ### 4. Adapted metric rescaling to all nonzero vectors -/

private lemma unit_rescale_inner {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (fun x : M => TangentSpace 𝓘(ℝ, E n) x))
    (x : M) {v : TangentSpace 𝓘(ℝ, E n) x} (hv : v ≠ 0) :
    let t := (Real.sqrt (g.inner x v v))⁻¹
    g.inner x (t • v) (t • v) = 1 := by
  have hpos : 0 < g.inner x v v := g.pos x v hv
  have hsq : Real.sqrt (g.inner x v v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  dsimp only
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hmul : (Real.sqrt (g.inner x v v))⁻¹ * ((Real.sqrt (g.inner x v v))⁻¹ * g.inner x v v) =
      ((Real.sqrt (g.inner x v v)) ^ 2)⁻¹ * g.inner x v v := by
    field_simp
  rw [hmul, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma adapted_nonzero_ratios {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {S C U : Distribution n M}
    (hAd : Adapted f S C U) :
    ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (fun x : M => TangentSpace 𝓘(ℝ, E n) x),
      ∀ x : M, ∀ s ∈ S x, ∀ c ∈ C x, ∀ u ∈ U x,
        s ≠ 0 → c ≠ 0 → u ≠ 0 →
        let D := mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x
        let rs := g.inner (f x) (D s) (D s) / g.inner x s s
        let rc := g.inner (f x) (D c) (D c) / g.inner x c c
        let ru := g.inner (f x) (D u) (D u) / g.inner x u u
        rs < 1 ∧ rs < rc ∧ rc < ru ∧ 1 < ru := by
  obtain ⟨g, hg⟩ := hAd
  refine ⟨g, fun x s hs c hc u hu hs0 hc0 hu0 => ?_⟩
  have hps : 0 < g.inner x s s := g.pos x s hs0
  have hpc : 0 < g.inner x c c := g.pos x c hc0
  have hpu : 0 < g.inner x u u := g.pos x u hu0
  set ts := (Real.sqrt (g.inner x s s))⁻¹
  set tc := (Real.sqrt (g.inner x c c))⁻¹
  set tu := (Real.sqrt (g.inner x u u))⁻¹
  have h1 := hg x (ts • s) ((S x).smul_mem ts hs) (tc • c) ((C x).smul_mem tc hc)
    (tu • u) ((U x).smul_mem tu hu)
    (unit_rescale_inner g x hs0) (unit_rescale_inner g x hc0) (unit_rescale_inner g x hu0)
  have hratio : ∀ (v : TangentSpace 𝓘(ℝ, E n) x) (hv : v ≠ 0),
      g.inner (f x)
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x (((Real.sqrt (g.inner x v v))⁻¹) • v))
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x (((Real.sqrt (g.inner x v v))⁻¹) • v)) =
      g.inner (f x) (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x v)
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x v) / g.inner x v v := by
    intro v hv
    have hpv : 0 < g.inner x v v := g.pos x v hv
    simp only [map_smul, smul_apply, smul_eq_mul]
    calc (Real.sqrt (g.inner x v v))⁻¹ *
          ((Real.sqrt (g.inner x v v))⁻¹ *
            g.inner (f x) (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x v)
              (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x v))
      _ = ((Real.sqrt (g.inner x v v)) * (Real.sqrt (g.inner x v v)))⁻¹ *
            g.inner (f x) (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x v)
              (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x v) := by
          rw [mul_inv, mul_assoc]
      _ = g.inner (f x) (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x v)
            (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) f x v) / g.inner x v v := by
          rw [Real.mul_self_sqrt hpv.le, div_eq_inv_mul]
  simpa only [ts, tc, tu, hratio s hs0, hratio c hc0, hratio u hu0] using h1

/-! ### 5. Foliation structure and local-to-global uniqueness via connectedness -/

private lemma foliates_equivalence {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {k : ℕ} {D : Distribution n M} {R : M → M → Prop}
    (hF : Foliates f k D R) : Equivalence R := by
  obtain ⟨boxes, _, _, _, hEqv, _⟩ := hF
  have he : Equivalence (Relation.EqvGen (fun p q : M =>
      ∃ b ∈ boxes, ∃ v w z, b (v, z) = p ∧ b (w, z) = q)) :=
    Relation.EqvGen.is_equivalence _
  refine ⟨fun x => (hEqv x x).mpr (he.refl x),
    fun h => (hEqv _ _).mpr (he.symm ((hEqv _ _).mp h)),
    fun h₁ h₂ => (hEqv _ _).mpr (he.trans ((hEqv _ _).mp h₁) ((hEqv _ _).mp h₂))⟩

private lemma foliates_plaque_mfderiv_injective {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {k : ℕ} {D : Distribution n M}
    (hD : InvariantBundle f k D)
    {b : OpenPartialHomeomorph (E k × E (n - k)) M} {z : E (n - k)} {v : E k}
    (hrange : LinearMap.range
      (mfderiv 𝓘(ℝ, E k) 𝓘(ℝ, E n) (fun w : E k => b (w, z)) v).toLinearMap =
      D (b (v, z))) :
    Function.Injective
      (mfderiv 𝓘(ℝ, E k) 𝓘(ℝ, E n) (fun w : E k => b (w, z)) v).toLinearMap := by
  set L := (mfderiv 𝓘(ℝ, E k) 𝓘(ℝ, E n) (fun w : E k => b (w, z)) v).toLinearMap
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E k) v) :=
    inferInstanceAs (FiniteDimensional ℝ (E k))
  have hrk : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, E k) v) :=
    LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E k) v) = k := by
    change Module.finrank ℝ (E k) = k
    simp [E]
  have hran : Module.finrank ℝ (LinearMap.range L) = k := by
    rw [hrange]
    exact finrank_of_invariantBundle hD (b (v, z))
  have hker0 : Module.finrank ℝ (LinearMap.ker L) = 0 := by omega
  have hker_bot : LinearMap.ker L = ⊥ :=
    Submodule.finrank_eq_zero.mp hker0
  exact LinearMap.ker_eq_bot.mp hker_bot

private lemma foliates_iterate_iff {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {f : Dynamics n M} {k : ℕ} {D : Distribution n M} {R : M → M → Prop}
    (hF : Foliates f k D R) (m : ℕ) (x y : M) :
    R (f^[m] x) (f^[m] y) ↔ R x y := by
  obtain ⟨_, _, _, _, _, hInv⟩ := hF
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hInv, ih]

private lemma foliates_le_of_local_plaque_mem {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {k : ℕ} {R₁ R₂ : M → M → Prop}
    (boxes₁ : Set (OpenPartialHomeomorph (E k × E (n - k)) M))
    (hEqv₁ : ∀ x y, R₁ x y ↔ Relation.EqvGen (fun p q : M =>
      ∃ b ∈ boxes₁, ∃ v w z, b (v, z) = p ∧ b (w, z) = q) x y)
    (hEqv₂ : Equivalence R₂)
    (hloc : ∀ b ∈ boxes₁, ∀ (v : E k) (z : E (n - k)),
      ∃ W : Set (E k), IsOpen W ∧ v ∈ W ∧ ∀ w ∈ W, R₂ (b (w, z)) (b (v, z))) :
    ∀ x y, R₁ x y → R₂ x y := by
  have hplaque : ∀ b ∈ boxes₁, ∀ (v w : E k) (z : E (n - k)), R₂ (b (v, z)) (b (w, z)) := by
    intro b hb v w z
    let A : Set (E k) := {u : E k | R₂ (b (u, z)) (b (0, z))}
    have h0 : (0 : E k) ∈ A := hEqv₂.refl _
    have hopen : IsOpen A := by
      rw [isOpen_iff_forall_mem_open]
      intro u hu
      obtain ⟨W, hWopen, huW, hWrel⟩ := hloc b hb u z
      exact ⟨W, fun u' hu' => hEqv₂.trans (hWrel u' hu') hu, hWopen, huW⟩
    have hclosed : IsClosed A := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro u hu
      obtain ⟨W, hWopen, huW, hWrel⟩ := hloc b hb u z
      refine ⟨W, fun u' hu' hu'A => hu ?_, hWopen, huW⟩
      exact hEqv₂.trans (hEqv₂.symm (hWrel u' hu')) hu'A
    have hAuniv : A = Set.univ :=
      IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
    have hvA : v ∈ A := hAuniv.symm ▸ Set.mem_univ v
    have hwA : w ∈ A := hAuniv.symm ▸ Set.mem_univ w
    exact hEqv₂.trans hvA (hEqv₂.symm hwA)
  intro x y hxy
  have hgen := (hEqv₁ x y).mp hxy
  clear hxy
  induction hgen with
  | rel p q h =>
    rcases h with ⟨b, hb, v, w, z, rfl, rfl⟩
    exact hplaque b hb v w z
  | refl p => exact hEqv₂.refl p
  | symm p q _ ih => exact hEqv₂.symm ih
  | trans p q r _ _ ih₁ ih₂ => exact hEqv₂.trans ih₁ ih₂

/-! ### 6. Reduction hypotheses and main reduction -/

/-- Existence of an invariant center foliation on a nonempty compact smooth manifold from
dynamical coherence (transverse intersection of the invariant `cs`- and `cu`-foliations). -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Nonempty M],
    ∀ (f : Dynamics n M) (s c u : ℕ) (S C U : Distribution n M),
      0 < s → 0 < c → 0 < u → s + c + u = n →
      InvariantBundle f s S → InvariantBundle f c C → InvariantBundle f u U →
      (∀ x, Disjoint (S x) (C x) ∧ IsCompl (S x ⊔ C x) (U x)) →
      Adapted f S C U →
      (∃ R, Foliates f (s + c) (fun x => S x ⊔ C x) R) →
      (∃ R, Foliates f (c + u) (fun x => C x ⊔ U x) R) →
      ∃ R, Foliates f c C R

/-- Local plaque agreement for invariant center foliations on a nonempty compact smooth manifold:
for any two invariant center foliations `R₁, R₂` tangent to `C` and any foliation box atlas
`boxes₁` witnessing `R₁`, every plaque of `boxes₁` is locally contained in a single `R₂`-leaf. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Nonempty M],
    ∀ (f : Dynamics n M) (s c u : ℕ) (S C U : Distribution n M),
      0 < s → 0 < c → 0 < u → s + c + u = n →
      InvariantBundle f s S → InvariantBundle f c C → InvariantBundle f u U →
      (∀ x, Disjoint (S x) (C x) ∧ IsCompl (S x ⊔ C x) (U x)) →
      Adapted f S C U →
      (∃ R, Foliates f (s + c) (fun x => S x ⊔ C x) R) →
      (∃ R, Foliates f (c + u) (fun x => C x ⊔ U x) R) →
      ∀ (R₁ R₂ : M → M → Prop)
        (boxes₁ : Set (OpenPartialHomeomorph (E c × E (n - c)) M)),
        (∀ x : M, ∃ b ∈ boxes₁, x ∈ b.target) →
        (∀ b ∈ boxes₁, b.source = univ ∧ ∀ z : E (n - c),
          let plaque := fun v : E c => b (v, z)
          ContMDiff 𝓘(ℝ, E c) 𝓘(ℝ, E n) 1 plaque ∧
            ∀ v, LinearMap.range (mfderiv 𝓘(ℝ, E c) 𝓘(ℝ, E n) plaque v).toLinearMap =
              C (plaque v)) →
        (∀ b ∈ boxes₁, ∀ a ∈ boxes₁, ∀ v z, b (v, z) ∈ a.target →
          ∃ W : Set (E c), IsOpen W ∧ v ∈ W ∧
            ∀ w ∈ W, b (w, z) ∈ a.target ∧ (a.symm (b (w, z))).2 = (a.symm (b (v, z))).2) →
        (∀ x y, R₁ x y ↔ Relation.EqvGen (fun p q : M =>
          ∃ b ∈ boxes₁, ∃ v w z, b (v, z) = p ∧ b (w, z) = q) x y) →
        (∀ x y, R₁ (f x) (f y) ↔ R₁ x y) →
        Foliates f c C R₂ →
        ∀ b ∈ boxes₁, ∀ (v : E c) (z : E (n - c)),
          ∃ W : Set (E c), IsOpen W ∧ v ∈ W ∧ ∀ w ∈ W, R₂ (b (w, z)) (b (v, z))

theorem main : H1 → H2 → type_of% @OMA.S_mo_239909.main := by
  intro h1 h2 n M _ _ _ _ _ f s c u S C U hs hc hu hsum hS hC hU hsplit hAd hcs hcu
  rcases isEmpty_or_nonempty M with hEmp | hNe
  · exact main_of_isEmpty f c C
  · obtain ⟨R₀, hR₀⟩ := h1 n M f s c u S C U hs hc hu hsum hS hC hU hsplit hAd hcs hcu
    refine ⟨R₀, hR₀, fun R₁ hR₁ => ?_⟩
    have ⟨boxes₁, hcov₁, hplq₁, hov₁, hEqv₁, hInv₁⟩ := hR₁
    have ⟨boxes₀, hcov₀, hplq₀, hov₀, hEqv₀, hInv₀⟩ := hR₀
    have hloc₁₀ := h2 n M f s c u S C U hs hc hu hsum hS hC hU hsplit hAd hcs hcu
      R₁ R₀ boxes₁ hcov₁ hplq₁ hov₁ hEqv₁ hInv₁ hR₀
    have hloc₀₁ := h2 n M f s c u S C U hs hc hu hsum hS hC hU hsplit hAd hcs hcu
      R₀ R₁ boxes₀ hcov₀ hplq₀ hov₀ hEqv₀ hInv₀ hR₁
    have h₁₀ := foliates_le_of_local_plaque_mem boxes₁ hEqv₁ (foliates_equivalence hR₀) hloc₁₀
    have h₀₁ := foliates_le_of_local_plaque_mem boxes₀ hEqv₀ (foliates_equivalence hR₁) hloc₀₁
    funext x y
    exact propext ⟨h₁₀ x y, h₀₁ x y⟩

end OMA.R_mo_239909_R1
