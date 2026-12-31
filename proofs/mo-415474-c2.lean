import OMAStatements.S_mo_415474_c2

open scoped MonoidAlgebra BigOperators DirectSum

universe u

lemma isSemisimpleModule_prod {R : Type*} {A B : Type u} [Ring R]
    [AddCommGroup A] [Module R A] [IsSemisimpleModule R A]
    [AddCommGroup B] [Module R B] [IsSemisimpleModule R B] :
    IsSemisimpleModule R (A × B) := by
  let p : Submodule R (A × B) := LinearMap.range (LinearMap.inl R A B)
  let q : Submodule R (A × B) := LinearMap.range (LinearMap.inr R A B)
  have hp : IsSemisimpleModule R p :=
    IsSemisimpleModule.congr (LinearEquiv.ofInjective (LinearMap.inl R A B) fun _ _ h => congr_arg Prod.fst h).symm
  have hq : IsSemisimpleModule R q :=
    IsSemisimpleModule.congr (LinearEquiv.ofInjective (LinearMap.inr R A B) fun _ _ h => congr_arg Prod.snd h).symm
  have hsup : IsSemisimpleModule R ↥(p ⊔ q) := IsSemisimpleModule.sup hp hq
  have htop : p ⊔ q = ⊤ := eq_top_iff.mpr fun ⟨a, b⟩ _ =>
    Submodule.mem_sup.mpr ⟨(a, 0), ⟨a, rfl⟩, (0, b), ⟨b, rfl⟩, by ext <;> simp⟩
  exact IsSemisimpleModule.congr ((LinearEquiv.ofEq (p ⊔ q) ⊤ htop).trans Submodule.topEquiv).symm

lemma char_fin_zero {G K : Type*} [Group G] [Field K] (ρ : Representation K G (Fin 0 → K)) :
    ρ.character = 0 := by
  ext g
  simp only [Representation.character, Pi.zero_apply]
  rw [Subsingleton.elim (ρ g) 0, map_zero]

namespace OMA_mo_415474_c2_aux

open OMA.S_mo_415474_c2

/-! ### 1. Basic helpers transferring representations and characters -/

noncomputable def reindexRep {G K V W : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (e : V ≃ₗ[K] W) : Representation K G W where
  toFun g := e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
  map_one' := by ext w; simp
  map_mul' g h := by ext w; simp

noncomputable def reindexEquiv {G K V W : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (e : V ≃ₗ[K] W) : ρ.Equiv (reindexRep ρ e) where
  toLinearEquiv := e
  isIntertwining' g := by ext v; simp [reindexRep]

lemma reindexRep_isSemisimple {G K : Type*} {V W : Type u} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (e : V ≃ₗ[K] W)
    (h : ρ.IsSemisimpleRepresentation) : (reindexRep ρ e).IsSemisimpleRepresentation := by
  let φ : ρ.Equiv (reindexRep ρ e) := reindexEquiv ρ e
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at h ⊢
  let em : ρ.asModule ≃ₗ[K[G]] (reindexRep ρ e).asModule :=
    { toLinearMap :=
        { toFun := fun v => (reindexRep ρ e).asModuleEquiv.symm (e (ρ.asModuleEquiv v))
          map_add' := fun x y => by simp
          map_smul' := fun r x => by
            induction r using MonoidAlgebra.induction_linear with
            | zero => simp
            | add a b ha hb =>
              simp only [RingHom.id_apply] at ha hb ⊢
              rw [add_smul, add_smul, map_add, map_add, map_add, ha, hb]
            | single g c =>
              apply (reindexRep ρ e).asModuleEquiv.injective
              simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply,
                Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
                LinearMap.smul_apply, map_smul]
              simp [reindexRep] }
      invFun := fun w => ρ.asModuleEquiv.symm (e.symm ((reindexRep ρ e).asModuleEquiv w))
      left_inv := fun x => by simp
      right_inv := fun w => by simp }
  exact IsSemisimpleModule.congr em.symm

noncomputable def asModuleEquivOfRepEquiv {G K V W : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} {σ : Representation K G W} (φ : ρ.Equiv σ) :
    ρ.asModule ≃ₗ[K[G]] σ.asModule :=
  { toFun := fun v => σ.asModuleEquiv.symm (φ (ρ.asModuleEquiv v))
    invFun := fun w => ρ.asModuleEquiv.symm (φ.symm (σ.asModuleEquiv w))
    left_inv := fun v => by simp
    right_inv := fun w => by simp
    map_add' := fun x y => by simp
    map_smul' := fun r x => by
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [RingHom.id_apply] at ha hb ⊢
        rw [add_smul, add_smul, map_add, map_add, map_add, ha, hb]
      | single g c =>
        apply σ.asModuleEquiv.injective
        have h := congr_arg (fun f => f (ρ.asModuleEquiv x)) (φ.isIntertwining' g)
        simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply,
          Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
          LinearMap.smul_apply, map_smul]
        exact congr_arg (c • ·) h }

noncomputable def repEquivOfAsModuleEquiv {G K V W : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} {σ : Representation K G W}
    (e : ρ.asModule ≃ₗ[K[G]] σ.asModule) : ρ.Equiv σ where
  toLinearEquiv := (ρ.asModuleEquiv.symm.trans (e.restrictScalars K)).trans σ.asModuleEquiv
  isIntertwining' g := by
    ext v
    have hsm := e.map_smul (MonoidAlgebra.single g (1 : K)) (ρ.asModuleEquiv.symm v)
    have hact := congr_arg σ.asModuleEquiv hsm
    have hv : MonoidAlgebra.single g (1 : K) • ρ.asModuleEquiv.symm v = ρ.asModuleEquiv.symm (ρ g v) :=
      ρ.asModuleEquiv.injective (by
        simp [Representation.asModuleEquiv_map_smul])
    rw [hv] at hact
    simp only [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
      one_smul] at hact
    exact hact

lemma char_prod_eq {G K V W : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K G V) (σ : Representation K G W) :
    (ρ.prod σ).character = ρ.character + σ.character := by
  ext g
  change LinearMap.trace K (V × W) ((ρ g).prodMap (σ g)) = LinearMap.trace K V (ρ g) + LinearMap.trace K W (σ g)
  exact LinearMap.trace_prodMap' (ρ g) (σ g)

lemma trace_asAlgebraHom_eq {G K V W : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K G V) (σ : Representation K G W)
    (hchar : ρ.character = σ.character) (a : K[G]) :
    LinearMap.trace K V (ρ.asAlgebraHom a) = LinearMap.trace K W (σ.asAlgebraHom a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g c =>
    have hg := congr_fun hchar g
    change LinearMap.trace K V (ρ g) = LinearMap.trace K W (σ g) at hg
    simp [Representation.asAlgebraHom_single, hg]

lemma isSemisimpleModule_of_finrank_fin {G : Type*} {K V : Type u} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) (h : ρ.IsSemisimpleRepresentation) :
    ∃ (n : ℕ) (σ : Representation K G (Fin n → K)),
      σ.IsSemisimpleRepresentation ∧ Nonempty (ρ.Equiv σ) := by
  let b := Module.finBasis K V
  exact ⟨Module.finrank K V, reindexRep ρ b.equivFun,
    reindexRep_isSemisimple ρ b.equivFun h, ⟨reindexEquiv ρ b.equivFun⟩⟩

lemma prod_isSemisimple {G K : Type*} {V W : Type u} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (σ : Representation K G W)
    (hρ : ρ.IsSemisimpleRepresentation) (hσ : σ.IsSemisimpleRepresentation) :
    (ρ.prod σ).IsSemisimpleRepresentation := by
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hρ hσ ⊢
  let em : (ρ.prod σ).asModule ≃ₗ[K[G]] (ρ.asModule × σ.asModule) :=
    { toFun := fun p =>
        (ρ.asModuleEquiv.symm ((ρ.prod σ).asModuleEquiv p).1,
         σ.asModuleEquiv.symm ((ρ.prod σ).asModuleEquiv p).2)
      invFun := fun p =>
        (ρ.prod σ).asModuleEquiv.symm (ρ.asModuleEquiv p.1, σ.asModuleEquiv p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by ext <;> simp
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by
        induction r using MonoidAlgebra.induction_linear with
        | zero => ext <;> simp
        | add a b ha hb =>
          simp only [RingHom.id_apply] at ha hb ⊢
          rw [add_smul, add_smul]
          apply Prod.ext
          · simp only [map_add, Prod.fst_add]
            exact congr_arg₂ (· + ·) (congr_arg Prod.fst ha) (congr_arg Prod.fst hb)
          · simp only [map_add, Prod.snd_add]
            exact congr_arg₂ (· + ·) (congr_arg Prod.snd ha) (congr_arg Prod.snd hb)
        | single g c =>
          apply Prod.ext
          · apply ρ.asModuleEquiv.injective
            simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply,
              Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
              LinearMap.smul_apply]
            change c • (ρ g ((ρ.prod σ).asModuleEquiv x).1) =
              ρ.asModuleEquiv (MonoidAlgebra.single g c • ρ.asModuleEquiv.symm ((ρ.prod σ).asModuleEquiv x).1)
            rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
              LinearMap.smul_apply, LinearEquiv.apply_symm_apply]
          · apply σ.asModuleEquiv.injective
            simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply,
              Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
              LinearMap.smul_apply]
            change c • (σ g ((ρ.prod σ).asModuleEquiv x).2) =
              σ.asModuleEquiv (MonoidAlgebra.single g c • σ.asModuleEquiv.symm ((ρ.prod σ).asModuleEquiv x).2)
            rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
              LinearMap.smul_apply, LinearEquiv.apply_symm_apply] }
  haveI : IsSemisimpleModule K[G] ρ.asModule := hρ
  haveI : IsSemisimpleModule K[G] σ.asModule := hσ
  haveI : IsSemisimpleModule K[G] (ρ.asModule × σ.asModule) := isSemisimpleModule_prod
  convert IsSemisimpleModule.congr em

lemma char_mem_of_rep {G : Type*} {K V : Type u} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) (hρ : ρ.IsSemisimpleRepresentation) :
    ρ.character ∈ fdSemisimpleChar G K := by
  obtain ⟨n, σ, hσ, ⟨φ⟩⟩ := isSemisimpleModule_of_finrank_fin ρ hρ
  exact ⟨n, σ, hσ, Representation.char_iso φ⟩

/-! ### 2. Core Jacobson-density theorem: equal character ⇒ isomorphic semisimple reps -/

lemma asModule_iso_of_trace_eq {G K : Type*} {V W : Type u} [Group G] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K G V) (σ : Representation K G W)
    (hρ : ρ.IsSemisimpleRepresentation) (hσ : σ.IsSemisimpleRepresentation)
    (hchar : ρ.character = σ.character) :
    Nonempty (ρ.asModule ≃ₗ[K[G]] σ.asModule) := by
  classical
  let R := K[G]
  haveI : IsSemisimpleModule R ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hρ
  haveI : IsSemisimpleModule R σ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp hσ
  let M := ρ.asModule × σ.asModule
  haveI : IsSemisimpleModule R M := isSemisimpleModule_prod
  haveI : Module.Finite K ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
  haveI : Module.Finite K σ.asModule := Module.Finite.equiv σ.asModuleEquiv.symm
  haveI : Module.Finite K M := inferInstance
  haveI : Module.Finite (Module.End R M) M := by
    let alg : K →+* Module.End R M :=
      { toFun := fun c =>
          { toFun := fun m => (ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv m.1),
                               σ.asModuleEquiv.symm (c • σ.asModuleEquiv m.2))
            map_add' := fun x y => by
              apply Prod.ext
              · change ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv (x.1 + y.1)) =
                  ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1) + ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv y.1)
                rw [map_add, smul_add, map_add]
              · change σ.asModuleEquiv.symm (c • σ.asModuleEquiv (x.2 + y.2)) =
                  σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2) + σ.asModuleEquiv.symm (c • σ.asModuleEquiv y.2)
                rw [map_add, smul_add, map_add]
            map_smul' := fun r x => by
              induction r using MonoidAlgebra.induction_linear with
              | zero => apply Prod.ext <;> simp
              | add a b ha hb =>
                simp only [RingHom.id_apply] at ha hb ⊢
                rw [add_smul, add_smul]
                have h1 := congr_arg Prod.fst ha
                have h2 := congr_arg Prod.fst hb
                have h3 := congr_arg Prod.snd ha
                have h4 := congr_arg Prod.snd hb
                apply Prod.ext
                · change ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv ((a • x).1 + (b • x).1)) =
                    (a • (ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1),
                          σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2))).1 +
                    (b • (ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1),
                          σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2))).1
                  rw [map_add, smul_add, map_add]
                  exact congr_arg₂ (· + ·) h1 h2
                · change σ.asModuleEquiv.symm (c • σ.asModuleEquiv ((a • x).2 + (b • x).2)) =
                    (a • (ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1),
                          σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2))).2 +
                    (b • (ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1),
                          σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2))).2
                  rw [map_add, smul_add, map_add]
                  exact congr_arg₂ (· + ·) h3 h4
              | single g d =>
                apply Prod.ext
                · apply ρ.asModuleEquiv.injective
                  have hs1 : ∀ z : ρ.asModule,
                      ρ.asModuleEquiv (MonoidAlgebra.single g d • z) = d • ρ g (ρ.asModuleEquiv z) :=
                    fun z => by
                      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
                        LinearMap.smul_apply]
                  change c • ρ.asModuleEquiv (MonoidAlgebra.single g d • x.1) =
                    ρ.asModuleEquiv (MonoidAlgebra.single g d • ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1))
                  rw [hs1, hs1, LinearEquiv.apply_symm_apply, map_smul, smul_comm]
                · apply σ.asModuleEquiv.injective
                  have hs2 : ∀ z : σ.asModule,
                      σ.asModuleEquiv (MonoidAlgebra.single g d • z) = d • σ g (σ.asModuleEquiv z) :=
                    fun z => by
                      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
                        LinearMap.smul_apply]
                  change c • σ.asModuleEquiv (MonoidAlgebra.single g d • x.2) =
                    σ.asModuleEquiv (MonoidAlgebra.single g d • σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2))
                  rw [hs2, hs2, LinearEquiv.apply_symm_apply, map_smul, smul_comm] }
        map_one' := by apply LinearMap.ext; intro x; apply Prod.ext <;> simp
        map_mul' := fun c d => by apply LinearMap.ext; intro x; apply Prod.ext <;> simp [mul_smul]
        map_zero' := by apply LinearMap.ext; intro x; apply Prod.ext <;> simp
        map_add' := fun c d => by
          apply LinearMap.ext; intro x; apply Prod.ext
          · change ρ.asModuleEquiv.symm ((c + d) • ρ.asModuleEquiv x.1) =
              ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1) + ρ.asModuleEquiv.symm (d • ρ.asModuleEquiv x.1)
            rw [add_smul, map_add]
          · change σ.asModuleEquiv.symm ((c + d) • σ.asModuleEquiv x.2) =
              σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2) + σ.asModuleEquiv.symm (d • σ.asModuleEquiv x.2)
            rw [add_smul, map_add] }
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := M)
    have hspan : ∀ m : M, m ∈ Submodule.span K (s : Set M) → m ∈ Submodule.span (Module.End R M) (s : Set M) := by
      intro m hm
      induction hm using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        have hsc : c • x = (alg c) • x := by
          apply Prod.ext
          · change ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1) = ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1); rfl
          · change σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2) = σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2); rfl
        rw [hsc]
        exact Submodule.smul_mem _ (alg c) hx
    refine Module.Finite.of_fg_top ⟨s, top_unique fun m _ => hspan m (by rw [hs]; trivial)⟩
  let iV : ρ.asModule →ₗ[R] M := LinearMap.inl R ρ.asModule σ.asModule
  let iW : σ.asModule →ₗ[R] M := LinearMap.inr R ρ.asModule σ.asModule
  let eV : Module.End R M := iV.comp (LinearMap.fst R ρ.asModule σ.asModule)
  let eW : Module.End R M := iW.comp (LinearMap.snd R ρ.asModule σ.asModule)
  let I := isotypicComponents R M
  let sComp (c : I) : Submodule R M := sSup {m ∈ I | m ≠ c.1}
  have hcompl : ∀ c : I, IsCompl c.1 (sComp c) := fun c => by
    constructor
    · have hdisj := sSupIndep_isotypicComponents R M c.2
      change Disjoint c.1 (sSup {m ∈ I | m ≠ c.1})
      rw [show {m ∈ I | m ≠ c.1} = I \ {c.1} by ext m; simp [and_comm]]
      exact hdisj
    · rw [codisjoint_iff, ← top_le_iff, ← sSup_isotypicComponents R M]
      refine sSup_le fun m hm => ?_
      by_cases hmc : m = c.1
      · subst hmc; exact le_sup_left
      · exact le_sup_of_le_right (le_sSup ⟨hm, hmc⟩)
  have hinv_c : ∀ c : I, c.1.IsFullyInvariant := fun c =>
    Submodule.IsFullyInvariant.of_mem_isotypicComponents c.2
  have hinv_s : ∀ c : I, (sComp c).IsFullyInvariant := fun c =>
    (fullyInvariantSubmodule R M).sSupClosed fun m hm =>
      Submodule.IsFullyInvariant.of_mem_isotypicComponents hm.1
  let Vc (c : I) : Submodule R ρ.asModule := c.1.comap iV
  let Wc (c : I) : Submodule R σ.asModule := c.1.comap iW
  let sVc (c : I) : Submodule R ρ.asModule := (sComp c).comap iV
  let sWc (c : I) : Submodule R σ.asModule := (sComp c).comap iW
  have hcomplV : ∀ c : I, IsCompl (Vc c) (sVc c) := fun c => by
    constructor
    · rw [Submodule.disjoint_def]
      intro v hv1 hv2
      have h0 : iV v = 0 := Submodule.disjoint_def.mp (hcompl c).disjoint (iV v) hv1 hv2
      exact congr_arg Prod.fst h0
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hmem : iV v ∈ c.1 ⊔ sComp c := by rw [(hcompl c).sup_eq_top]; trivial
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
      have h1 : x.1 ∈ Vc c := hinv_c c eV hx
      have h2 : y.1 ∈ sVc c := hinv_s c eV hy
      have hv_eq : x.1 + y.1 = v := congr_arg Prod.fst hxy
      exact Submodule.mem_sup.mpr ⟨x.1, h1, y.1, h2, hv_eq⟩
  have hcomplW : ∀ c : I, IsCompl (Wc c) (sWc c) := fun c => by
    constructor
    · rw [Submodule.disjoint_def]
      intro w hw1 hw2
      have h0 : iW w = 0 := Submodule.disjoint_def.mp (hcompl c).disjoint (iW w) hw1 hw2
      exact congr_arg Prod.snd h0
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      have hmem : iW w ∈ c.1 ⊔ sComp c := by rw [(hcompl c).sup_eq_top]; trivial
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
      have h1 : x.2 ∈ Wc c := hinv_c c eW hx
      have h2 : y.2 ∈ sWc c := hinv_s c eW hy
      have hw_eq : x.2 + y.2 = w := congr_arg Prod.snd hxy
      exact Submodule.mem_sup.mpr ⟨x.2, h1, y.2, h2, hw_eq⟩
  have hcomp_equiv : ∀ c : I, Nonempty (Vc c ≃ₗ[R] Wc c) := fun c => by
    let p_c : Module.End R M := c.1.subtype.comp (c.1.projectionOnto (sComp c) (hcompl c))
    have hp_comm : ∀ (φ : Module.End R M) (m : M), p_c (φ m) = φ (p_c m) := by
      intro φ m
      have hmem : m ∈ c.1 ⊔ sComp c := by rw [(hcompl c).sup_eq_top]; trivial
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hmem
      have hx' : φ x ∈ c.1 := hinv_c c φ hx
      have hy' : φ y ∈ sComp c := hinv_s c φ hy
      simp [p_c, map_add, Submodule.projectionOnto_apply_left (hcompl c) ⟨x, hx⟩,
        Submodule.projectionOnto_apply_right (hcompl c) ⟨y, hy⟩,
        Submodule.projectionOnto_apply_left (hcompl c) ⟨φ x, hx'⟩,
        Submodule.projectionOnto_apply_right (hcompl c) ⟨φ y, hy'⟩]
    let f_c : Module.End (Module.End R M) M :=
      { toFun := p_c
        map_add' := p_c.map_add
        map_smul' := fun φ m => hp_comm φ m }
    obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := M) f_c
    have ha_eq : ∀ m : M, a • m = p_c m := fun m => congr_arg (fun g : Module.End (Module.End R M) M => g m) ha
    have hV_proj : ∀ v : ρ.asModule, a • v = ((Vc c).projectionOnto (sVc c) (hcomplV c) v).1 := by
      intro v
      have hmem : v ∈ Vc c ⊔ sVc c := by rw [(hcomplV c).sup_eq_top]; trivial
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hmem
      have hp_fst : (p_c (iV (x + y))).1 = x := by
        have hxi : iV x ∈ c.1 := hx
        have hyi : iV y ∈ sComp c := hy
        have hsum_i : iV (x + y) = iV x + iV y := map_add iV x y
        rw [hsum_i, map_add]
        have h1 : p_c (iV x) = iV x := by
          change ((c.1.projectionOnto (sComp c) (hcompl c) (iV x)) : M) = iV x
          exact congr_arg Subtype.val (Submodule.projectionOnto_apply_left (hcompl c) ⟨iV x, hxi⟩)
        have h2 : p_c (iV y) = 0 := by
          change ((c.1.projectionOnto (sComp c) (hcompl c) (iV y)) : M) = 0
          exact congr_arg Subtype.val (Submodule.projectionOnto_apply_right (hcompl c) ⟨iV y, hyi⟩)
        rw [h1, h2, add_zero]; rfl
      have hax : (a • iV (x + y)).1 = a • (x + y) := rfl
      rw [ha_eq] at hax
      rw [← hax, hp_fst, map_add,
          Submodule.projectionOnto_apply_left (hcomplV c) ⟨x, hx⟩,
          Submodule.projectionOnto_apply_right (hcomplV c) ⟨y, hy⟩, add_zero]
    have hW_proj : ∀ w : σ.asModule, a • w = ((Wc c).projectionOnto (sWc c) (hcomplW c) w).1 := by
      intro w
      have hmem : w ∈ Wc c ⊔ sWc c := by rw [(hcomplW c).sup_eq_top]; trivial
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hmem
      have hp_snd : (p_c (iW (x + y))).2 = x := by
        have hxi : iW x ∈ c.1 := hx
        have hyi : iW y ∈ sComp c := hy
        have hsum_i : iW (x + y) = iW x + iW y := map_add iW x y
        rw [hsum_i, map_add]
        have h1 : p_c (iW x) = iW x := by
          change ((c.1.projectionOnto (sComp c) (hcompl c) (iW x)) : M) = iW x
          exact congr_arg Subtype.val (Submodule.projectionOnto_apply_left (hcompl c) ⟨iW x, hxi⟩)
        have h2 : p_c (iW y) = 0 := by
          change ((c.1.projectionOnto (sComp c) (hcompl c) (iW y)) : M) = 0
          exact congr_arg Subtype.val (Submodule.projectionOnto_apply_right (hcompl c) ⟨iW y, hyi⟩)
        rw [h1, h2, add_zero]; rfl
      have hax : (a • iW (x + y)).2 = a • (x + y) := rfl
      rw [ha_eq] at hax
      rw [← hax, hp_snd, map_add,
          Submodule.projectionOnto_apply_left (hcomplW c) ⟨x, hx⟩,
          Submodule.projectionOnto_apply_right (hcomplW c) ⟨y, hy⟩, add_zero]
    let pV_K : Submodule K V := (Vc c).restrictScalars K |>.map ρ.asModuleEquiv.toLinearMap
    let pW_K : Submodule K W := (Wc c).restrictScalars K |>.map σ.asModuleEquiv.toLinearMap
    have hprojV : LinearMap.IsProj pV_K (ρ.asAlgebraHom a) := by
      constructor
      · intro v
        refine ⟨((Vc c).projectionOnto (sVc c) (hcomplV c) (ρ.asModuleEquiv.symm v)).1,
          ((Vc c).projectionOnto (sVc c) (hcomplV c) (ρ.asModuleEquiv.symm v)).2, ?_⟩
        change ρ.asModuleEquiv _ = ρ.asModuleEquiv (a • ρ.asModuleEquiv.symm v)
        rw [hV_proj]
      · rintro _ ⟨x, hx, rfl⟩
        change ρ.asModuleEquiv (a • x) = ρ.asModuleEquiv x
        rw [hV_proj, Submodule.projectionOnto_apply_left (hcomplV c) ⟨x, hx⟩]
    have hprojW : LinearMap.IsProj pW_K (σ.asAlgebraHom a) := by
      constructor
      · intro w
        refine ⟨((Wc c).projectionOnto (sWc c) (hcomplW c) (σ.asModuleEquiv.symm w)).1,
          ((Wc c).projectionOnto (sWc c) (hcomplW c) (σ.asModuleEquiv.symm w)).2, ?_⟩
        change σ.asModuleEquiv _ = σ.asModuleEquiv (a • σ.asModuleEquiv.symm w)
        rw [hW_proj]
      · rintro _ ⟨x, hx, rfl⟩
        change σ.asModuleEquiv (a • x) = σ.asModuleEquiv x
        rw [hW_proj, Submodule.projectionOnto_apply_left (hcomplW c) ⟨x, hx⟩]
    have htr_eq : (Module.finrank K pV_K : K) = (Module.finrank K pW_K : K) := by
      rw [← hprojV.trace, ← hprojW.trace]
      exact trace_asAlgebraHom_eq ρ σ hchar a
    have hfr_eq : Module.finrank K pV_K = Module.finrank K pW_K := Nat.cast_injective htr_eq
    have hfrV : Module.finrank K pV_K = Module.finrank K (Vc c) :=
      (Submodule.equivMapOfInjective ρ.asModuleEquiv.toLinearMap ρ.asModuleEquiv.injective
        ((Vc c).restrictScalars K)).symm.finrank_eq
    have hfrW : Module.finrank K pW_K = Module.finrank K (Wc c) :=
      (Submodule.equivMapOfInjective σ.asModuleEquiv.toLinearMap σ.asModuleEquiv.injective
        ((Wc c).restrictScalars K)).symm.finrank_eq
    rw [hfrV, hfrW] at hfr_eq
    obtain ⟨S, hS_simple, hceq⟩ := c.2
    haveI : IsSimpleModule R S := hS_simple
    have hiso_c : IsIsotypicOfType R c.1 S := by
      rw [hceq]; exact IsIsotypicOfType.isotypicComponent R M S
    have hVc_iso : IsIsotypicOfType R (Vc c) S := by
      let f : Vc c →ₗ[R] c.1 :=
        { toFun := fun v => ⟨iV v.1, v.2⟩
          map_add' := fun x y => Subtype.ext (Prod.ext (by simp [iV]) (by simp [iV]))
          map_smul' := fun r x => Subtype.ext (Prod.ext (by simp [iV]) (by simp [iV])) }
      have hf : Function.Injective f := fun x y h => Subtype.ext (congr_arg (fun z => z.1.1) h)
      exact hiso_c.of_injective f hf
    have hWc_iso : IsIsotypicOfType R (Wc c) S := by
      let f : Wc c →ₗ[R] c.1 :=
        { toFun := fun w => ⟨iW w.1, w.2⟩
          map_add' := fun x y => Subtype.ext (Prod.ext (by simp [iW]) (by simp [iW]))
          map_smul' := fun r x => Subtype.ext (Prod.ext (by simp [iW]) (by simp [iW])) }
      have hf : Function.Injective f := fun x y h => Subtype.ext (congr_arg (fun z => z.1.2) h)
      exact hiso_c.of_injective f hf
    haveI : Module.Finite R (Vc c) := by
      haveI : Module.Finite K (Vc c) := Module.Finite.equiv
        (Submodule.equivMapOfInjective ρ.asModuleEquiv.toLinearMap ρ.asModuleEquiv.injective
          ((Vc c).restrictScalars K)).symm
      exact Module.Finite.of_restrictScalars_finite K R (Vc c)
    haveI : Module.Finite R (Wc c) := by
      haveI : Module.Finite K (Wc c) := Module.Finite.equiv
        (Submodule.equivMapOfInjective σ.asModuleEquiv.toLinearMap σ.asModuleEquiv.injective
          ((Wc c).restrictScalars K)).symm
      exact Module.Finite.of_restrictScalars_finite K R (Wc c)
    haveI : IsSemisimpleModule R (Vc c) :=
      IsSemisimpleModule.of_injective (Vc c).subtype (Vc c).subtype_injective
    haveI : IsSemisimpleModule R (Wc c) :=
      IsSemisimpleModule.of_injective (Wc c).subtype (Wc c).subtype_injective
    obtain ⟨m, ⟨eV_c⟩⟩ := hVc_iso.linearEquiv_fun
    obtain ⟨n, ⟨eW_c⟩⟩ := hWc_iso.linearEquiv_fun
    haveI : Module.Finite K S :=
      Module.Finite.of_injective (S.subtype.restrictScalars K) S.subtype_injective
    have hfrS_pos : 0 < Module.finrank K S := by
      haveI : Nontrivial S := IsSimpleModule.nontrivial R S
      exact Module.finrank_pos
    have hmn_mul : m * Module.finrank K S = n * Module.finrank K S := by
      have h1 : Module.finrank K (Vc c) = m * Module.finrank K S := by
        rw [(eV_c.restrictScalars K).finrank_eq, Module.finrank_pi_fintype,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h2 : Module.finrank K (Wc c) = n * Module.finrank K S := by
        rw [(eW_c.restrictScalars K).finrank_eq, Module.finrank_pi_fintype,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    have hmn : m = n := Nat.eq_of_mul_eq_mul_right hfrS_pos hmn_mul
    subst hmn
    exact ⟨eV_c.trans eW_c.symm⟩
  let ec (c : I) : Vc c ≃ₗ[R] Wc c := (hcomp_equiv c).some
  have hindV : iSupIndep Vc := fun c => by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    have hi1 : iV v ∈ c.1 := hv1
    have hi2 : iV v ∈ ⨆ (d : I) (_ : d ≠ c), d.1 := by
      have hle : (⨆ (d : I) (_ : d ≠ c), Vc d).map iV ≤ ⨆ (d : I) (_ : d ≠ c), d.1 := by
        rw [Submodule.map_iSup]
        refine iSup_le fun d => ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hd => ?_
        exact le_iSup₂_of_le d hd (Submodule.map_comap_le iV d.1)
      exact hle ⟨v, hv2, rfl⟩
    have hle2 : (⨆ (d : I) (_ : d ≠ c), d.1) ≤ sSup {m ∈ I | m ≠ c.1} :=
      iSup₂_le fun d hd => le_sSup ⟨d.2, fun heq => hd (Subtype.ext heq)⟩
    have hi2' : iV v ∈ sSup {m ∈ I | m ≠ c.1} := hle2 hi2
    have h0 : iV v = 0 := Submodule.disjoint_def.mp (sSupIndep_isotypicComponents R M c.2) (iV v) hi1 hi2'
    exact congr_arg Prod.fst h0
  have hindW : iSupIndep Wc := fun c => by
    rw [Submodule.disjoint_def]
    intro w hw1 hw2
    have hi1 : iW w ∈ c.1 := hw1
    have hi2 : iW w ∈ ⨆ (d : I) (_ : d ≠ c), d.1 := by
      have hle : (⨆ (d : I) (_ : d ≠ c), Wc d).map iW ≤ ⨆ (d : I) (_ : d ≠ c), d.1 := by
        rw [Submodule.map_iSup]
        refine iSup_le fun d => ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hd => ?_
        exact le_iSup₂_of_le d hd (Submodule.map_comap_le iW d.1)
      exact hle ⟨w, hw2, rfl⟩
    have hle2 : (⨆ (d : I) (_ : d ≠ c), d.1) ≤ sSup {m ∈ I | m ≠ c.1} :=
      iSup₂_le fun d hd => le_sSup ⟨d.2, fun heq => hd (Subtype.ext heq)⟩
    have hi2' : iW w ∈ sSup {m ∈ I | m ≠ c.1} := hle2 hi2
    have h0 : iW w = 0 := Submodule.disjoint_def.mp (sSupIndep_isotypicComponents R M c.2) (iW w) hi1 hi2'
    exact congr_arg Prod.snd h0
  have htopV : ⨆ c : I, Vc c = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hmem : iV v ∈ sSup I := by rw [sSup_isotypicComponents R M]; trivial
    rw [sSup_eq_iSup'] at hmem
    have hmap : ∀ x : M, x ∈ ⨆ c : I, c.1 → x.1 ∈ ⨆ c : I, Vc c := fun x hx => by
      induction hx using Submodule.iSup_induction' with
      | mem c y hy =>
        exact Submodule.mem_iSup_of_mem c (hinv_c c eV hy)
      | zero => exact Submodule.zero_mem _
      | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    exact hmap (iV v) hmem
  have htopW : ⨆ c : I, Wc c = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hmem : iW w ∈ sSup I := by rw [sSup_isotypicComponents R M]; trivial
    rw [sSup_eq_iSup'] at hmem
    have hmap : ∀ x : M, x ∈ ⨆ c : I, c.1 → x.2 ∈ ⨆ c : I, Wc c := fun x hx => by
      induction hx using Submodule.iSup_induction' with
      | mem c y hy =>
        exact Submodule.mem_iSup_of_mem c (hinv_c c eW hy)
      | zero => exact Submodule.zero_mem _
      | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    exact hmap (iW w) hmem
  have hintV : DirectSum.IsInternal Vc :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top Vc).mpr ⟨hindV, htopV⟩
  have hintW : DirectSum.IsInternal Wc :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top Wc).mpr ⟨hindW, htopW⟩
  let eV_ds : ρ.asModule ≃ₗ[R] ⨁ c : I, Vc c := (LinearEquiv.ofBijective (DirectSum.coeLinearMap Vc) hintV).symm
  let eW_ds : σ.asModule ≃ₗ[R] ⨁ c : I, Wc c := (LinearEquiv.ofBijective (DirectSum.coeLinearMap Wc) hintW).symm
  exact ⟨(eV_ds.trans (DFinsupp.mapRange.linearEquiv ec)).trans eW_ds.symm⟩

/-! ### 3. Parts 1–6 -/

lemma part1 (G K : Type*) [Group G] [Field K] [CharZero K] :
    (0 : G → K) ∈ fdSemisimpleChar G K ∧
    (1 : G → K) ∈ fdSemisimpleChar G K ∧
    (∀ f : G → K, charLE f f) ∧
    (∀ f g h : G → K, charLE f g → charLE g h → charLE f h) ∧
    (∀ f g : G → K, charLE f g → charLE g f → f = g) ∧
    (∀ f g h : G → K, charLE f g → charLE (f + h) (g + h)) ∧
    (∀ [Fintype G] (f g c : G → K), charLE f g → c ∈ fdSemisimpleChar G K →
      charLE (f * c) (g * c)) := by
  have h0 : (0 : G → K) ∈ fdSemisimpleChar G K := by
    refine ⟨0, Representation.trivial K G (Fin 0 → K), ?_, (char_fin_zero _).symm⟩
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    haveI : Subsingleton (Representation.trivial K G (Fin 0 → K)).asModule :=
      (Representation.trivial K G (Fin 0 → K)).asModuleEquiv.toEquiv.subsingleton
    rw [isSemisimpleModule_iff]
    exact ⟨fun N => ⟨⊤, by rw [Subsingleton.elim N ⊥]; exact isCompl_bot_top⟩⟩
  have h1 : (1 : G → K) ∈ fdSemisimpleChar G K := by
    refine ⟨1, Representation.trivial K G (Fin 1 → K), ?_, ?_⟩
    · rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
      haveI : IsSimpleModule K[G] (Representation.trivial K G (Fin 1 → K)).asModule := by
        have hnt : Nontrivial (Representation.trivial K G (Fin 1 → K)).asModule :=
          ⟨⟨(Representation.trivial K G (Fin 1 → K)).asModuleEquiv.symm 0,
            (Representation.trivial K G (Fin 1 → K)).asModuleEquiv.symm (fun _ => 1),
            fun h => zero_ne_one (congr_fun ((Representation.trivial K G (Fin 1 → K)).asModuleEquiv.symm.injective h) 0)⟩⟩
        have hbt : (⊥ : Submodule K[G] (Representation.trivial K G (Fin 1 → K)).asModule) ≠ ⊤ := fun h => by
          obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
          have hx : x = 0 := (Submodule.mem_bot K[G]).mp (h.symm ▸ (Submodule.mem_top : x ∈ ⊤))
          have hy : y = 0 := (Submodule.mem_bot K[G]).mp (h.symm ▸ (Submodule.mem_top : y ∈ ⊤))
          exact hxy (hx.trans hy.symm)
        rw [isSimpleModule_iff]
        refine { exists_pair_ne := ⟨⊥, ⊤, hbt⟩, eq_bot_or_eq_top := fun N => ?_ }
        have hfin : Module.finrank K (N.restrictScalars K) ≤ 1 := by
          have := Submodule.finrank_le (N.restrictScalars K)
          rwa [(Representation.trivial K G (Fin 1 → K)).asModuleEquiv.finrank_eq,
               Module.finrank_fin_fun] at this
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfin with hz | ho
        · left
          have hbot : N.restrictScalars K = ⊥ := Submodule.finrank_eq_zero.mp hz
          ext x; exact (SetLike.ext_iff.mp hbot x)
        · right
          have htop : N.restrictScalars K = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by
              rw [ho, (Representation.trivial K G (Fin 1 → K)).asModuleEquiv.finrank_eq,
                  Module.finrank_fin_fun])
          ext x; exact (SetLike.ext_iff.mp htop x)
      infer_instance
    · ext g; simp [Representation.character]
  refine ⟨h0, h1, fun f => ⟨0, h0, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rintro f g h ⟨h1, ⟨n₁, ρ₁, hs₁, rfl⟩, rfl⟩ ⟨h2, ⟨n₂, ρ₂, hs₂, rfl⟩, rfl⟩
    have hprod_mem : (ρ₁.prod ρ₂).character ∈ fdSemisimpleChar G K :=
      char_mem_of_rep (ρ₁.prod ρ₂) (prod_isSemisimple ρ₁ ρ₂ hs₁ hs₂)
    refine ⟨(ρ₁.prod ρ₂).character, hprod_mem, ?_⟩
    rw [char_prod_eq, add_assoc]
  · rintro f g ⟨h1, ⟨n₁, ρ₁, _, rfl⟩, rfl⟩ ⟨h2, ⟨n₂, ρ₂, _, rfl⟩, hfg⟩
    have h1eq := congr_fun hfg 1
    simp only [Pi.add_apply, Representation.char_one, Module.finrank_fin_fun] at h1eq
    have hsum0 : (n₁ : K) + (n₂ : K) = 0 := by linear_combination -h1eq
    have hnat0 : n₁ + n₂ = 0 := Nat.cast_eq_zero.mp (by push_cast; exact hsum0)
    have hn1 : n₁ = 0 := by omega
    subst hn1
    have hc0 : ρ₁.character = 0 := char_fin_zero ρ₁
    rw [hc0, add_zero]
  · rintro f g h ⟨k, hk, rfl⟩
    exact ⟨k, hk, by ext x; simp [add_right_comm]⟩
  · intro _ f g c ⟨k, ⟨n₁, ρ₁, _, hk⟩, hfg⟩ ⟨n₂, ρ₂, _, hc⟩
    subst hk; subst hc; subst hfg
    haveI : Invertible (Nat.card G : K) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have htprod_ss : (ρ₁.tprod ρ₂).IsSemisimpleRepresentation := inferInstance
    refine ⟨(ρ₁.tprod ρ₂).character, char_mem_of_rep _ htprod_ss, ?_⟩
    rw [Representation.char_tensor, add_mul]


private lemma equiv_prod_of_compl {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p q : Submodule R M) (h : IsCompl p q) : Nonempty (M ≃ₗ[R] ↥p × ↥q) :=
  ⟨(Submodule.prodEquivOfIsCompl p q h).symm⟩

private lemma hom_finrank_eq_mul {R K M N S : Type*} [Ring R] [Field K]
    [Algebra K R] [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower K R N]
    [AddCommGroup S] [Module R S] [Module K S] [IsScalarTower K R S]
    [Module.Finite K S] [Module.Finite K N]
    (hS_simple : IsSimpleModule R S)
    (c : Submodule R M) (hceq : c = isotypicComponent R M S)
    (iU : N →ₗ[R] M) (hiU : Function.Injective iU)
    (ku : ℕ) (eUc : ↥(c.comap iU) ≃ₗ[R] (Fin ku → S)) :
    Module.finrank K (S →ₗ[R] N) = ku * Module.finrank K (S →ₗ[R] S) := by
  have hd2 : Module.finrank K (S →ₗ[R] N) = Module.finrank K (S →ₗ[R] ↥(c.comap iU)) := by
    let eComp : (S →ₗ[R] N) ≃ₗ[K] (S →ₗ[R] ↥(c.comap iU)) :=
      { toFun := fun f =>
          { toFun := fun s => ⟨f s, by
              by_cases hf0 : f = 0
              · simp [hf0]
              · have hker : LinearMap.ker f = ⊥ :=
                  (hS_simple.eq_bot_or_eq_top (LinearMap.ker f)).resolve_right fun htop =>
                    hf0 (LinearMap.ker_eq_top.mp htop)
                have hfinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
                let g : S →ₗ[R] M := iU.comp f
                have hginj : Function.Injective g := hiU.comp hfinj
                have hle : isotypicComponent R M S ≤ c := by rw [hceq]
                have hmem : g.range ≤ isotypicComponent R M S :=
                  le_sSup ⟨(LinearEquiv.ofInjective g hginj).symm⟩
                exact hle (hmem ⟨s, rfl⟩)⟩
            map_add' := fun x y => Subtype.ext (map_add f x y)
            map_smul' := fun r x => Subtype.ext (map_smul f r x) }
        invFun := fun g =>
          { toFun := fun s => (g s).1
            map_add' := fun x y => congr_arg Subtype.val (map_add g x y)
            map_smul' := fun r x => congr_arg Subtype.val (map_smul g r x) }
        left_inv := fun _ => LinearMap.ext fun _ => rfl
        right_inv := fun _ => LinearMap.ext fun _ => Subtype.ext rfl
        map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext rfl }
    exact eComp.finrank_eq
  have hd3 : Module.finrank K (S →ₗ[R] ↥(c.comap iU)) = Module.finrank K (Fin ku → (S →ₗ[R] S)) := by
    let eFin : (S →ₗ[R] ↥(c.comap iU)) ≃ₗ[K] (Fin ku → (S →ₗ[R] S)) :=
      { toFun := fun f j =>
          { toFun := fun s => eUc (f s) j
            map_add' := fun x y => by rw [map_add, map_add]; rfl
            map_smul' := fun r x => by rw [map_smul, map_smul]; rfl }
        invFun := fun g =>
          { toFun := fun s => eUc.symm (fun j => g j s)
            map_add' := fun x y => by
              rw [show (fun j => g j (x + y)) = (fun j => g j x) + (fun j => g j y) by
                funext j; exact map_add (g j) x y, map_add]
            map_smul' := fun r x => by
              change eUc.symm (fun j => g j (r • x)) = r • eUc.symm (fun j => g j x)
              rw [show (fun j => g j (r • x)) = r • (fun j => g j x) by
                funext j; exact map_smul (g j) r x]
              exact map_smul eUc.symm r _ }
        left_inv := fun f => LinearMap.ext fun s => eUc.symm_apply_apply (f s)
        right_inv := fun g => by
          funext j; apply LinearMap.ext; intro s
          change eUc (eUc.symm (fun k => g k s)) j = g j s
          rw [eUc.apply_symm_apply]
        map_add' := fun f1 f2 => by
          funext j; apply LinearMap.ext; intro s
          change eUc (f1 s + f2 s) j = eUc (f1 s) j + eUc (f2 s) j
          rw [map_add]; rfl
        map_smul' := fun t f => by
          funext j; apply LinearMap.ext; intro s
          change eUc (t • f s) j = t • eUc (f s) j
          rw [← algebraMap_smul R t (f s), map_smul, algebraMap_smul R t]; rfl }
    exact eFin.finrank_eq
  rw [hd2, hd3, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]


private lemma prod_rep_of_asModule_equiv {G K : Type*} [Group G] [Field K]
    (n₁ n₂ m : ℕ) (ρ₁ : Representation K G (Fin n₁ → K))
    (ρ₂ : Representation K G (Fin n₂ → K)) (σ : Representation K G (Fin m → K))
    (e : ρ₂.asModule ≃ₗ[K[G]] ρ₁.asModule × σ.asModule) :
    Nonempty (ρ₂.Equiv (ρ₁.prod σ)) := by
  let em : (ρ₁.asModule × σ.asModule) ≃ₗ[K[G]] (ρ₁.prod σ).asModule :=
    { toFun := fun p => (ρ₁.prod σ).asModuleEquiv.symm (ρ₁.asModuleEquiv p.1, σ.asModuleEquiv p.2)
      invFun := fun p => (ρ₁.asModuleEquiv.symm ((ρ₁.prod σ).asModuleEquiv p).1,
                          σ.asModuleEquiv.symm ((ρ₁.prod σ).asModuleEquiv p).2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by simp
      map_add' := fun x y => by
        apply (ρ₁.prod σ).asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
        exact Prod.ext (map_add ρ₁.asModuleEquiv x.1 y.1) (map_add σ.asModuleEquiv x.2 y.2)
      map_smul' := fun r x => by
        induction r using MonoidAlgebra.induction_linear with
        | zero =>
          apply (ρ₁.prod σ).asModuleEquiv.injective; simp
        | add a b ha hb =>
          apply (ρ₁.prod σ).asModuleEquiv.injective
          simp only [RingHom.id_apply] at ha hb ⊢
          rw [add_smul, add_smul, map_add, LinearEquiv.apply_symm_apply, ← ha, ← hb]
          simp only [LinearEquiv.apply_symm_apply]
          exact Prod.ext (map_add ρ₁.asModuleEquiv (a • x).1 (b • x).1)
            (map_add σ.asModuleEquiv (a • x).2 (b • x).2)
        | single g c =>
          apply (ρ₁.prod σ).asModuleEquiv.injective
          simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply]
          rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
            LinearMap.smul_apply, LinearEquiv.apply_symm_apply]
          apply Prod.ext
          · change ρ₁.asModuleEquiv (MonoidAlgebra.single g c • x.1) = c • ρ₁ g (ρ₁.asModuleEquiv x.1)
            rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, LinearMap.smul_apply]
          · change σ.asModuleEquiv (MonoidAlgebra.single g c • x.2) = c • σ g (σ.asModuleEquiv x.2)
            rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, LinearMap.smul_apply] }
  exact ⟨repEquivOfAsModuleEquiv (e.trans em)⟩

private lemma fin_rep_of_ss_module {G K Smod : Type*} [Group G] [Field K]
    [AddCommGroup Smod] [Module K[G] Smod] [Module K Smod] [IsScalarTower K K[G] Smod]
    [Module.Finite K Smod] [IsSemisimpleModule K[G] Smod] :
    ∃ (m : ℕ) (σ : Representation K G (Fin m → K)),
      σ.IsSemisimpleRepresentation ∧ Nonempty (Smod ≃ₗ[K[G]] σ.asModule) := by
  let b := Module.finBasis K Smod
  let m := Module.finrank K Smod
  let eK : Smod ≃ₗ[K] (Fin m → K) := b.equivFun
  let σ : Representation K G (Fin m → K) :=
    { toFun := fun g =>
        { toFun := fun v => eK (MonoidAlgebra.single g (1 : K) • eK.symm v)
          map_add' := fun x y => by simp [map_add, smul_add]
          map_smul' := fun c x => by
            change eK (MonoidAlgebra.single g (1 : K) • eK.symm (c • x)) =
              c • eK (MonoidAlgebra.single g (1 : K) • eK.symm x)
            rw [map_smul eK.symm c x, ← algebraMap_smul K[G] c (eK.symm x), smul_smul,
              ← Algebra.commutes, ← smul_smul, algebraMap_smul K[G] c _, map_smul eK] }
      map_one' := by
        apply LinearMap.ext; intro v
        change eK (MonoidAlgebra.single (1 : G) (1 : K) • eK.symm v) = v
        have hone : MonoidAlgebra.single (1 : G) (1 : K) = (1 : K[G]) := rfl
        rw [hone, one_smul, LinearEquiv.apply_symm_apply]
      map_mul' := fun g h => by
        apply LinearMap.ext; intro v
        change eK (MonoidAlgebra.single (g * h) (1 : K) • eK.symm v) =
          eK (MonoidAlgebra.single g (1 : K) • eK.symm (eK (MonoidAlgebra.single h (1 : K) • eK.symm v)))
        rw [LinearEquiv.symm_apply_apply, smul_smul, MonoidAlgebra.single_mul_single, one_mul] }
  let eMod : Smod ≃ₗ[K[G]] σ.asModule :=
    { toFun := fun p => σ.asModuleEquiv.symm (eK p)
      invFun := fun x => eK.symm (σ.asModuleEquiv x)
      left_inv := fun p => by simp
      right_inv := fun x => by simp
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          simp only [RingHom.id_apply] at ha hb ⊢
          rw [add_smul, add_smul, map_add, map_add, ha, hb]
        | single g c =>
          apply σ.asModuleEquiv.injective
          simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply,
            Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
            LinearMap.smul_apply]
          change eK (MonoidAlgebra.single g c • x) =
            c • eK (MonoidAlgebra.single g (1 : K) • eK.symm (eK x))
          rw [LinearEquiv.symm_apply_apply, ← map_smul eK, ← algebraMap_smul K[G] c _,
            smul_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            MonoidAlgebra.smul_single, smul_eq_mul, mul_one] }
  have hσ_ss : σ.IsSemisimpleRepresentation := by
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule,
      isSemisimpleModule_iff]
    refine ⟨fun N => ?_⟩
    let NS : Submodule K[G] Smod :=
      { carrier := {x | eMod x ∈ N}
        zero_mem' := by change eMod 0 ∈ N; rw [map_zero]; exact N.zero_mem
        add_mem' := fun {a b} hx hy => by change eMod (a + b) ∈ N; rw [map_add]; exact N.add_mem hx hy
        smul_mem' := fun r x hx => by change eMod (r • x) ∈ N; rw [map_smul]; exact N.smul_mem r hx }
    have hclSmod : ComplementedLattice (Submodule K[G] Smod) :=
      (isSemisimpleModule_iff K[G] Smod).mp (inferInstance : IsSemisimpleModule K[G] Smod)
    obtain ⟨MS, hMS⟩ := hclSmod.exists_isCompl NS
    let M' : Submodule K[G] σ.asModule :=
      { carrier := {y | eMod.symm y ∈ MS}
        zero_mem' := by change eMod.symm 0 ∈ MS; rw [map_zero]; exact MS.zero_mem
        add_mem' := fun {a b} hx hy => by change eMod.symm (a + b) ∈ MS; rw [map_add]; exact MS.add_mem hx hy
        smul_mem' := fun r x hx => by change eMod.symm (r • x) ∈ MS; rw [map_smul]; exact MS.smul_mem r hx }
    refine ⟨M', ?_, ?_⟩
    · rw [disjoint_iff]; ext y; constructor
      · rintro ⟨hyN, hyM⟩
        have h0 : eMod.symm y = 0 := Submodule.disjoint_def.mp hMS.disjoint _
          (by change eMod (eMod.symm y) ∈ N; rw [LinearEquiv.apply_symm_apply]; exact hyN) hyM
        have := congr_arg eMod h0
        rwa [LinearEquiv.apply_symm_apply, map_zero] at this
      · rintro rfl; exact ⟨N.zero_mem, M'.zero_mem⟩
    · rw [codisjoint_iff]; ext y; constructor
      · intro _; trivial
      · intro _
        have hmem : eMod.symm y ∈ NS ⊔ MS := by rw [hMS.sup_eq_top]; trivial
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
        refine Submodule.mem_sup.mpr ⟨eMod a, ha, eMod b,
          by change eMod.symm (eMod b) ∈ MS; rw [LinearEquiv.symm_apply_apply]; exact hb, ?_⟩
        have := congr_arg eMod hab
        rwa [map_add, LinearEquiv.apply_symm_apply] at this
  exact ⟨m, σ, hσ_ss, ⟨eMod⟩⟩

private lemma sub_to_qMod_surj (G K : Type*) [Group G] [Field K]
    (n₁ n₂ : ℕ) (ρ₁ : Representation K G (Fin n₁ → K)) (ρ₂ : Representation K G (Fin n₂ → K))
    (hsub : IsSubquotient ρ₁ ρ₂) :
    ∃ (uSub : Submodule K[G] ρ₂.asModule) (qMod : ↥uSub →ₗ[K[G]] ρ₁.asModule),
      Function.Surjective qMod := by
  obtain ⟨U, q, hq⟩ := hsub
  let uSub : Submodule K[G] ρ₂.asModule :=
    Subrepresentation.subrepresentationSubmoduleOrderIso U
  let qMod : uSub →ₗ[K[G]] ρ₁.asModule :=
    { toFun := fun x => ρ₁.asModuleEquiv.symm (q ⟨ρ₂.asModuleEquiv x.1, x.2⟩)
      map_add' := fun x y => by
        apply ρ₁.asModuleEquiv.injective
        rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
        have hadd : (⟨ρ₂.asModuleEquiv (x + y).1, (x + y).2⟩ : U.toSubmodule) =
            ⟨ρ₂.asModuleEquiv x.1, x.2⟩ + ⟨ρ₂.asModuleEquiv y.1, y.2⟩ := by
          apply Subtype.ext; exact map_add ρ₂.asModuleEquiv x.1 y.1
        rw [hadd, map_add]
      map_smul' := fun r x => by
        induction r using MonoidAlgebra.induction_linear with
        | zero =>
          apply ρ₁.asModuleEquiv.injective
          simp only [zero_smul, LinearEquiv.apply_symm_apply, map_zero]
          have hz : (⟨ρ₂.asModuleEquiv (0 : uSub).1, (0 : uSub).2⟩ : U.toSubmodule) = 0 := by
            apply Subtype.ext; exact map_zero ρ₂.asModuleEquiv
          rw [hz, map_zero]
        | add a b ha hb =>
          simp only [RingHom.id_apply] at ha hb ⊢
          rw [add_smul, add_smul]
          apply ρ₁.asModuleEquiv.injective
          have h1 : q ⟨ρ₂.asModuleEquiv (a • x).1, (a • x).2⟩ =
              ρ₁.asModuleEquiv (a • ρ₁.asModuleEquiv.symm (q ⟨ρ₂.asModuleEquiv x.1, x.2⟩)) := by
            have := congr_arg ρ₁.asModuleEquiv ha; rwa [LinearEquiv.apply_symm_apply] at this
          have h2 : q ⟨ρ₂.asModuleEquiv (b • x).1, (b • x).2⟩ =
              ρ₁.asModuleEquiv (b • ρ₁.asModuleEquiv.symm (q ⟨ρ₂.asModuleEquiv x.1, x.2⟩)) := by
            have := congr_arg ρ₁.asModuleEquiv hb; rwa [LinearEquiv.apply_symm_apply] at this
          rw [LinearEquiv.apply_symm_apply, map_add, ← h1, ← h2]
          have hadd : (⟨ρ₂.asModuleEquiv (a • x + b • x).1, (a • x + b • x).2⟩ : U.toSubmodule) =
              ⟨ρ₂.asModuleEquiv (a • x).1, (a • x).2⟩ + ⟨ρ₂.asModuleEquiv (b • x).1, (b • x).2⟩ := by
            apply Subtype.ext; exact map_add ρ₂.asModuleEquiv (a • x).1 (b • x).1
          rw [hadd, map_add]
        | single g c =>
          apply ρ₁.asModuleEquiv.injective
          simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply]
          have hq_int : q ((U.toRepresentation g) ⟨ρ₂.asModuleEquiv x.1, x.2⟩) =
              (ρ₁ g) (q ⟨ρ₂.asModuleEquiv x.1, x.2⟩) :=
            congr_arg (fun f => f ⟨ρ₂.asModuleEquiv x.1, x.2⟩) (q.isIntertwining' g)
          have hs1 : ρ₁.asModuleEquiv (MonoidAlgebra.single g c • ρ₁.asModuleEquiv.symm (q ⟨ρ₂.asModuleEquiv x.1, x.2⟩)) =
              c • (ρ₁ g) (q ⟨ρ₂.asModuleEquiv x.1, x.2⟩) := by
            rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
              LinearMap.smul_apply, LinearEquiv.apply_symm_apply]
          rw [hs1, ← hq_int]
          have hs2 : ρ₂.asModuleEquiv (MonoidAlgebra.single g c • x.1) = c • (ρ₂ g) (ρ₂.asModuleEquiv x.1) := by
            rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
              LinearMap.smul_apply]
          have heq : (⟨ρ₂.asModuleEquiv (MonoidAlgebra.single g c • x).1, (MonoidAlgebra.single g c • x).2⟩ : U.toSubmodule) =
              c • (U.toRepresentation g) ⟨ρ₂.asModuleEquiv x.1, x.2⟩ := by
            apply Subtype.ext; exact hs2
          rw [heq, map_smul] }
  refine ⟨uSub, qMod, fun y => ?_⟩
  obtain ⟨u, hu⟩ := hq (ρ₁.asModuleEquiv y)
  exact ⟨⟨ρ₂.asModuleEquiv.symm u.1, u.2⟩, by
    apply ρ₁.asModuleEquiv.injective; simpa [qMod] using hu⟩

private lemma sub_to_prod_rep (G K : Type*) [Group G] [Field K] [CharZero K]
    (n₁ n₂ : ℕ) (ρ₁ : Representation K G (Fin n₁ → K)) (ρ₂ : Representation K G (Fin n₂ → K))
    (hρ₁ : ρ₁.IsSemisimpleRepresentation) (hρ₂ : ρ₂.IsSemisimpleRepresentation)
    (hsub : IsSubquotient ρ₁ ρ₂) :
    ∃ (m : ℕ) (σ : Representation K G (Fin m → K)),
      σ.IsSemisimpleRepresentation ∧ Nonempty (ρ₂.Equiv (ρ₁.prod σ)) := by
  haveI : IsSemisimpleModule K[G] ρ₂.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ₂).mp hρ₂
  haveI : IsSemisimpleModule K[G] ρ₁.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ₁).mp hρ₁
  obtain ⟨uSub, qMod, hq_surj⟩ := sub_to_qMod_surj G K n₁ n₂ ρ₁ ρ₂ hsub
  obtain ⟨U', hU'⟩ := exists_isCompl uSub
  haveI : IsSemisimpleModule K[G] uSub :=
    IsSemisimpleModule.of_injective uSub.subtype uSub.subtype_injective
  haveI : ComplementedLattice (Submodule K[G] uSub) := (isSemisimpleModule_iff K[G] uSub).mp inferInstance
  obtain ⟨K', hK'⟩ := exists_isCompl (LinearMap.ker qMod)
  have heK'_pkg : Nonempty (↥K' ≃ₗ[K[G]] ρ₁.asModule) := ⟨LinearEquiv.ofBijective (qMod.comp K'.subtype) ⟨by
    intro x y hxy
    have hd : x.1 + (-1 : K[G]) • y.1 ∈ LinearMap.ker qMod := by
      change qMod (x.1 + (-1 : K[G]) • y.1) = 0
      rw [map_add, map_smul, neg_one_smul, show qMod x.1 = qMod y.1 from hxy, add_neg_cancel]
    have hmemK : x.1 + (-1 : K[G]) • y.1 ∈ K' := K'.add_mem x.2 (K'.smul_mem _ y.2)
    have h0 : x.1 + (-1 : K[G]) • y.1 = 0 := Submodule.disjoint_def.mp hK'.symm.disjoint _ hmemK hd
    have hneg : (-1 : K[G]) • y.1 = -y.1 := neg_one_smul K[G] y.1
    rw [hneg] at h0
    exact Subtype.ext (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h0)), by
    intro y
    obtain ⟨u, rfl⟩ := hq_surj y
    have hmem : u ∈ LinearMap.ker qMod ⊔ K' := by rw [hK'.sup_eq_top]; trivial
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp hmem
    exact ⟨⟨w, hw⟩, by simp [map_add, show qMod k = 0 from hk]⟩⟩⟩
  let K0 : Submodule K[G] ρ₂.asModule := (LinearMap.ker qMod).map uSub.subtype
  have heK0_pkg : Nonempty (↥(LinearMap.ker qMod) ≃ₗ[K[G]] ↥K0) :=
    ⟨Submodule.equivMapOfInjective uSub.subtype uSub.subtype_injective (LinearMap.ker qMod)⟩
  have heU_raw_pkg : Nonempty (↥uSub ≃ₗ[K[G]] ↥(LinearMap.ker qMod) × ↥K') :=
    ⟨(LinearEquiv.ofBijective
      ({ toFun := fun p : ↥(LinearMap.ker qMod) × ↥K' => p.1.1 + p.2.1
         map_add' := fun x y => by
           change (x.1.1 + y.1.1) + (x.2.1 + y.2.1) = (x.1.1 + x.2.1) + (y.1.1 + y.2.1); abel
         map_smul' := fun r x => by
           change r • x.1.1 + r • x.2.1 = r • (x.1.1 + x.2.1); rw [smul_add] } :
         ↥(LinearMap.ker qMod) × ↥K' →ₗ[K[G]] ↥uSub)
      ⟨fun x y hxy => by
          have hd : x.1.1 + (-1 : K[G]) • y.1.1 = y.2.1 + (-1 : K[G]) • x.2.1 := by
            have hx : x.1.1 + x.2.1 = y.1.1 + y.2.1 := hxy
            rw [neg_one_smul K[G] y.1.1, neg_one_smul K[G] x.2.1]
            have h1 := congr_arg (· + (-y.1.1 - x.2.1)) hx
            abel_nf at h1 ⊢
            exact h1
          have hmem1 : x.1.1 + (-1 : K[G]) • y.1.1 ∈ LinearMap.ker qMod :=
            (LinearMap.ker qMod).add_mem x.1.2 ((LinearMap.ker qMod).smul_mem _ y.1.2)
          have hmem2 : x.1.1 + (-1 : K[G]) • y.1.1 ∈ K' := by
            rw [hd]; exact K'.add_mem y.2.2 (K'.smul_mem _ x.2.2)
          have h0 : x.1.1 + (-1 : K[G]) • y.1.1 = 0 :=
            Submodule.disjoint_def.mp hK'.disjoint _ hmem1 hmem2
          have hneg1 : (-1 : K[G]) • y.1.1 = -y.1.1 := neg_one_smul K[G] y.1.1
          have hx1 : x.1.1 = y.1.1 := eq_of_sub_eq_zero (by rw [sub_eq_add_neg, ← hneg1]; exact h0)
          have h0' : y.2.1 + (-1 : K[G]) • x.2.1 = 0 := hd.symm.trans h0
          have hneg2 : (-1 : K[G]) • x.2.1 = -x.2.1 := neg_one_smul K[G] x.2.1
          have hx2 : y.2.1 = x.2.1 := eq_of_sub_eq_zero (by rw [sub_eq_add_neg, ← hneg2]; exact h0')
          exact Prod.ext (Subtype.ext hx1) (Subtype.ext hx2.symm),
       fun u => by
          have hmem : u ∈ LinearMap.ker qMod ⊔ K' := by rw [hK'.sup_eq_top]; trivial
          obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩⟩).symm⟩
  obtain ⟨eTot_raw⟩ := equiv_prod_of_compl uSub U' hU'
  obtain ⟨eK'1⟩ := heK'_pkg
  obtain ⟨eK01⟩ := heK0_pkg
  obtain ⟨eU_raw⟩ := heU_raw_pkg
  let Smod := ↥K0 × ↥U'
  haveI : IsSemisimpleModule K[G] ↥K0 := IsSemisimpleModule.of_injective K0.subtype K0.subtype_injective
  haveI : IsSemisimpleModule K[G] ↥U' := IsSemisimpleModule.of_injective U'.subtype U'.subtype_injective
  haveI : IsSemisimpleModule K[G] Smod := isSemisimpleModule_prod
  haveI : Module.Finite K ρ₂.asModule := Module.Finite.equiv ρ₂.asModuleEquiv.symm
  haveI : Module.Finite K ↥K0 := Module.Finite.of_injective (K0.subtype.restrictScalars K) K0.subtype_injective
  haveI : Module.Finite K ↥U' := Module.Finite.of_injective (U'.subtype.restrictScalars K) U'.subtype_injective
  haveI : Module.Finite K Smod := inferInstance
  obtain ⟨m', σ', hσ'_ss, ⟨eSmod_σ'⟩⟩ := fin_rep_of_ss_module (G := G) (K := K) (Smod := Smod)
  let eU : uSub ≃ₗ[K[G]] ρ₁.asModule × ↥K0 :=
    { toFun := fun u => (eK'1 (eU_raw u).2, eK01 (eU_raw u).1)
      invFun := fun p => eU_raw.symm (eK01.symm p.2, eK'1.symm p.1)
      left_inv := fun u => by
        change eU_raw.symm (eK01.symm (eK01 (eU_raw u).1), eK'1.symm (eK'1 (eU_raw u).2)) = u
        simp only [LinearEquiv.symm_apply_apply, Prod.mk.eta]
      right_inv := fun p => Prod.ext
        (by change eK'1 (eU_raw (eU_raw.symm (eK01.symm p.2, eK'1.symm p.1))).2 = p.1; simp only [LinearEquiv.apply_symm_apply])
        (by change eK01 (eU_raw (eU_raw.symm (eK01.symm p.2, eK'1.symm p.1))).1 = p.2; simp only [LinearEquiv.apply_symm_apply])
      map_add' := fun x y => Prod.ext
        (by change eK'1 (eU_raw (x + y)).2 = eK'1 (eU_raw x).2 + eK'1 (eU_raw y).2; rw [map_add eU_raw, Prod.snd_add, map_add])
        (by change eK01 (eU_raw (x + y)).1 = eK01 (eU_raw x).1 + eK01 (eU_raw y).1; rw [map_add eU_raw, Prod.fst_add, map_add])
      map_smul' := fun r x => Prod.ext
        (by change eK'1 (eU_raw (r • x)).2 = r • eK'1 (eU_raw x).2; rw [map_smul eU_raw, Prod.smul_snd, map_smul])
        (by change eK01 (eU_raw (r • x)).1 = r • eK01 (eU_raw x).1; rw [map_smul eU_raw, Prod.smul_fst, map_smul]) }
  let eTot : ρ₂.asModule ≃ₗ[K[G]] ρ₁.asModule × σ'.asModule :=
    { toFun := fun w => ((eU (eTot_raw w).1).1, eSmod_σ' ((eU (eTot_raw w).1).2, (eTot_raw w).2))
      invFun := fun p => eTot_raw.symm (eU.symm (p.1, (eSmod_σ'.symm p.2).1), (eSmod_σ'.symm p.2).2)
      left_inv := fun w => by
        change eTot_raw.symm (eU.symm ((eU (eTot_raw w).1).1,
          (eSmod_σ'.symm (eSmod_σ' ((eU (eTot_raw w).1).2, (eTot_raw w).2))).1),
          (eSmod_σ'.symm (eSmod_σ' ((eU (eTot_raw w).1).2, (eTot_raw w).2))).2) = w
        simp only [LinearEquiv.symm_apply_apply, Prod.mk.eta]
      right_inv := fun p => Prod.ext
        (by change (eU (eTot_raw (eTot_raw.symm (eU.symm (p.1, (eSmod_σ'.symm p.2).1), (eSmod_σ'.symm p.2).2))).1).1 = p.1; simp only [LinearEquiv.apply_symm_apply])
        (by change eSmod_σ' ((eU (eTot_raw (eTot_raw.symm (eU.symm (p.1, (eSmod_σ'.symm p.2).1), (eSmod_σ'.symm p.2).2))).1).2,
              (eTot_raw (eTot_raw.symm (eU.symm (p.1, (eSmod_σ'.symm p.2).1), (eSmod_σ'.symm p.2).2))).2) = p.2
            simp only [LinearEquiv.apply_symm_apply, Prod.mk.eta])
      map_add' := fun x y => Prod.ext
        (by simp [map_add])
        (by
          simp only [map_add, Prod.fst_add, Prod.snd_add]
          exact map_add eSmod_σ' ((eU (eTot_raw x).1).2, (eTot_raw x).2) ((eU (eTot_raw y).1).2, (eTot_raw y).2))
      map_smul' := fun r x => Prod.ext
        (by simp [map_smul])
        (by
          simp only [RingHom.id_apply, map_smul, Prod.smul_fst, Prod.smul_snd]
          exact map_smul eSmod_σ' r ((eU (eTot_raw x).1).2, (eTot_raw x).2)) }
  exact ⟨m', σ', hσ'_ss, prod_rep_of_asModule_equiv n₁ n₂ m' ρ₁ ρ₂ σ' eTot⟩

lemma part2_and_3 (G K : Type*) [Group G] [Field K] [CharZero K]
    (n₁ n₂ : ℕ) (ρ₁ : Representation K G (Fin n₁ → K)) (ρ₂ : Representation K G (Fin n₂ → K))
    (hρ₁ : ρ₁.IsSemisimpleRepresentation) (hρ₂ : ρ₂.IsSemisimpleRepresentation) :
    ((IsSubquotient ρ₁ ρ₂ ↔ charLE ρ₁.character ρ₂.character) ∧
      (IsSubquotient ρ₁ ρ₂ ↔
        ∃ (m : ℕ) (σ : Representation K G (Fin m → K)),
          σ.IsSemisimpleRepresentation ∧ Nonempty (ρ₂.Equiv (ρ₁.prod σ)))) ∧
    (ρ₁.character = ρ₂.character ↔ Nonempty (ρ₁.Equiv ρ₂)) := by
  have hchar_iff : ρ₁.character = ρ₂.character ↔ Nonempty (ρ₁.Equiv ρ₂) :=
    ⟨fun hc => let ⟨e⟩ := asModule_iso_of_trace_eq ρ₁ ρ₂ hρ₁ hρ₂ hc; ⟨repEquivOfAsModuleEquiv e⟩,
     fun ⟨φ⟩ => Representation.char_iso φ⟩
  have hsub_prod : IsSubquotient ρ₁ ρ₂ ↔
      ∃ (m : ℕ) (σ : Representation K G (Fin m → K)),
        σ.IsSemisimpleRepresentation ∧ Nonempty (ρ₂.Equiv (ρ₁.prod σ)) := by
    constructor
    · exact sub_to_prod_rep G K n₁ n₂ ρ₁ ρ₂ hρ₁ hρ₂
    · rintro ⟨m, σ, _, ⟨φ⟩⟩
      let q : (⊤ : Subrepresentation ρ₂).toRepresentation.IntertwiningMap ρ₁ :=
        { toLinearMap := (LinearMap.fst K (Fin n₁ → K) (Fin m → K)).comp
            (φ.toLinearMap.comp (⊤ : Subrepresentation ρ₂).toSubmodule.subtype)
          isIntertwining' := fun g => by
            ext ⟨v, _⟩ i
            have hi := congr_arg (fun f => (f v).1 i) (φ.toIntertwiningMap.isIntertwining' g)
            exact hi }
      refine ⟨⊤, q, fun w => ⟨⟨φ.symm (w, 0), trivial⟩, by simp [q]⟩⟩
  have hsub_le : IsSubquotient ρ₁ ρ₂ ↔ charLE ρ₁.character ρ₂.character := by
    constructor
    · intro hsub
      obtain ⟨m, σ, hσ, ⟨φ⟩⟩ := hsub_prod.mp hsub
      refine ⟨σ.character, ⟨m, σ, hσ, rfl⟩, ?_⟩
      rw [Representation.char_iso φ, char_prod_eq]
    · rintro ⟨h, ⟨m, σ, hσ, rfl⟩, hchar⟩
      refine hsub_prod.mpr ⟨m, σ, hσ, ?_⟩
      have hch : ρ₂.character = (ρ₁.prod σ).character := by rw [char_prod_eq, hchar]
      obtain ⟨e⟩ := asModule_iso_of_trace_eq ρ₂ (ρ₁.prod σ) hρ₂ (prod_isSemisimple ρ₁ σ hρ₁ hσ) hch
      exact ⟨repEquivOfAsModuleEquiv e⟩
  exact ⟨⟨hsub_le, hsub_prod⟩, hchar_iff⟩

lemma part4 (G K : Type*) [Group G] [Field K] [CharZero K]
    (le' : (G → K) → (G → K) → Prop)
    (h : ∀ (n₁ n₂ : ℕ) (ρ₁ : Representation K G (Fin n₁ → K)) (ρ₂ : Representation K G (Fin n₂ → K)),
      ρ₁.IsSemisimpleRepresentation → ρ₂.IsSemisimpleRepresentation →
      (IsSubquotient ρ₁ ρ₂ ↔ le' ρ₁.character ρ₂.character)) :
    ∀ f ∈ fdSemisimpleChar G K, ∀ g ∈ fdSemisimpleChar G K, le' f g ↔ charLE f g := by
  rintro f ⟨n₁, ρ₁, hs₁, rfl⟩ g ⟨n₂, ρ₂, hs₂, rfl⟩
  rw [← h n₁ n₂ ρ₁ ρ₂ hs₁ hs₂, (part2_and_3 G K n₁ n₂ ρ₁ ρ₂ hs₁ hs₂).1.1]


private lemma intertwining_finrank_eq_hom {G K : Type*} [Group G] [Field K]
    {mσ n : ℕ} {S : Type*} [AddCommMonoid S] [Module K[G] S] [Module K S]
    [IsScalarTower K K[G] S] [Module.Finite K S]
    (σ' : Representation K G (Fin mσ → K)) (ρ : Representation K G (Fin n → K))
    (hS_to_σ : S ≃ₗ[K[G]] σ'.asModule) :
    Module.finrank K (σ'.IntertwiningMap ρ) = Module.finrank K (S →ₗ[K[G]] ρ.asModule) := by
  let eHom : (σ'.IntertwiningMap ρ) ≃ₗ[K] (S →ₗ[K[G]] ρ.asModule) :=
    { toFun := fun f =>
        { toFun := fun s => ρ.asModuleEquiv.symm (f (σ'.asModuleEquiv (hS_to_σ s)))
          map_add' := fun x y => by simp
          map_smul' := fun r x => by
            induction r using MonoidAlgebra.induction_linear with
            | zero => simp
            | add a b ha hb =>
              simp only [RingHom.id_apply] at ha hb ⊢
              rw [add_smul, add_smul, map_add hS_to_σ, map_add σ'.asModuleEquiv,
                map_add f, map_add ρ.asModuleEquiv.symm, ha, hb]
            | single g t =>
              apply ρ.asModuleEquiv.injective
              have hf : f (σ' g (σ'.asModuleEquiv (hS_to_σ x))) = ρ g (f (σ'.asModuleEquiv (hS_to_σ x))) :=
                congr_arg (fun h => h (σ'.asModuleEquiv (hS_to_σ x))) (f.isIntertwining' g)
              simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply]
              rw [map_smul, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
                LinearMap.smul_apply, map_smul, hf, Representation.asModuleEquiv_map_smul,
                Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearEquiv.apply_symm_apply] }
      invFun := fun g =>
        { toLinearMap :=
            ρ.asModuleEquiv.toLinearMap.comp
              ((g.restrictScalars K).comp
                ((hS_to_σ.symm.toLinearMap.restrictScalars K).comp σ'.asModuleEquiv.symm.toLinearMap))
          isIntertwining' := fun x => by
            apply LinearMap.ext; intro v
            have hg := g.map_smul (MonoidAlgebra.single x (1 : K)) (hS_to_σ.symm (σ'.asModuleEquiv.symm v))
            have hv : MonoidAlgebra.single x (1 : K) • hS_to_σ.symm (σ'.asModuleEquiv.symm v) =
                hS_to_σ.symm (σ'.asModuleEquiv.symm (σ' x v)) := by
              apply hS_to_σ.injective; apply σ'.asModuleEquiv.injective
              rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
                LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
                Representation.asAlgebraHom_single, LinearMap.smul_apply, one_smul,
                LinearEquiv.apply_symm_apply]
            rw [hv] at hg
            have hs := congr_arg ρ.asModuleEquiv hg
            have hs1 : ρ.asModuleEquiv (MonoidAlgebra.single x (1 : K) • g (hS_to_σ.symm (σ'.asModuleEquiv.symm v))) =
                ρ x (ρ.asModuleEquiv (g (hS_to_σ.symm (σ'.asModuleEquiv.symm v)))) := by
              rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
                LinearMap.smul_apply, one_smul]
            exact hs.trans hs1 }
      left_inv := fun f => by ext v; simp
      right_inv := fun g => by ext s; simp
      map_add' := fun f1 f2 => by ext s; simp
      map_smul' := fun t f => by ext s; simp }
  exact eHom.finrank_eq


private lemma ds_mapRange_surj {R I : Type*} [Semiring R]
    {V W : I → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
    (fc : ∀ i, W i →ₗ[R] V i) (hfc : ∀ i, Function.Surjective (fc i)) :
    Function.Surjective (DFinsupp.mapRange.linearMap fc) := by
  classical
  intro dv
  choose pre hpre using fun c : I => hfc c (dv c)
  refine ⟨DFinsupp.mk (β := W) dv.support fun c => pre c.1, ?_⟩
  apply DFinsupp.ext
  intro c
  rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply]
  by_cases hc : c ∈ dv.support
  · simp [DFinsupp.mk_apply, hc, hpre c]
  · simp [DFinsupp.mk_apply, hc, DFinsupp.notMem_support_iff.mp hc]

set_option maxHeartbeats 400000 in
lemma part5_fin (G K : Type*) [Group G] [Fintype G] [Field K] [CharZero K] [IsAlgClosed K]
    (n₁ n₂ : ℕ) (ρ₁ : Representation K G (Fin n₁ → K)) (ρ₂ : Representation K G (Fin n₂ → K)) :
    IsSubquotient ρ₁ ρ₂ ↔
      ∀ (m : ℕ) (σ : Representation K G (Fin m → K)), σ.IsIrreducible →
        ∃ d : ℕ,
          (Nat.card G : K)⁻¹ * ∑ g : G, (ρ₂.character g - ρ₁.character g) * σ.character g⁻¹ =
            (d : K) := by
  classical
  haveI : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hρ₁ : ρ₁.IsSemisimpleRepresentation := inferInstance
  have hρ₂ : ρ₂.IsSemisimpleRepresentation := inferInstance
  constructor
  · intro hsub m σ _
    obtain ⟨k, τ, _, ⟨φ⟩⟩ := (part2_and_3 G K n₁ n₂ ρ₁ ρ₂ hρ₁ hρ₂).1.2.mp hsub
    refine ⟨Module.finrank K (σ.IntertwiningMap τ), ?_⟩
    have hdiff : ∀ g, ρ₂.character g - ρ₁.character g = τ.character g := fun g => by
      have := congr_fun ((Representation.char_iso φ).trans (char_prod_eq ρ₁ τ)) g
      simp only [Pi.add_apply] at this
      linear_combination this
    simp_rw [hdiff]
    exact Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ τ
  · intro hinner
    let R := K[G]
    haveI : IsSemisimpleModule R ρ₁.asModule :=
      (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ₁).mp hρ₁
    haveI : IsSemisimpleModule R ρ₂.asModule :=
      (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ₂).mp hρ₂
    let M := ρ₁.asModule × ρ₂.asModule
    haveI : IsSemisimpleModule R M := isSemisimpleModule_prod
    let iV : ρ₁.asModule →ₗ[R] M := LinearMap.inl R ρ₁.asModule ρ₂.asModule
    let iW : ρ₂.asModule →ₗ[R] M := LinearMap.inr R ρ₁.asModule ρ₂.asModule
    let eV : Module.End R M := iV.comp (LinearMap.fst R ρ₁.asModule ρ₂.asModule)
    let eW : Module.End R M := iW.comp (LinearMap.snd R ρ₁.asModule ρ₂.asModule)
    let I := isotypicComponents R M
    let Vc (c : I) : Submodule R ρ₁.asModule := c.1.comap iV
    let Wc (c : I) : Submodule R ρ₂.asModule := c.1.comap iW
    have hinv_c : ∀ c : I, c.1.IsFullyInvariant := fun c =>
      Submodule.IsFullyInvariant.of_mem_isotypicComponents c.2
    have hcomp_surj : ∀ c : I, ∃ f : Wc c →ₗ[R] Vc c, Function.Surjective f := fun c => by
      obtain ⟨S, hS_simple, hceq⟩ := c.2
      haveI : IsSimpleModule R S := hS_simple
      haveI : Module.Finite K ρ₁.asModule := Module.Finite.equiv ρ₁.asModuleEquiv.symm
      haveI : Module.Finite K ρ₂.asModule := Module.Finite.equiv ρ₂.asModuleEquiv.symm
      haveI : Module.Finite K M := inferInstance
      haveI : Module.Finite K S := Module.Finite.of_injective (S.subtype.restrictScalars K) S.subtype_injective
      have hiso_c : IsIsotypicOfType R c.1 S := by
        rw [hceq]; exact IsIsotypicOfType.isotypicComponent R M S
      have hVc_iso : IsIsotypicOfType R (Vc c) S := by
        let f : Vc c →ₗ[R] c.1 :=
          { toFun := fun v => ⟨iV v.1, v.2⟩
            map_add' := fun x y => Subtype.ext (Prod.ext (by simp [iV]) (by simp [iV]))
            map_smul' := fun r x => Subtype.ext (Prod.ext (by simp [iV]) (by simp [iV])) }
        exact hiso_c.of_injective f fun x y h => Subtype.ext (congr_arg (fun z => z.1.1) h)
      have hWc_iso : IsIsotypicOfType R (Wc c) S := by
        let f : Wc c →ₗ[R] c.1 :=
          { toFun := fun w => ⟨iW w.1, w.2⟩
            map_add' := fun x y => Subtype.ext (Prod.ext (by simp [iW]) (by simp [iW]))
            map_smul' := fun r x => Subtype.ext (Prod.ext (by simp [iW]) (by simp [iW])) }
        exact hiso_c.of_injective f fun x y h => Subtype.ext (congr_arg (fun z => z.1.2) h)
      haveI : Module.Finite K (Vc c) := Module.Finite.of_injective ((Vc c).subtype.restrictScalars K) (Vc c).subtype_injective
      haveI : Module.Finite K (Wc c) := Module.Finite.of_injective ((Wc c).subtype.restrictScalars K) (Wc c).subtype_injective
      haveI : Module.Finite R (Vc c) := Module.Finite.of_restrictScalars_finite K R (Vc c)
      haveI : Module.Finite R (Wc c) := Module.Finite.of_restrictScalars_finite K R (Wc c)
      haveI : IsSemisimpleModule R (Vc c) := IsSemisimpleModule.of_injective (Vc c).subtype (Vc c).subtype_injective
      haveI : IsSemisimpleModule R (Wc c) := IsSemisimpleModule.of_injective (Wc c).subtype (Wc c).subtype_injective
      obtain ⟨k₁, ⟨eV_c⟩⟩ := hVc_iso.linearEquiv_fun
      obtain ⟨k₂, ⟨eW_c⟩⟩ := hWc_iso.linearEquiv_fun
      let eM_K : M ≃ₗ[K] (Fin n₁ → K) × (Fin n₂ → K) :=
        { toFun := fun p => (ρ₁.asModuleEquiv p.1, ρ₂.asModuleEquiv p.2)
          invFun := fun p => (ρ₁.asModuleEquiv.symm p.1, ρ₂.asModuleEquiv.symm p.2)
          left_inv := fun p => Prod.ext (ρ₁.asModuleEquiv.symm_apply_apply _) (ρ₂.asModuleEquiv.symm_apply_apply _)
          right_inv := fun p => Prod.ext (ρ₁.asModuleEquiv.apply_symm_apply _) (ρ₂.asModuleEquiv.apply_symm_apply _)
          map_add' := fun x y => Prod.ext (map_add _ _ _) (map_add _ _ _)
          map_smul' := fun c x => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
      let sK : Submodule K ((Fin n₁ → K) × (Fin n₂ → K)) :=
        { carrier := {v | eM_K.symm v ∈ S}
          zero_mem' := by change eM_K.symm 0 ∈ S; rw [map_zero]; exact S.zero_mem
          add_mem' := fun hx hy => by change eM_K.symm _ ∈ S; rw [map_add]; exact S.add_mem hx hy
          smul_mem' := fun c x hx => by
            change eM_K.symm (c • x) ∈ S
            rw [map_smul eM_K.symm c x, ← algebraMap_smul K[G] c _]
            exact S.smul_mem _ hx }
      let bS := Module.finBasis K sK
      let ρS0 : Representation K G sK :=
        { toFun := fun g =>
            { toFun := fun x => ⟨eM_K (MonoidAlgebra.single g (1 : K) • eM_K.symm x.1), by
                show eM_K.symm (eM_K _) ∈ S
                rw [LinearEquiv.symm_apply_apply]
                exact S.smul_mem _ x.2⟩
              map_add' := fun x y => Subtype.ext (by simp [map_add, smul_add])
              map_smul' := fun c x => Subtype.ext (by
                change eM_K (MonoidAlgebra.single g (1 : K) • eM_K.symm (c • x.1)) =
                  c • eM_K (MonoidAlgebra.single g (1 : K) • eM_K.symm x.1)
                rw [map_smul eM_K.symm c x.1, ← algebraMap_smul K[G] c (eM_K.symm x.1), smul_smul,
                  ← Algebra.commutes, ← smul_smul, algebraMap_smul K[G] c _, map_smul eM_K]) }
          map_one' := by
            apply LinearMap.ext; intro x; apply Subtype.ext
            change eM_K (MonoidAlgebra.single (1 : G) (1 : K) • eM_K.symm x.1) = x.1
            have hone : MonoidAlgebra.single (1 : G) (1 : K) = (1 : K[G]) := rfl
            rw [hone, one_smul, LinearEquiv.apply_symm_apply]
          map_mul' := fun g h => by
            apply LinearMap.ext; intro x; apply Subtype.ext
            change eM_K (MonoidAlgebra.single (g * h) (1 : K) • eM_K.symm x.1) =
              eM_K (MonoidAlgebra.single g (1 : K) • eM_K.symm (eM_K (MonoidAlgebra.single h (1 : K) • eM_K.symm x.1)))
            rw [LinearEquiv.symm_apply_apply, smul_smul, MonoidAlgebra.single_mul_single, one_mul] }
      let σ : Representation K G (Fin (Module.finrank K sK) → K) := reindexRep ρS0 bS.equivFun
      have heq_m : ρS0.asModule ≃ₗ[R] S :=
        { toFun := fun x => ⟨eM_K.symm (ρS0.asModuleEquiv x).1, (ρS0.asModuleEquiv x).2⟩
          invFun := fun s => ρS0.asModuleEquiv.symm ⟨eM_K s.1, by show eM_K.symm (eM_K s.1) ∈ S; simp [s.2]⟩
          left_inv := fun x => by
            apply ρS0.asModuleEquiv.injective; apply Subtype.ext; simp
          right_inv := fun s => Subtype.ext (by simp)
          map_add' := fun x y => Subtype.ext (by simp [map_add])
          map_smul' := fun r x => by
            induction r using MonoidAlgebra.induction_linear with
            | zero => apply Subtype.ext; simp
            | add a b ha hb =>
              simp only [RingHom.id_apply] at ha hb ⊢
              rw [add_smul, add_smul]
              exact congr_arg₂ (· + ·) ha hb
            | single g c =>
              apply Subtype.ext
              change eM_K.symm (ρS0.asModuleEquiv (MonoidAlgebra.single g c • x)).1 =
                (MonoidAlgebra.single g c • eM_K.symm (ρS0.asModuleEquiv x).1 : M)
              rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
                LinearMap.smul_apply]
              change eM_K.symm (c • eM_K (MonoidAlgebra.single g (1 : K) • eM_K.symm (ρS0.asModuleEquiv x).1)) = _
              rw [map_smul, LinearEquiv.symm_apply_apply, ← algebraMap_smul K[G] c _, smul_smul,
                Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
                MonoidAlgebra.smul_single, smul_eq_mul, mul_one] }
      have hss_σ : σ.asModule ≃ₗ[R] S :=
        (asModuleEquivOfRepEquiv (reindexEquiv ρS0 bS.equivFun)).symm.trans heq_m
      have hσ_irr : σ.IsIrreducible := by
        change IsSimpleOrder (Subrepresentation σ)
        rw [OrderIso.isSimpleOrder_iff Subrepresentation.subrepresentationSubmoduleOrderIso]
        have hbt : (⊥ : Submodule R σ.asModule) ≠ ⊤ := fun h => by
          obtain ⟨x, y, hxy⟩ := hS_simple.exists_pair_ne
          have hx : ∀ s : S, s = 0 := fun s => by
            have hmem : hss_σ.symm s ∈ (⊥ : Submodule R σ.asModule) := by rw [h]; trivial
            have h0 : hss_σ.symm s = 0 := (Submodule.mem_bot R).mp hmem
            have := congr_arg hss_σ h0
            rwa [LinearEquiv.apply_symm_apply, map_zero] at this
          have hsub_eq : x = y := by
            ext s; constructor
            · intro _; rw [hx s]; exact y.zero_mem
            · intro _; rw [hx s]; exact x.zero_mem
          exact hxy hsub_eq
        refine { exists_pair_ne := ⟨⊥, ⊤, hbt⟩, eq_bot_or_eq_top := fun N => ?_ }
        let NS : Submodule R S :=
          { carrier := {s | hss_σ.symm s ∈ N}
            zero_mem' := by change hss_σ.symm 0 ∈ N; rw [map_zero]; exact N.zero_mem
            add_mem' := fun {a b} hx hy => by change hss_σ.symm (a + b) ∈ N; rw [map_add]; exact N.add_mem hx hy
            smul_mem' := fun r s hs => by change hss_σ.symm (r • s) ∈ N; rw [map_smul]; exact N.smul_mem r hs }
        rcases hS_simple.eq_bot_or_eq_top NS with hNS | hNS
        · left; ext y; constructor
          · intro hy
            have hm : hss_σ y ∈ NS := by change hss_σ.symm (hss_σ y) ∈ N; rw [LinearEquiv.symm_apply_apply]; exact hy
            rw [hNS, Submodule.mem_bot] at hm
            have h0 := congr_arg hss_σ.symm hm
            rw [LinearEquiv.symm_apply_apply, map_zero] at h0
            exact (Submodule.mem_bot R).mpr h0
          · intro hy; rw [(Submodule.mem_bot R).mp hy]; exact N.zero_mem
        · right; ext y; constructor
          · intro _; trivial
          · intro _
            have hm : hss_σ y ∈ NS := by rw [hNS]; trivial
            change hss_σ.symm (hss_σ y) ∈ N at hm
            rwa [LinearEquiv.symm_apply_apply] at hm
      have hσ_pkg : ∃ (mσ : ℕ) (σ' : Representation K G (Fin mσ → K)),
          σ'.IsIrreducible ∧ Nonempty (S ≃ₗ[R] σ'.asModule) :=
        ⟨Module.finrank K sK, σ, hσ_irr, ⟨hss_σ.symm⟩⟩
      have hS_fin_pkg : ∃ mS : ℕ, Nonempty (↥S ≃ₗ[K] (Fin mS → K)) :=
        ⟨Module.finrank K sK, ⟨{
          toFun := fun s => bS.equivFun ⟨eM_K s.1, by change eM_K.symm (eM_K s.1) ∈ S; simp [s.2]⟩
          invFun := fun v => ⟨eM_K.symm (bS.equivFun.symm v).1, (bS.equivFun.symm v).2⟩
          left_inv := fun s => Subtype.ext (by simp)
          right_inv := fun v => by
            change bS.equivFun (bS.equivFun.symm v) = v
            exact bS.equivFun.apply_symm_apply v
          map_add' := fun x y => by
            change bS.equivFun ⟨eM_K (x.1 + y.1), _⟩ =
              bS.equivFun ⟨eM_K x.1, _⟩ + bS.equivFun ⟨eM_K y.1, _⟩
            rw [← map_add bS.equivFun]
            congr 1
          map_smul' := fun c x => by
            change bS.equivFun ⟨eM_K (c • x.1), _⟩ = c • bS.equivFun ⟨eM_K x.1, _⟩
            rw [← map_smul bS.equivFun]
            congr 1 }⟩⟩
      clear_value eM_K sK bS ρS0 σ
      obtain ⟨mσ, σ', hσ'_irr, ⟨hS_to_σ'⟩⟩ := hσ_pkg
      obtain ⟨mS, ⟨eSK⟩⟩ := hS_fin_pkg
      obtain ⟨d, hd⟩ := hinner mσ σ' hσ'_irr
      have hsub_sum :
          (Nat.card G : K)⁻¹ * ∑ g : G, (ρ₂.character g - ρ₁.character g) * σ'.character g⁻¹ =
            (Module.finrank K (σ'.IntertwiningMap ρ₂) : K) -
            (Module.finrank K (σ'.IntertwiningMap ρ₁) : K) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
        rw [Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ' ρ₂,
            Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ' ρ₁]
      rw [hsub_sum] at hd
      have hle_hom : Module.finrank K (σ'.IntertwiningMap ρ₁) ≤ Module.finrank K (σ'.IntertwiningMap ρ₂) := by
        have hcast : (Module.finrank K (σ'.IntertwiningMap ρ₂) : K) =
            ((d + Module.finrank K (σ'.IntertwiningMap ρ₁) : ℕ) : K) := by
          push_cast; linear_combination hd
        have hnat : Module.finrank K (σ'.IntertwiningMap ρ₂) =
            d + Module.finrank K (σ'.IntertwiningMap ρ₁) := Nat.cast_injective hcast
        omega
      have hhom_dim : ∀ {n : ℕ} (ρ : Representation K G (Fin n → K))
          (iU : ρ.asModule →ₗ[R] M) (hiU : Function.Injective iU)
          (ku : ℕ) (eUc : (c.1.comap iU) ≃ₗ[R] (Fin ku → S)),
          Module.finrank K (σ'.IntertwiningMap ρ) = ku * Module.finrank K (S →ₗ[R] S) := by
        intro n ρ iU hiU ku eUc
        haveI : Module.Finite K ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
        have h1' := intertwining_finrank_eq_hom σ' ρ hS_to_σ'
        have h2' := hom_finrank_eq_mul (R := R) (K := K) (M := M) (N := ρ.asModule) (S := S)
          hS_simple c.1 hceq iU hiU ku eUc
        exact h1'.trans h2'
      have h1 : Module.finrank K (σ'.IntertwiningMap ρ₁) = k₁ * Module.finrank K (S →ₗ[R] S) :=
        hhom_dim ρ₁ iV (fun _ _ h => congr_arg Prod.fst h) k₁ eV_c
      have h2 : Module.finrank K (σ'.IntertwiningMap ρ₂) = k₂ * Module.finrank K (S →ₗ[R] S) :=
        hhom_dim ρ₂ iW (fun _ _ h => congr_arg Prod.snd h) k₂ eW_c
      have hEnd_pos : 0 < Module.finrank K (S →ₗ[R] S) := by
        let inc : (S →ₗ[R] S) →ₗ[K] ((Fin mS → K) →ₗ[K] (Fin mS → K)) :=
          { toFun := fun f => eSK.toLinearMap.comp ((f.restrictScalars K).comp eSK.symm.toLinearMap)
            map_add' := fun f g => LinearMap.ext fun v => by simp [map_add]
            map_smul' := fun t f => LinearMap.ext fun v => by simp [map_smul] }
        have hinc_inj : Function.Injective inc := fun f g h => LinearMap.ext fun s => by
          have := congr_arg (fun l : (Fin mS → K) →ₗ[K] (Fin mS → K) => l (eSK s)) h
          exact eSK.injective (by simpa [inc] using this)
        let img : Submodule K ((Fin mS → K) →ₗ[K] (Fin mS → K)) := LinearMap.range inc
        have he_img : (S →ₗ[R] S) ≃ₗ[K] ↥img := LinearEquiv.ofInjective inc hinc_inj
        rw [he_img.finrank_eq]
        haveI : Nontrivial S := IsSimpleModule.nontrivial R S
        have hnt_img : Nontrivial ↥img := ⟨⟨inc LinearMap.id, ⟨LinearMap.id, rfl⟩⟩, 0, fun h => by
          have h0 : inc LinearMap.id = 0 := congr_arg Subtype.val h
          obtain ⟨s, hs⟩ := exists_ne (0 : S)
          have := congr_arg (fun l : (Fin mS → K) →ₗ[K] (Fin mS → K) => l (eSK s)) h0
          exact hs (eSK.injective (by simpa [inc] using this))⟩
        exact (Module.finrank_pos_iff (R := K) (M := ↥img)).mpr hnt_img
      have hle_k : k₁ ≤ k₂ :=
        Nat.le_of_mul_le_mul_right (h1.symm.trans_le (hle_hom.trans_eq h2)) hEnd_pos
      let proj : (Fin k₂ → S) →ₗ[R] (Fin k₁ → S) :=
        { toFun := fun f j => f (Fin.castLE hle_k j)
          map_add' := fun x y => rfl
          map_smul' := fun r x => rfl }
      exact ⟨eV_c.symm.toLinearMap.comp (proj.comp eW_c.toLinearMap), fun v => by
        obtain ⟨u, hu⟩ : ∃ u : Fin k₂ → S, proj u = eV_c v :=
          ⟨fun j => if h : j.val < k₁ then eV_c v ⟨j.val, h⟩ else 0, by
            funext j
            change (if h : j.val < k₁ then eV_c v ⟨j.val, h⟩ else 0) = eV_c v j
            simp [j.isLt]⟩
        exact ⟨eW_c.symm u, by simp [hu]⟩⟩
    choose fc hfc using hcomp_surj
    have hindV : iSupIndep Vc := fun c => by
      rw [Submodule.disjoint_def]
      intro v hv1 hv2
      have hi2 : iV v ∈ ⨆ (d : I) (_ : d ≠ c), d.1 := by
        have hle : (⨆ (d : I) (_ : d ≠ c), Vc d).map iV ≤ ⨆ (d : I) (_ : d ≠ c), d.1 :=
          Submodule.map_le_iff_le_comap.mpr <| iSup₂_le fun d hd =>
            Submodule.comap_mono (le_iSup₂_of_le d hd le_rfl)
        exact hle ⟨v, hv2, rfl⟩
      have hle2 : (⨆ (d : I) (_ : d ≠ c), d.1) ≤ sSup {m ∈ I | m ≠ c.1} :=
        iSup₂_le fun d hd => le_sSup ⟨d.2, fun heq => hd (Subtype.ext heq)⟩
      have hi2' : iV v ∈ sSup {m ∈ I | m ≠ c.1} := hle2 hi2
      exact congr_arg Prod.fst (Submodule.disjoint_def.mp (sSupIndep_isotypicComponents R M c.2) (iV v) hv1 hi2')
    have hindW : iSupIndep Wc := fun c => by
      rw [Submodule.disjoint_def]
      intro w hw1 hw2
      have hi2 : iW w ∈ ⨆ (d : I) (_ : d ≠ c), d.1 := by
        have hle : (⨆ (d : I) (_ : d ≠ c), Wc d).map iW ≤ ⨆ (d : I) (_ : d ≠ c), d.1 :=
          Submodule.map_le_iff_le_comap.mpr <| iSup₂_le fun d hd =>
            Submodule.comap_mono (le_iSup₂_of_le d hd le_rfl)
        exact hle ⟨w, hw2, rfl⟩
      have hle2 : (⨆ (d : I) (_ : d ≠ c), d.1) ≤ sSup {m ∈ I | m ≠ c.1} :=
        iSup₂_le fun d hd => le_sSup ⟨d.2, fun heq => hd (Subtype.ext heq)⟩
      have hi2' : iW w ∈ sSup {m ∈ I | m ≠ c.1} := hle2 hi2
      exact congr_arg Prod.snd (Submodule.disjoint_def.mp (sSupIndep_isotypicComponents R M c.2) (iW w) hw1 hi2')
    have htopV : ⨆ c : I, Vc c = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hmem : iV v ∈ sSup I := by rw [sSup_isotypicComponents R M]; trivial
      rw [sSup_eq_iSup'] at hmem
      have hmap : ∀ x : M, x ∈ ⨆ c : I, c.1 → x.1 ∈ ⨆ c : I, Vc c := fun x hx => by
        induction hx using Submodule.iSup_induction' with
        | mem c y hy => exact Submodule.mem_iSup_of_mem c (hinv_c c eV hy)
        | zero => exact Submodule.zero_mem _
        | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
      exact hmap (iV v) hmem
    have htopW : ⨆ c : I, Wc c = ⊤ := by
      rw [eq_top_iff]; intro w _
      have hmem : iW w ∈ sSup I := by rw [sSup_isotypicComponents R M]; trivial
      rw [sSup_eq_iSup'] at hmem
      have hmap : ∀ x : M, x ∈ ⨆ c : I, c.1 → x.2 ∈ ⨆ c : I, Wc c := fun x hx => by
        induction hx using Submodule.iSup_induction' with
        | mem c y hy => exact Submodule.mem_iSup_of_mem c (hinv_c c eW hy)
        | zero => exact Submodule.zero_mem _
        | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
      exact hmap (iW w) hmem
    have hintV : DirectSum.IsInternal Vc :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top Vc).mpr ⟨hindV, htopV⟩
    have hintW : DirectSum.IsInternal Wc :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top Wc).mpr ⟨hindW, htopW⟩
    let eV_ds : ρ₁.asModule ≃ₗ[R] ⨁ c : I, Vc c := (LinearEquiv.ofBijective (DirectSum.coeLinearMap Vc) hintV).symm
    let eW_ds : ρ₂.asModule ≃ₗ[R] ⨁ c : I, Wc c := (LinearEquiv.ofBijective (DirectSum.coeLinearMap Wc) hintW).symm
    have hq_pkg : ∃ qMod : ρ₂.asModule →ₗ[R] ρ₁.asModule, Function.Surjective qMod := by
      let qMod : ρ₂.asModule →ₗ[R] ρ₁.asModule :=
        eV_ds.symm.toLinearMap.comp ((DFinsupp.mapRange.linearMap fc).comp eW_ds.toLinearMap)
      refine ⟨qMod, fun v => ?_⟩
      obtain ⟨dw, hdw⟩ := ds_mapRange_surj (R := R) (I := I) (V := fun c => ↥(Vc c)) (W := fun c => ↥(Wc c)) fc hfc (eV_ds v)
      exact ⟨eW_ds.symm dw, by
        change eV_ds.symm (DFinsupp.mapRange.linearMap fc (eW_ds (eW_ds.symm dw))) = v
        rw [eW_ds.apply_symm_apply, hdw, eV_ds.symm_apply_apply]⟩
    clear_value eV_ds eW_ds
    obtain ⟨qMod, hq_surj⟩ := hq_pkg
    let q : (⊤ : Subrepresentation ρ₂).toRepresentation.IntertwiningMap ρ₁ :=
      { toLinearMap :=
          { toFun := fun w => ρ₁.asModuleEquiv (qMod (ρ₂.asModuleEquiv.symm w.1))
            map_add' := fun x y => by
              change ρ₁.asModuleEquiv (qMod (ρ₂.asModuleEquiv.symm (x.1 + y.1))) = _
              rw [map_add ρ₂.asModuleEquiv.symm, map_add qMod, map_add ρ₁.asModuleEquiv]
            map_smul' := fun t x => by
              change ρ₁.asModuleEquiv (qMod (ρ₂.asModuleEquiv.symm (t • x.1))) =
                t • ρ₁.asModuleEquiv (qMod (ρ₂.asModuleEquiv.symm x.1))
              rw [map_smul ρ₂.asModuleEquiv.symm, ← algebraMap_smul R t,
                map_smul qMod, algebraMap_smul R t, map_smul ρ₁.asModuleEquiv] }
        isIntertwining' := fun g => by
          apply LinearMap.ext; rintro ⟨w, _⟩; funext i
          have hq := qMod.map_smul (MonoidAlgebra.single g (1 : K)) (ρ₂.asModuleEquiv.symm w)
          have hv : MonoidAlgebra.single g (1 : K) • ρ₂.asModuleEquiv.symm w = ρ₂.asModuleEquiv.symm (ρ₂ g w) :=
            ρ₂.asModuleEquiv.injective (by
              rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
                LinearMap.smul_apply, one_smul, LinearEquiv.apply_symm_apply,
                LinearEquiv.apply_symm_apply])
          rw [hv] at hq
          have hs1 : ρ₁.asModuleEquiv (MonoidAlgebra.single g (1 : K) • qMod (ρ₂.asModuleEquiv.symm w)) =
              ρ₁ g (ρ₁.asModuleEquiv (qMod (ρ₂.asModuleEquiv.symm w))) := by
            rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
              LinearMap.smul_apply, one_smul]
          exact congr_fun ((congr_arg ρ₁.asModuleEquiv hq).trans hs1) i }
    exact ⟨⊤, q, fun v => by
      obtain ⟨w, hw⟩ := hq_surj (ρ₁.asModuleEquiv.symm v)
      exact ⟨⟨ρ₂.asModuleEquiv w, trivial⟩, by simp [q, hw]⟩⟩

lemma part5_ex :
    let triv : Representation ℂ (Multiplicative (ZMod 2)) (Fin 1 → ℂ) :=
      Representation.trivial ℂ (Multiplicative (ZMod 2)) (Fin 1 → ℂ)
    triv.character (Multiplicative.ofAdd 1) = 1 ∧
    sgnZ2.character (Multiplicative.ofAdd 1) = -1 ∧
    ¬ charLE triv.character sgnZ2.character ∧
    ¬ charLE sgnZ2.character triv.character := by
  intro triv
  have ht1 : triv.character (Multiplicative.ofAdd 1) = 1 := by
    simp [triv, Representation.character]
  have hs1 : sgnZ2.character (Multiplicative.ofAdd 1) = -1 := by
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp [sgnZ2, Representation.character, hne]
  have ht0 : triv.character 1 = 1 := by simp [triv, Representation.char_one]
  have hs0 : sgnZ2.character 1 = 1 := by simp [sgnZ2, Representation.char_one]
  have hnot1 : ¬ charLE triv.character sgnZ2.character := by
    rintro ⟨h, ⟨n, ρ, _, rfl⟩, heq⟩
    have h0 := congr_fun heq 1
    simp only [Pi.add_apply, ht0, hs0, Representation.char_one, Module.finrank_fin_fun] at h0
    have hn : n = 0 := Nat.cast_eq_zero.mp (by linear_combination -h0 : (n : ℂ) = 0)
    subst hn
    have h1 := congr_fun heq (Multiplicative.ofAdd 1)
    rw [char_fin_zero ρ] at h1
    simp only [Pi.add_apply, Pi.zero_apply, ht1, hs1, add_zero] at h1
    norm_num at h1
  have hnot2 : ¬ charLE sgnZ2.character triv.character := by
    rintro ⟨h, ⟨n, ρ, _, rfl⟩, heq⟩
    have h0 := congr_fun heq 1
    simp only [Pi.add_apply, ht0, hs0, Representation.char_one, Module.finrank_fin_fun] at h0
    have hn : n = 0 := Nat.cast_eq_zero.mp (by linear_combination -h0 : (n : ℂ) = 0)
    subst hn
    have h1 := congr_fun heq (Multiplicative.ofAdd 1)
    rw [char_fin_zero ρ] at h1
    simp only [Pi.add_apply, Pi.zero_apply, ht1, hs1, add_zero] at h1
    norm_num at h1
  exact ⟨ht1, hs1, hnot1, hnot2⟩

lemma part6 {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : U →ₗ[K] V) (g : U →ₗ[K] W) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hd : Module.finrank K V = Module.finrank K W) :
    Function.Bijective f ∧ Function.Bijective g := by
  have hle1 : Module.finrank K U ≤ Module.finrank K V :=
    LinearMap.finrank_le_finrank_of_injective hf
  have hle2 : Module.finrank K W ≤ Module.finrank K U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr hg, finrank_top] at h1
    omega
  have heqU_V : Module.finrank K U = Module.finrank K V := by omega
  have heqU_W : Module.finrank K U = Module.finrank K W := by omega
  refine ⟨⟨hf, ?_⟩, ⟨?_, hg⟩⟩
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heqU_V).mp hf
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heqU_W).mpr hg

lemma main_proof : type_of% @OMA.S_mo_415474_c2.main :=
  ⟨fun G K _ _ _ => part1 G K,
   fun G K _ _ _ n₁ n₂ ρ₁ ρ₂ h₁ h₂ => (part2_and_3 G K n₁ n₂ ρ₁ ρ₂ h₁ h₂).1,
   fun G K _ _ _ n₁ n₂ ρ₁ ρ₂ h₁ h₂ => (part2_and_3 G K n₁ n₂ ρ₁ ρ₂ h₁ h₂).2,
   fun G K _ _ _ le' h => part4 G K le' h,
   ⟨fun G K _ _ _ _ _ n₁ n₂ ρ₁ ρ₂ => part5_fin G K n₁ n₂ ρ₁ ρ₂, part5_ex⟩,
   fun f g hf hg hd => part6 f g hf hg hd⟩

end OMA_mo_415474_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_415474_c2.main :=
  OMA_mo_415474_c2_aux.main_proof
