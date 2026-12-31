import OMAStatements.S_mo_341762
-- Same argument (kernel = characters of the quotient lattice, split as free part times torsion), compressed.

open OMA.S_mo_341762

namespace OMA.P_mo_341762

abbrev U := Additive ℂˣ

noncomputable def χ {n : ℕ} (x : Fin n → U) : (Fin n → ℤ) →ₗ[ℤ] U := (Pi.basisFun ℤ (Fin n)).constr ℤ x

lemma χb {n : ℕ} (x : Fin n → U) (i : Fin n) : χ x (Pi.basisFun ℤ (Fin n) i) = x i := by simp [χ]

lemma χa {n : ℕ} (x : Fin n → U) (v : Fin n → ℤ) : χ x v = ∑ i, v i • x i := by
  simp [χ]

lemma χc {n : ℕ} (v : Fin n → ℤ) : Continuous fun x : Fin n → U => χ x v := by
  simp only [χa]
  fun_prop

lemma mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℂˣ) :
    x ∈ kernel A ↔ Submodule.span ℤ (Set.range fun i => A i) ≤ LinearMap.ker (χ x) := by
  rw [Submodule.span_le, Set.range_subset_iff]
  exact forall_congr' fun i => by rw [SetLike.mem_coe, LinearMap.mem_ker, χa x]; rfl

noncomputable def dn {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (x : kernel A) : Quot A →ₗ[ℤ] U :=
  (Submodule.span ℤ _).liftQ (χ x.val) ((mem A x.val).1 x.2)

noncomputable def up {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (f : Quot A →ₗ[ℤ] U) : kernel A :=
  ⟨fun i => f (Submodule.mkQ _ (Pi.basisFun ℤ (Fin n) i)), (mem A _).2 <| by
    rw [show χ (fun i => f (Submodule.mkQ _ (Pi.basisFun ℤ (Fin n) i))) = f ∘ₗ Submodule.mkQ _ from (Pi.basisFun ℤ (Fin n)).ext fun i => χb _ i]
    exact (Submodule.ker_mkQ _).ge.trans (LinearMap.ker_le_ker_comp _ _)⟩

lemma dc {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (v : Quot A) : Continuous fun x : kernel A => dn x v := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  exact (χc w).comp continuous_subtype_val

lemma du {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (f : Quot A →ₗ[ℤ] U) : dn (up f) = f :=
  Submodule.linearMap_qext _ ((Pi.basisFun ℤ (Fin n)).ext fun i => χb _ i)

lemma components_of_model {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [ConnectedSpace Y] [DiscreteTopology Z]
    (e : X ≃ Y × Z) (hc : Continuous (Prod.snd ∘ e))
    (hf : ∀ z, Continuous (fun y => e.symm (y,z))) :
    Nat.card (ConnectedComponents X) = Nat.card Z := by
  have hh (x y : X) : ConnectedComponents.mk x = ConnectedComponents.mk y ↔ (e x).2 = (e y).2 := by
    rw [ConnectedComponents.coe_eq_coe']
    refine ⟨fun h => isPreconnected_connectedComponent.constant hc.continuousOn h mem_connectedComponent, fun h => ?_⟩
    exact (isPreconnected_univ.image _ (hf (e y).2).continuousOn).subset_connectedComponent
      ⟨(e y).1, trivial, by simp⟩ ⟨(e x).1, trivial, by simp [← h]⟩
  exact Nat.card_congr (Equiv.ofBijective (Quotient.lift (fun x : X => (e x).2)
    fun x y h => (hh x y).1 (ConnectedComponents.coe_eq_coe.2 h))
    ⟨fun a b => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      exact (hh x y).2, fun z => ⟨ConnectedComponents.mk (e.symm (Classical.choice inferInstance, z)), by
        change (e (e.symm _)).2 = z
        simp⟩⟩)

end OMA.P_mo_341762

open OMA.P_mo_341762

theorem OMA.solution : type_of% @OMA.S_mo_341762.main := by
  classical
  intro m n A
  have : AddGroup.FG (Quot A) := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨k, ι, hi, p, hp, a, ⟨e₀⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Quot A)
  let : Fintype ι := hi
  have (i : ι) : NeZero (p i ^ a i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let T := DirectSum ι (fun i => ZMod (p i ^ a i))
  have : Finite T := Finite.of_equiv (∀ i : ι, ZMod (p i ^ a i)) DFinsupp.equivFunOnFintype.symm
  let e : Quot A ≃+ (Fin k → ℤ) × T :=
    e₀.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin k)).toAddEquiv.prodCongr (AddEquiv.refl T))
  let D := T →+ U
  have hd : Nat.card D = Nat.card T :=
    (Nat.card_congr (AddMonoidHom.toMultiplicativeLeft : D ≃ (Multiplicative T →* ℂˣ))).trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative T) ℂ)
  have : Finite D := Nat.finite_of_card_ne_zero (by rw [hd]; exact Nat.card_pos.ne')
  let : TopologicalSpace D := TopologicalSpace.induced (fun f : D => (f : T → U)) inferInstance
  have : T1Space U := (inferInstance : T1Space ℂˣ)
  have : T1Space D := (show Topology.IsEmbedding (fun f : D => (f : T → U)) from
    ⟨⟨rfl⟩, DFunLike.coe_injective⟩).t1Space
  have : DiscreteTopology D := inferInstance
  let G (y : (Fin k → U) × D) : Quot A →ₗ[ℤ] U :=
    (((χ y.1).toAddMonoidHom.coprod y.2).comp e.toAddMonoidHom).toIntLinearMap
  let F (x : kernel A) : (Fin k → U) × D := (fun i => dn x (e.symm (Pi.basisFun ℤ (Fin k) i, 0)),
      (dn x).toAddMonoidHom.comp (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)))
  have hG (x : kernel A) : up (G (F x)) = x := by
    have h : χ (F x).1 = ((dn x).toAddMonoidHom.comp (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))).toIntLinearMap :=
      (Pi.basisFun ℤ (Fin k)).ext fun i => χb _ i
    rw [show G (F x) = dn x from LinearMap.ext fun v => by
      simp only [G, h]
      simp [F]
      rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add, e.symm_apply_apply]]
    exact Subtype.ext (funext fun i => χb _ i)
  have : ConnectedSpace U := (inferInstance : ConnectedSpace ℂˣ)
  rw [components_of_model (Y := Fin k → U) (Z := D) ⟨F, fun y => up (G y), hG, fun y => Prod.ext (funext fun i => by simpa [F, du, G] using χb y.1 i) (AddMonoidHom.ext fun t => by simp [F, du, G])⟩
    (continuous_induced_rng.2 (continuous_pi fun t => dc _))
    fun z => by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (χc _).add (continuous_const (y := z (e (Submodule.mkQ _ (Pi.basisFun ℤ (Fin n) i))).2)), hd]
  have ht (x : Quot A) : (∃ q : ℕ, 0 < q ∧ q • x = 0) ↔ (e x).1 = 0 := by
    constructor
    · rintro ⟨q, hq, h⟩
      funext i
      simpa [hq.ne'] using congrFun (congrArg (fun v => (e v).1) h) i
    · intro h
      obtain ⟨q, hq, hh⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isAddTorsion_of_finite (e x).2)
      exact ⟨q, hq, e.injective (by ext <;> simp [h, hh])⟩
  exact Nat.card_congr (Equiv.ofBijective
    (fun t : T => (⟨e.symm (0,t), (ht _).mpr (by simp)⟩ : {x : Quot A // ∃ q : ℕ, 0 < q ∧ q • x = 0}))
    ⟨fun x y h => by simpa using congrArg (fun v => (e v.val).2) h,
      fun x => ⟨(e x.val).2, Subtype.ext (e.injective (by ext <;> simp [(ht _).mp x.property]))⟩⟩)
