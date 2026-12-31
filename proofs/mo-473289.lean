import OMAStatements.S_mo_473289
open CategoryTheory Limits Opposite AlgebraicGeometry OMA.S_mo_473289
universe u
variable {T A V : Scheme.{u}} {F G : SpaceFunctor.{u}}
lemma M (i : V ⟶ T) (j : A ⟶ V) (x : F.obj (op T)) : F.map (j ≫ i).op x = F.map j.op (F.map i.op x) := by
  simp
lemma L {a : yoneda.obj A ⟶ F} {c} (h : Chart a c) (x : F.obj (op T)) :
    ∃ (P : Scheme.{u}) (p : P ⟶ T) (q : P ⟶ A), Etale p ∧ (c = true → Surjective p) ∧
      F.map p.op x = F.map q.op (yonedaEquiv a) ∧ ∀ V, (∀ k l : V ⟶ P, k ≫ p = l ≫ p ∧ k ≫ q = l ≫ q → k = l) ∧
      ∀ (i : V ⟶ T) (j : V ⟶ A), F.map i.op x = F.map j.op (yonedaEquiv a) → ∃ k, k ≫ p = i ∧ k ≫ q = j := by
  obtain ⟨P, p, q, h, e, s⟩ := h T (yonedaEquiv.symm x)
  have H V := (Types.isPullback_iff _ _ _ _).1 (h.map ((evaluation _ _).obj (op V)))
  exact ⟨P, p, q, e, s, by
    have := congr(yonedaEquiv $h.w)
    rwa [← yonedaEquiv_naturality, ← yonedaEquiv_naturality, Equiv.apply_symm_apply] at this, fun V => ⟨(H V).2.1, fun i j h => (H V).2.2 i j (by simpa [yonedaEquiv_naturality] using! h)⟩⟩
lemma O {f : F ⟶ G} (h : IsEtale f) {x y : F.obj (op T)} (e : f.app _ x = f.app _ y) :
    ∃ (W : Scheme.{u}) (w : W ⟶ T), Etale w ∧ F.map w.op x = F.map w.op y ∧
      ∀ (Z : Scheme.{u}) (i : Z ⟶ T) z, F.map i.op x = F.map i.op y → i z ∈ Set.range w := by
  obtain ⟨A, a, h, H⟩ := h
  obtain ⟨P, p, q, _, S, u, hp⟩ := L h x
  obtain ⟨B, b, d, _, _, v, hd⟩ := L h y
  obtain ⟨C, r, s, _, _, _, hr⟩ := L H (f.app _ y)
  obtain ⟨k, rfl, rfl⟩ := (hr _).2 p q (by rw [← e, ← NatTrans.naturality_apply, u, NatTrans.naturality_apply]; rfl)
  obtain ⟨l, rfl, rfl⟩ := (hr _).2 b d (by rw [← NatTrans.naturality_apply, v, NatTrans.naturality_apply]; rfl)
  have := Etale.of_comp l r
  have c := pullback.condition (f := k) (g := l)
  refine ⟨_, pullback.fst k l ≫ k ≫ r, inferInstance, ?_, fun Z i z e => ?_⟩
  · rw [M, u, ← M, reassoc_of% c, M, ← v, ← M, reassoc_of% c]
  · have := S rfl
    obtain ⟨v, hv⟩ := (k ≫ r).surjective (i z)
    obtain ⟨w, rfl, _⟩ := Scheme.Pullback.exists_preimage_pullback z v hv.symm
    have c := pullback.condition (f := i) (g := k ≫ r)
    obtain ⟨m, n, o⟩ := (hd _).2 (pullback.snd i (k ≫ r) ≫ k ≫ r) (pullback.snd i (k ≫ r) ≫ k ≫ s) (by
      rw [← c, M, ← e, ← M, c, M, u, ← M])
    refine ⟨pullback.lift (pullback.snd i _) m ((hr _).1 _ _ (by simp [n, o])) w, ?_⟩
    simp only [← Scheme.Hom.comp_apply, c, pullback.lift_fst_assoc]

open LaurentPolynomial in
lemma K (K : CommRingCat.{u}) [IsDomain K] :
    ∃ (Y : Scheme.{u}) (_ : IrreducibleSpace Y) (p : Y ⟶ Spec K) (t : Γ(Y, ⊤)ˣ),
      ∀ g : Γ(Spec K, ⊤)ˣ, ∃ i : Spec K ⟶ Y, i ≫ p = 𝟙 _ ∧ Units.map i.appTop.hom.toMonoidHom t = g := by
  let R := CommRingCat.of K[T;T⁻¹]
  have : IsDomain R := inferInstanceAs (IsDomain K[T;T⁻¹])
  refine ⟨Spec R, inferInstance, Spec.map (CommRingCat.ofHom C), Units.map (Scheme.ΓSpecIso R).inv.hom.toMonoidHom (isUnit_T 1).unit, fun g => ?_⟩
  let l : R ⟶ K := CommRingCat.ofHom (eval₂ (.id K) (Units.map (Scheme.ΓSpecIso K).hom.hom.toMonoidHom g))
  refine ⟨Spec.map l, ?_, Units.ext ?_⟩
  · rw [← Spec.map_comp, ← Spec.map_id]
    congr
    ext x
    exact eval₂_C _ _ x
  · refine congr($(Scheme.ΓSpecIso_inv_naturality l) (T 1)).symm.trans ?_
    change (Scheme.ΓSpecIso K).inv (eval₂ _ _ _) = _
    simp
theorem OMA.solution : type_of% @OMA.S_mo_473289.main := by
  refine fun S U X f _ hf he T x => ⟨fun hx V i g => by rw [← NatTrans.naturality_apply f i.op x, ← he, hx V i g], fun hx V i g => ?_⟩
  have N {Z} (p : Z ⟶ T) h := O hf (x := U.act h (U.F.map p.op x)) (y := U.F.map p.op x) (by rw [he, NatTrans.naturality_apply f p.op x, hx Z p h])
  obtain ⟨W, w, _, e, H⟩ := N i g
  have : Function.Surjective w := fun z => by
    let d := V.fromSpecResidueField z
    obtain ⟨Y, _, p, t, h⟩ := K (V.residueField z)
    obtain ⟨a, _, k⟩ := h 1
    obtain ⟨b, l, m⟩ := h (Units.map d.appTop.hom.toMonoidHom g)⁻¹
    obtain ⟨P, q, _, r, n⟩ := N ((p ≫ d) ≫ i) t
    obtain ⟨Q, s, _, y, o⟩ := N ((p ≫ d) ≫ i) (Units.map (p ≫ d).appTop.hom.toMonoidHom g * t)
    obtain ⟨_, ⟨v, rfl⟩, v', j⟩ := nonempty_preirreducible_inter q.isOpenMap.isOpen_range s.isOpenMap.isOpen_range ⟨_, n _ a default (by
      rw [U.natural, k, U.unit])⟩ ⟨_, o _ b default (by
      rw [U.natural, map_mul, m]
      exact (congrArg (U.act · _) (mul_inv_eq_one.2 (show Units.map (b ≫ p ≫ d).appTop.hom.toMonoidHom g = _ by rw [reassoc_of% l]))).trans (U.unit _))⟩
    obtain ⟨v, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback _ _ j.symm
    have Y := congr(U.F.map (pullback.snd q s).op $y)
    rw [← M, ← M, ← pullback.condition, U.mul, U.natural, M, r, ← M, ← U.natural] at Y
    have := H _ ((pullback.fst q s ≫ q) ≫ p ≫ d) v (by
      rw [M (p ≫ d), U.natural, ← M i, Y]
      simp)
    simpa [d] using this
  have J := (Presieve.isSheafFor_iff_generate _).2 (U.space.1.isSheafFor _ (Precoverage.generate_mem_toGrothendieck ((Scheme.singleton_mem_precoverage_iff @Etale w).2 ⟨this, ‹_›⟩)))
  exact J.isSeparatedFor.ext fun _ _ ⟨⟩ => e
