import OMAStatements.S_mo_334690

-- One substitution lemma B with the relations read off the formulas directly; the definable relations give the Henkin model,
-- and comprehension in a Henkin model gives every first-order instance. The translator is a proof search.
open FirstOrder FirstOrder.Language OMA.S_mo_334690 BoundedFormula

variable {L : FirstOrder.Language.{0, 0}} {M α β : Type} [s : L.Structure M]

lemma A (R) {n} (a : α → M) (b : β → M) (x : Fin n → M) (t) : (translatedTerm t).realize (Sum.elim (Sum.elim a b) x) = @Term.realize (WithPreds L) M (expand s R) _ (Sum.elim b x) t := by
  induction t with
  | var i => cases i <;> rfl
  | func f _ h => exact congrArg (s.funMap f) (funext h)

lemma B (σ : ∀ k : ℕ, ℕ → L.Formula (α ⊕ Fin k)) (a : α → M) (b : β → M) {n} (φ) (x : Fin n → M) : (replace σ φ).Realize (Sum.elim a b) x ↔ @BoundedFormula.Realize (WithPreds L) M (expand s fun k j ↦ {x | (σ k j).Realize (Sum.elim a x)}) β n φ b x := by
  induction φ with
  | rel r =>
    rcases r with r | j
    · exact iff_of_eq (congrArg (s.RelMap r) (funext fun i ↦ A _ a b _ _))
    rw [replace, realize_relabel, realize_subst, Formula.boundedFormula_realize_eq_realize]
    refine iff_of_eq (congrArg _ (funext fun i ↦ ?_))
    cases i
    · rfl
    · exact A _ a b _ _
  | _ => simp_all only [replace, BoundedFormula.Realize, ← A _ a]

lemma C [Nonempty M] (φ : L.Formula α) : M ⊨ close φ ↔ ∀ a : α → M, φ.Realize a := by
  classical
  simp only [close, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel, Function.comp_def, Sum.elim_inr]
  exact ⟨fun h a ↦ (realize_restrictFreeVar (f := id) a fun _ ↦ rfl).1 (h (a ·)), fun h a ↦ (realize_restrictFreeVar (f := id) (Function.extend (·.1) a fun _ ↦ Classical.arbitrary M) fun i ↦ (Subtype.val_injective.extend_apply a _ i).symm).2 (h _)⟩

lemma D (T : L.Theory) (S : (WithPreds L).Theory) : Conservative T S ∧ EffectiveTranslation T S := by
  have H : Conservative T S := fun ψ ↦ by
    refine ⟨fun h ↦ Theory.models_sentence_iff.2 fun N ↦ h N inferInstance _ (fun k ↦ {R | ∃ φ : L.Formula (N ⊕ Fin k), R = {x | φ.Realize (Sum.elim id x)}}) ⟨fun φ h ↦ N.is_model.realize_of_mem φ (.inl h), fun k ↦ ⟨_, ⊥, rfl⟩, fun R h α k φ a ↦ ?_, fun R h φ i ↦ ?_⟩, fun h N _ s D ⟨i, j, k, l⟩ ↦ ?_⟩
    · choose δ h using h
      cases funext₂ h
      refine ⟨.relabel (Sum.elim Sum.inl (Sum.map a id)) (replace δ φ), Set.ext fun x ↦ ?_⟩
      refine (B δ id (Sum.elim a x) φ default).symm.trans (.trans (iff_of_eq (congrArg (Formula.Realize _) (funext fun i ↦ ?_))) Formula.realize_relabel.symm)
      rcases i with _ | _ | _ <;> rfl
    · choose δ h using h
      cases funext₂ h
      exact (B δ id default φ default).1 ((C _).1 (N.is_model.realize_of_mem _ (.inr ⟨φ, i, N, δ, rfl⟩)) _)
    · choose A j using j
      have : N ⊨ firstTheory T S := ⟨by
        rintro ψ (h | ⟨φ, h, α, σ, rfl⟩)
        · exact i ψ h
        refine (C _).2 fun v ↦ ?_
        obtain ⟨a, rfl⟩ : ∃ a, v = Sum.elim a default := ⟨v ∘ .inl, by ext (_ | i); rfl; cases i⟩
        let f : L →ᴸ WithPreds L := ⟨fun _ ↦ id, fun _ ↦ .inl⟩
        let _ : (WithPreds L).Structure N := expand s fun k _ ↦ A k
        have : f.IsExpansionOn N := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
        exact (B σ a default φ default).2 (l _ (fun n i ↦ by
          convert k _ (fun n _ ↦ j n) α n (f.onFormula (σ n i)) a using 1
          ext
          exact (f.realize_onFormula _).symm) φ h)⟩
      exact h.realize_sentence N
  refine ⟨H, fun s k c h i j l ↦ ⟨fun p ↦ (c p : Part ℕ).bind fun c ↦ Nat.rfind fun q ↦ .some (k c q), i.ofOption.bind ((Partrec.rfind h.partrec₂).comp .snd).to₂, fun p c h ↦ ?_⟩⟩
  obtain ⟨q, i⟩ := (j c).2 ((H _).1 (l p c h))
  simp only [h, Part.coe_some, Part.bind_some]
  exact ⟨Nat.rfind_dom.2 ⟨q, by simp [i], fun _ ↦ trivial⟩, fun q h ↦ by simpa using Nat.rfind_spec h⟩

theorem OMA.solution : type_of% @OMA.S_mo_334690.main := ⟨D _ _, D _ _, fun _ ↦ D⟩
