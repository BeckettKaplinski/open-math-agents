import OMAStatements.S_mo_90604

-- L is the disjoint union of L₀ × [0,1) and L₁ × (0,1]; on each fiber L₀ comes before L₁.

abbrev S (c : Set.Icc (0 : ℝ) 1) := {t | t ≠ c}

lemma P {A B L : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace L]
    {f : A → B} (h : IsLocalHomeomorph f) {c} {i : A × S c → L}
    (j : Topology.IsOpenEmbedding i) {p : L → _} (k : p ∘ i = Prod.map f (·.1)) x :
    ∃ e : OpenPartialHomeomorph L _, i x ∈ e.source ∧ p = e :=
  IsLocalHomeomorphOn.of_comp_right (s := .univ) (fun x _ =>
    let ⟨e, a, m⟩ := h x.1
    let ⟨u, b, n⟩ := isOpen_ne.isOpenEmbedding_subtypeVal.isLocalHomeomorph x.2
    ⟨e.prod u, ⟨a, b⟩, k.trans (m ▸ n ▸ rfl)⟩) (fun x _ => j.isLocalHomeomorph x) _ ⟨x, trivial, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_90604.main := by
  intro X A B _ _ _ f g hf hg u v i j
  let p : A × S 1 ⊕ B × S 0 → _ := Sum.elim (Prod.map f (·.1)) (Prod.map g (·.1))
  let O q : LinearOrder {y // p y = q} := .lift' (β := Lex ({y // f y = q.1} ⊕ {y // g y = q.1}))
    (fun
      | ⟨.inl a, h⟩ => .inl ⟨a.1, congr(($h).1)⟩
      | ⟨.inr a, h⟩ => .inr ⟨a.1, congr(($h).1)⟩) (by
    rintro ⟨⟨a, s⟩ | ⟨a, s⟩, h⟩ ⟨⟨b, t⟩ | ⟨b, t⟩, k⟩ ⟨⟩ <;> cases Subtype.ext congr(($(h.trans k.symm)).2) <;> rfl)
  refine ⟨_, inferInstance, p, ?_, fun (x, t) =>
    let ⟨a, m⟩ := u x
    let ⟨b, k⟩ := v x
    if h : t = 1 then ⟨.inr (b, ⟨t, by simp [h]⟩), Prod.ext k rfl⟩ else ⟨.inl (a, ⟨t, h⟩), Prod.ext m rfl⟩,
    O, fun x => ⟨.symm (StrictMono.orderIsoOfSurjective (fun y => ⟨.inl (y, ⟨0, by simp⟩), Prod.ext y.2 rfl⟩) (fun a b => Sum.Lex.inl_lt_inl_iff.2) ?_)⟩,
    fun x => ⟨.symm (StrictMono.orderIsoOfSurjective (fun y => ⟨.inr (y, ⟨1, by simp⟩), Prod.ext y.2 rfl⟩) (fun a b => Sum.Lex.inr_lt_inr_iff.2) ?_)⟩⟩
  · rintro (x | x)
    exacts [P hf .inl rfl x, P hg .inr rfl x]
  all_goals
    rintro ⟨⟨a, t, l⟩ | ⟨a, t, l⟩, ⟨⟩⟩ <;> first | exact ⟨⟨a, rfl⟩, rfl⟩ | cases l rfl
