import OMAStatements.S_mo_481612

-- Source: https://mathoverflow.net/questions/481612
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/767afb02de7714a93b1f35be8d0a614004646331/proofs/mo-481612.lean
-- Background: https://www.math.toronto.edu/sunger/ucla/LogicSummerSchool/ForcingNotes.pdf#page=18

open OMA.S_mo_481612

/-- Count the antichain using its equivalent range of witnesses. -/
theorem transfer {X Y : Type} {A : Set X} (f : A → Y) (hf : Function.Injective f)
    (hc : (Set.range f).Countable) : A.Countable :=
  Set.countable_coe_iff.mp ((Equiv.ofInjective f hf).countable_iff.mpr hc.to_subtype)

theorem OMA.solution : type_of% @OMA.S_mo_481612.main := by
  classical
  intro T _ h hm pred tree _ _
  constructor
  · rintro ⟨P, _, ne, cc, R, mono, down, chain, dense⟩
    obtain ⟨q,t,_,_,ht⟩ := dense ne.some (⟨0, Ordinal.omega_pos 1⟩ : Level)
    refine ⟨{x | ∃ r, R r x}, ⟨t,q,ht⟩, ?_, ?_, ?_⟩
    · rintro x ⟨r,hr⟩ y hy; exact ⟨r, down _ _ _ hy hr⟩
    · rintro x ⟨r,hr⟩ a ha
      obtain ⟨s,y,hs,hy,hy'⟩ := dense r a
      refine ⟨y, ⟨s,hy'⟩, ?_,hy⟩
      rcases chain s x y (mono r s x hs hr) hy' with e|e
      · exact e
      · exact e.eq_or_lt.elim Eq.ge fun g => (not_lt_of_ge ha (hy ▸ hm g)).elim
    · intro A sub anti
      choose f hf using fun x : A => sub x.2
      have bad : Pairwise fun x y : A => ¬ ∃ r, r ≤ f x ∧ r ≤ f y := by
        rintro x y hn ⟨r,hx,hy⟩
        exact anti x.2 y.2 (hn ∘ Subtype.ext)
          (chain r _ _ (mono _ _ _ hx (hf x)) (mono _ _ _ hy (hf y)))
      refine transfer f ?_ (cc _ (Pairwise.range_pairwise bad))
      intro x y e
      by_contra hn
      exact bad hn ⟨f x,le_rfl,e.le⟩
  · rintro ⟨S,ne,down,extn,anti⟩
    -- Stronger conditions are higher nodes. Each asserts its own initial segment.
    refine ⟨OrderDual S, inferInstance, ⟨⟨ne.choose,ne.choose_spec⟩⟩, ?_, (fun p t => t ≤ (p : S).val),
      fun _ _ _ hp ht => ht.trans hp, fun _ _ _ hu ht => hu.trans ht,
      fun _ _ _ => tree _ _ _, ?_⟩
    · intro A hA
      let f (x : A) : T := (x.1 : S).1
      refine transfer f (fun _ _ e => Subtype.ext (Subtype.ext e)) (anti _ ?_ ?_)
      · rintro _ ⟨x,rfl⟩; exact (x.1 : S).2
      · refine Pairwise.range_pairwise ?_
        intro x y hn e
        exact hA x.2 y.2 (hn ∘ Subtype.ext)
          (e.elim (fun g => ⟨y.1,g,le_rfl⟩) fun g => ⟨x.1,le_rfl,g⟩)
    · intro p a
      rcases le_total (h (p : S).val) a with ha|ha
      · obtain ⟨u,hu,hle,he⟩ := extn _ (p : S).2 a ha
        exact ⟨⟨u,hu⟩,u,hle,he,le_rfl⟩
      · obtain ⟨u,⟨hu,he⟩,_⟩ := pred (p : S).val a ha
        exact ⟨p,u,le_rfl,he,hu⟩
