import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R1

/-!
Pass to a full-dimensional domain and use an auxiliary algebra in which
the parameters form a regular sequence in every order. Only the unpowered
parameters enter the hypotheses. The proof below propagates cancellation
through successive thickenings by powers of individual parameters.
-/

open IsLocalRing

namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R1_H2_R1

section Cancellation

variable {A : Type} [CommRing A] {d : ℕ}

private def generated (x : Fin d → A) (s : Finset (Fin d)) : Ideal A :=
  Ideal.span (x '' (s : Set (Fin d)))

private lemma generated_insert (x : Fin d → A) (i : Fin d) (s : Finset (Fin d)) :
    generated x (insert i s) = Ideal.span {x i} ⊔ generated x s := by
  simp only [generated, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]

private def Cancels (I : Ideal A) (a : A) : Prop :=
  ∀ z, a * z ∈ I → z ∈ I

private lemma split_mem {I : Ideal A} {a z : A} :
    z ∈ I ⊔ Ideal.span {a} ↔ ∃ b : A, z - b * a ∈ I := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
    exact ⟨b, by simpa [mul_comm b a] using hu⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, hb, b * a, Ideal.mem_span_singleton.mpr (dvd_mul_left _ _), sub_add_cancel _ _⟩

/-- Peel off one factor of a parameter, retaining its remaining powers. -/
private lemma peel {I : Ideal A} {a z : A} (ha : Cancels I a) (n : ℕ)
    (h : a * z ∈ I ⊔ Ideal.span {a ^ (n+1)}) :
    z ∈ I ⊔ Ideal.span {a ^ n} := by
  obtain ⟨b, hb⟩ := split_mem.mp h
  refine split_mem.mpr ⟨b, ha _ ?_⟩
  rw [show a * (z - b * a ^ n) = a * z - b * a ^ (n+1) by ring]
  exact hb

private lemma thicken {I : Ideal A} {a b : A} (ha : Cancels I a)
    (hb : Cancels (I ⊔ Ideal.span {a}) b) (n : ℕ) :
    Cancels (I ⊔ Ideal.span {a ^ (n+1)}) b := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    intro z hz
    have hz' : z ∈ I ⊔ Ideal.span {a} :=
      hb _ ((sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr
        (dvd_pow_self a (by omega : n+1+1 ≠ 0))) I : I ⊔ Ideal.span {a ^ (n+1+1)} ≤
          I ⊔ Ideal.span {a}) hz)
    obtain ⟨c, hc⟩ := split_mem.mp hz'
    have hbc : a * (b * c) ∈ I ⊔ Ideal.span {a ^ (n+1+1)} := by
      rw [show a * (b * c) = b * z - b * (z - c * a) by ring]
      exact Ideal.sub_mem _ hz (Ideal.mul_mem_left _ _ ((le_sup_left : I ≤ I ⊔ Ideal.span {a ^ (n+1+1)}) hc))
    have hci := ih c (peel ha (n+1) hbc)
    obtain ⟨v, hv⟩ := split_mem.mp hci
    refine split_mem.mpr ⟨v, ?_⟩
    rw [show z - v * a ^ (n+1+1) = (z - c*a) + a * (c - v * a ^ (n+1)) by ring]
    exact I.add_mem hc (I.mul_mem_left _ hv)

private def RegularOn (I : Ideal A) (x : Fin d → A) (s : Finset (Fin d)) : Prop :=
  ∀ i ∈ s, ∀ u : Finset (Fin d), u ⊆ s → i ∉ u → Cancels (I ⊔ generated x u) (x i)

private lemma regular_step {I : Ideal A} {x : Fin d → A} {s : Finset (Fin d)}
    {j : Fin d} (hj : j ∉ s) (h : RegularOn I x (insert j s)) (t : ℕ) :
    RegularOn (I ⊔ Ideal.span {x j ^ (t+1)}) x s := by
  intro i hi u hu hiu
  have hj' : j ∉ u := fun hju => hj (hu hju)
  have hij : i ≠ j := by rintro rfl; exact hj hi
  have ha := h j (Finset.mem_insert_self _ _) u (hu.trans (Finset.subset_insert _ _)) hj'
  have hb := h i (Finset.mem_insert_of_mem hi) (insert j u)
    (Finset.insert_subset_insert j hu) (by simp [hij, hiu])
  rw [generated_insert, sup_comm (Ideal.span {x j})] at hb
  rw [sup_assoc, sup_comm (Ideal.span _), ← sup_assoc]
  exact thicken ha (by simpa [sup_assoc] using hb) t

private lemma strip_power {I : Ideal A} {a z : A} (ha : Cancels I a) (t : ℕ)
    (h : z * a ^ t ∈ I ⊔ Ideal.span {a ^ (t+1)}) :
    z ∈ I ⊔ Ideal.span {a} := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    apply ih
    apply peel ha (t+1)
    rwa [show a * (z * a ^ t) = z * a ^ (t+1) by ring]

private lemma strip_all {x : Fin d → A} {s : Finset (Fin d)} {I : Ideal A} {z : A}
    (reg : RegularOn I x s) (t : ℕ)
    (h : z * (∏ i ∈ s, x i) ^ t ∈ I ⊔ generated (fun i => x i ^ (t+1)) s) :
    z ∈ I ⊔ generated x s := by
  induction s using Finset.induction_on generalizing I z with
  | empty => simpa [generated] using h
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, mul_pow, ← mul_assoc, generated_insert, ← sup_assoc] at h
    rw [generated_insert, ← sup_assoc]
    have hz := ih (regular_step hj reg t) h
    rw [sup_assoc, sup_comm (Ideal.span _), ← sup_assoc] at hz ⊢
    have hjreg := reg j (Finset.mem_insert_self _ _) s (Finset.subset_insert _ _) hj
    exact strip_power hjreg t hz

end Cancellation

/-- The target algebra may depend on the system of parameters. -/
private def RegularImage {R : Type} [CommRing R] {d : ℕ} (x : Fin d → R) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (f : R →+* A),
    Ideal.span (Set.range (f ∘ x)) ≠ ⊤ ∧
    ∀ i : Fin d, ∀ u : Finset (Fin d), i ∉ u → ∀ z : A,
      f (x i) * z ∈ Ideal.span ((f ∘ x) '' (u : Set (Fin d))) →
      z ∈ Ideal.span ((f ∘ x) '' (u : Set (Fin d)))

section Transport

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

private lemma transport_relation (f : R →+* S) (x : Fin d → R) (t : ℕ)
    (h : (∏ i, x i) ^ t ∈ Ideal.span (Set.range fun i => x i ^ (t+1))) :
    (∏ i, (f ∘ x) i) ^ t ∈ Ideal.span (Set.range fun i => (f ∘ x) i ^ (t+1)) := by
  simpa only [Ideal.map_span, ← Set.range_comp, Function.comp_def, map_pow, map_prod]
    using Ideal.mem_map_of_mem f h

private lemma obstruction {x : Fin d → R} (hx : RegularImage x) (t : ℕ) :
    (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t+1)) := by
  intro h
  obtain ⟨A, _, f, proper, cancel⟩ := hx
  have reg : RegularOn ⊥ (f ∘ x) Finset.univ := by
    intro i _ u _ hi
    rw [bot_sup_eq]
    exact cancel i u hi
  have hm : (1 : A) ∈ (⊥ : Ideal A) ⊔ generated (f ∘ x) Finset.univ := by
    apply strip_all reg t
    simpa [generated] using transport_relation f x t h
  apply proper
  exact (Ideal.eq_top_iff_one _).mpr (by simpa [generated, Function.comp_def] using hm)

variable [IsLocalRing R] [IsLocalRing S]

private lemma transport_parameters (f : R →+* S)
    (hf : Ideal.map f (maximalIdeal R) = maximalIdeal S)
    {x : Fin d → R} (hx : (Ideal.span (Set.range x)).radical = maximalIdeal R) :
    (Ideal.span (Set.range (f ∘ x))).radical = maximalIdeal S := by
  rw [Set.range_comp, ← Ideal.map_span]
  apply le_antisymm
  · have le : Ideal.span (Set.range x) ≤ maximalIdeal R := hx ▸ Ideal.le_radical
    have hm := Ideal.radical_mono ((Ideal.map_mono (f := f) le).trans_eq hf)
    rwa [Ideal.IsPrime.radical (inferInstance : (maximalIdeal S).IsPrime)] at hm
  · rw [← hf, ← hx]
    exact Ideal.map_radical_le f

end Transport

section Dimension

variable {R S : Type} [CommRing R] [CommRing S]

/-- Lift a chain ending at the contraction of Q, one strict inclusion at a time. -/
private lemma lift_height [Algebra R S] [Algebra.HasGoingDown R S] (n : ℕ)
    (p : PrimeSpectrum R) (Q : PrimeSpectrum S)
    (hover : p.asIdeal = Q.asIdeal.under R) (ht : Order.height p = n) :
    (n : ℕ∞) ≤ Order.height Q := by
  induction n generalizing p Q with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at ht
    obtain ⟨q, hq, he⟩ := (Order.height_eq_coe_add_one_iff.mp ht).2.1
    have lt : q.asIdeal < Q.asIdeal.under R := hover ▸ (show q.asIdeal < p.asIdeal from hq)
    obtain ⟨P, le, prime, lies⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt Q.asIdeal lt
    have strict : (⟨P, prime⟩ : PrimeSpectrum S) < Q := by
      apply lt_of_le_of_ne (show (⟨P, prime⟩ : PrimeSpectrum S) ≤ Q from le)
      intro eq
      have e : P = Q.asIdeal := congrArg PrimeSpectrum.asIdeal eq
      exact lt.ne (lies.over.trans (by rw [e]))
    rw [Nat.cast_succ]
    exact (add_le_add_left (ih q ⟨P, prime⟩ lies.over he) 1).trans
      (Order.height_add_one_le strict)

private lemma full_component (R : Type) [CommRing R] [Nontrivial R] {d : ℕ}
    (hd : ringKrullDim R = d) :
    ∃ P : Ideal R, P.IsPrime ∧ ringKrullDim (R ⧸ P) = d := by
  change Order.krullDim (PrimeSpectrum R) = d at hd
  rw [Order.krullDim_eq_iSup_coheight_of_nonempty] at hd
  have e : (⨆ p : PrimeSpectrum R, Order.coheight p) = (d : ℕ∞) := by
    exact WithBot.coe_injective hd
  obtain ⟨p, hp⟩ := ENat.exists_eq_iSup_of_lt_top (e.trans_lt (WithTop.coe_lt_top d))
  refine ⟨p.asIdeal, p.isPrime, ?_⟩
  rw [ringKrullDim_quotient]
  change Order.krullDim (Set.Ici p) = _
  rw [← Order.coheight_eq_krullDim_Ici, hp, hd]

variable [IsLocalRing R] [IsNoetherianRing R]

private lemma parameter_bound {d : ℕ} {x : Fin d → R}
    (hx : (Ideal.span (Set.range x)).radical = maximalIdeal R) :
    ringKrullDim R ≤ d := by
  classical
  have hmin : maximalIdeal R ∈ (Ideal.span (Set.range x)).minimalPrimes := by
    refine ⟨⟨inferInstance, hx ▸ Ideal.le_radical⟩, ?_⟩
    intro J hJ _
    rw [← hx]
    exact (Ideal.radical_mono hJ.2).trans_eq hJ.1.radical
  have h := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range x) hmin
  have hc : (Set.range x).ncard ≤ d := by
    simpa using (Set.ncard_image_le (s := (Set.univ : Set (Fin d))) (f := x))
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr (h.trans (by exact_mod_cast hc))

private lemma max_height (R : Type) [CommRing R] [IsLocalRing R] :
    (↑(Order.height (⟨maximalIdeal R, inferInstance⟩ : PrimeSpectrum R)) : WithBot ℕ∞) =
      ringKrullDim R := by
  change _ = Order.krullDim (PrimeSpectrum R)
  rw [Order.krullDim_eq_iSup_height_of_nonempty]
  apply congrArg
  apply le_antisymm (le_iSup Order.height _)
  exact iSup_le fun p => Order.height_mono (show p ≤
    (⟨maximalIdeal R, inferInstance⟩ : PrimeSpectrum R) from le_maximalIdeal p.isPrime.ne_top)

private lemma completed_dimension [IsNoetherianRing (AdicCompletion (maximalIdeal R) R)]
    {d : ℕ} (hd : ringKrullDim R = d) {x : Fin d → R}
    (hx : (Ideal.span (Set.range x)).radical = maximalIdeal R) :
    ringKrullDim (AdicCompletion (maximalIdeal R) R) = d := by
  let S := AdicCompletion (maximalIdeal R) R
  let f := algebraMap R S
  have hf : Ideal.map f (maximalIdeal R) = maximalIdeal S :=
    AdicCompletion.maximalIdeal_eq_map.symm
  apply le_antisymm (parameter_bound (transport_parameters f hf hx))
  have hm : Order.height (⟨maximalIdeal R, inferInstance⟩ : PrimeSpectrum R) = d :=
    WithBot.coe_injective ((max_height R).trans hd)
  have hq : maximalIdeal R = (maximalIdeal S).under R :=
    (maximalIdeal_comap f).symm
  have h := lift_height d (⟨maximalIdeal R, inferInstance⟩ : PrimeSpectrum R)
    (⟨maximalIdeal S, inferInstance⟩ : PrimeSpectrum S) hq hm
  change (d : WithBot ℕ∞) ≤ ringKrullDim S
  rw [← max_height S]
  exact WithBot.coe_le_coe.mpr h

end Dimension

/-- The quotient of a complete local ring is complete. Lift a compatible
system to the completion of the source, then use completeness there. -/
private lemma quotient_complete {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (P : Ideal R) [IsLocalRing (R ⧸ P)] :
    IsAdicComplete (maximalIdeal (R ⧸ P)) (R ⧸ P) := by
  have e : Ideal.map (algebraMap R (R ⧸ P)) (maximalIdeal R) = maximalIdeal (R ⧸ P) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← e, IsAdicComplete.map_algebraMap_iff]
  refine IsAdicComplete.mk (toIsPrecomplete := ?_)
  apply AdicCompletion.of_surjective_iff.mp
  intro w
  let f := (Ideal.Quotient.mkₐ R P).toLinearMap
  have onto : Function.Surjective f := Ideal.Quotient.mkₐ_surjective R P
  obtain ⟨v, rfl⟩ := AdicCompletion.map_surjective (maximalIdeal R) onto w
  obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) R v
  exact ⟨f a, (AdicCompletion.map_of _ _ _).symm⟩

/-- Noetherianity of the maximal-ideal completion. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    IsNoetherianRing (AdicCompletion (maximalIdeal R) R)

/-- In equal characteristic, realize the given parameters as a permutable
regular sequence in an auxiliary algebra. -/
def H2 : Prop :=
  ∀ (D : Type) [CommRing D] [IsLocalRing D] [IsNoetherianRing D] [IsDomain D]
    [IsAdicComplete (maximalIdeal D) D],
    ringChar D = ringChar (ResidueField D) →
    ∀ d : ℕ, 2 ≤ d → ringKrullDim D = d →
    ∀ x : Fin d → D, (Ideal.span (Set.range x)).radical = maximalIdeal D →
      ∃ (A : Type) (_ : CommRing A) (f : D →+* A),
        Ideal.span (Set.range (f ∘ x)) ≠ ⊤ ∧
        ∀ i : Fin d, ∀ u : Finset (Fin d), i ∉ u → ∀ z : A,
          f (x i) * z ∈ Ideal.span ((f ∘ x) '' (u : Set (Fin d))) →
          z ∈ Ideal.span ((f ∘ x) '' (u : Set (Fin d)))

/-- The regular algebra problem for mixed characteristic complete domains. -/
def H3 : Prop :=
  ∀ (D : Type) [CommRing D] [IsLocalRing D] [IsNoetherianRing D] [IsDomain D]
    [IsAdicComplete (maximalIdeal D) D],
    ringChar D ≠ ringChar (ResidueField D) →
    ∀ d : ℕ, 2 ≤ d → ringKrullDim D = d →
    ∀ x : Fin d → D, (Ideal.span (Set.range x)).radical = maximalIdeal D →
      ∃ (A : Type) (_ : CommRing A) (f : D →+* A),
        Ideal.span (Set.range (f ∘ x)) ≠ ⊤ ∧
        ∀ i : Fin d, ∀ u : Finset (Fin d), i ∉ u → ∀ z : A,
          f (x i) * z ∈ Ideal.span ((f ∘ x) '' (u : Set (Fin d))) →
          z ∈ Ideal.span ((f ∘ x) '' (u : Set (Fin d)))

theorem main : H1 → H2 → H3 →
    OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R1.H2 := by
  intro noeth equal mixed R _ _ _ d hd x hx t hd2 _ bad
  let S := AdicCompletion (maximalIdeal R) R
  let f := algebraMap R S
  let : IsNoetherianRing S := noeth R
  have hf : Ideal.map f (maximalIdeal R) = maximalIdeal S :=
    AdicCompletion.maximalIdeal_eq_map.symm
  have hs := transport_parameters f hf hx
  obtain ⟨P, hp, hdim⟩ := full_component S (completed_dimension hd hx)
  let q := Ideal.Quotient.mk P
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let : IsLocalRing (S ⧸ P) := IsLocalRing.of_surjective' q hq
  let : IsAdicComplete (maximalIdeal (S ⧸ P)) (S ⧸ P) := quotient_complete P
  have hy := transport_parameters q (map_maximalIdeal_of_surjective q hq) hs
  have reg : RegularImage (q ∘ (f ∘ x)) := by
    by_cases hc : ringChar (S ⧸ P) = ringChar (ResidueField (S ⧸ P))
    · exact equal (S ⧸ P) hc d hd2 hdim _ hy
    · exact mixed (S ⧸ P) hc d hd2 hdim _ hy
  exact obstruction reg t (transport_relation q _ t (transport_relation f x t bad))

end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R1_H2_R1
