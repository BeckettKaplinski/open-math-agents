import OMAStatements.S_mo_308598_c2

/-! # Proof of `mo-308598-c2`

1. Opening fact: `Module.Finite` makes `Submodule R M` coatomic (via `Submodule.exists_le_of_...`
   or Zorn's lemma directly on proper submodules containing `⊥`).
2. Structural equivalence: direct 5-line arguments between coatoms, finitely generated proper
   quotients, and cofinite generating sets.
3. `ℤ[G]`: `ℚ` with trivial `G`-action (via augmentation `MonoidAlgebra.liftNC`) is countably
   generated (`Set.countable_univ` on `ℚ`) and nontrivial; any maximal proper submodule yields a
   simple quotient `S`, contradicting divisibility of `ℚ` (`(2 : ℤ) • x = 0` vs `2` invertible).
4. Finite `G`: Maschke averaging over `G` turns a `ℂ`-linear retraction onto a nonzero cyclic
   submodule `C = ℂ[G]·m` into a `ℂ[G]`-linear retraction `pavg : M →ₗ[ℂ[G]] C`; pulling back a
   coatom `L` of `C` gives a coatom `L.comap pavg` of `M`.
5. Non-trivial `φ : G →* Multiplicative ℚ`: rescale so `φ(g₀) = 1`; define the unipotent action
   `ρ(q) e_n = ∑_{j ≤ n} C(q, j) e_{n - j}` on `ℕ →₀ ℂ` (group homomorphism by Chu-Vandermonde,
   proved from `Nat.add_choose_eq` via polynomial identity over `ℚ`). The `ℂ[G]`-linear operator
   `T = ρ(1) - id` satisfies `T e_0 = 0`, `T e_{n+1} = e_n` (surjective, locally nilpotent); any
   simple quotient `Q` forces `Tbar` injective and hence `Q = 0` by induction on `n`.
6. Commutative `G`:
   - `(⇐)` Torsion implies every `r ∈ ℂ[G]` sits in `ℂ[H]` for the finite subgroup
     `H = Subgroup.closure r.support`; Maschke averaging produces `s ∈ ℂ[H]` with `r * s * r = r`,
     so `ℂ[G]` is commutative von Neumann regular. By Kaplansky's 5-line idempotent argument,
     every simple module `R ⧸ 𝔪` is injective (extended via Zorn's lemma), so a nonzero map
     `R·m → R ⧸ 𝔪` extends to a surjection `M → R ⧸ 𝔪`, whose kernel is a coatom.
   - `(⇒)` If `g₀` has infinite order, extend `⟨g₀⟩ →+ ℚ` (`g₀ ↦ 1`) to `G →* Multiplicative ℚ`
     using injectivity/divisibility of `ℚ` (Zorn's lemma), then apply (5).
-/

open OMA.S_mo_308598_c2 BigOperators

namespace Mo308598Proof

private theorem fg_has_maximal (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (hfin : Module.Finite R M) (hnt : Nontrivial M) :
    ∃ N : Submodule R M, IsCoatom N := by
  have : IsCoatomic (Submodule R M) := inferInstance
  have hbot : (⊥ : Submodule R M) ≠ ⊤ := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have : x ∈ (⊥ : Submodule R M) := by rw [h]; trivial
    exact hx (Submodule.mem_bot R |>.mp this)
  obtain ⟨N, hN, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R M)).resolve_left hbot
  exact ⟨N, hN⟩

private theorem char_equiv (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (_hnt : Nontrivial M) :
    ((¬ ∃ N : Submodule R M, IsCoatom N) ↔
      ∀ N : Submodule R M, N ≠ ⊤ → ¬ Module.Finite R (M ⧸ N)) ∧
    ((¬ ∃ N : Submodule R M, IsCoatom N) ↔
      ∀ S : Set M, Submodule.span R S = ⊤ →
        ∀ F : Finset M, Submodule.span R (S \ (F : Set M)) = ⊤) := by
  constructor
  · constructor
    · intro hno N hN hfin
      have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
      obtain ⟨K, hK⟩ := fg_has_maximal R (M ⧸ N) hfin inferInstance
      let P : Submodule R M := K.comap N.mkQ
      refine hno ⟨P, ?_, ?_⟩
      · intro htop
        apply hK.1
        ext q
        constructor
        · intro _; trivial
        · intro _
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
          have hx : x ∈ P := by rw [htop]; trivial
          exact hx
      · intro Q hPQ
        have hNQ : N ≤ Q := le_trans (fun x hx => by
          change N.mkQ x ∈ K
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx]
          exact K.zero_mem) hPQ.le
        let K' : Submodule R (M ⧸ N) := Q.map N.mkQ
        have hKK' : K < K' := by
          refine lt_of_le_of_ne ?_ ?_
          · rintro q hq
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
            exact ⟨x, hPQ.le hq, rfl⟩
          · intro heq
            apply hPQ.ne
            ext x
            constructor
            · exact fun hx => hPQ.le hx
            · intro hx
              have : N.mkQ x ∈ K := by rw [heq]; exact ⟨x, hx, rfl⟩
              exact this
        have hK'top : K' = ⊤ := hK.2 K' hKK'
        ext x
        constructor
        · intro _; trivial
        · intro _
          have : N.mkQ x ∈ K' := by rw [hK'top]; trivial
          obtain ⟨y, hy, hyx⟩ := this
          have hsub : x - y ∈ N := by
            rw [← Submodule.Quotient.mk_eq_zero]
            simpa [map_sub, sub_eq_zero] using hyx.symm
          have : x = y + (x - y) := by abel
          rw [this]
          exact Q.add_mem hy (hNQ hsub)
    · intro hno ⟨N, hN⟩
      have hfin : Module.Finite R (M ⧸ N) := by
        obtain ⟨x, hx⟩ : ∃ x : M, x ∉ N := by
          by_contra hall; push Not at hall
          exact hN.1 (eq_top_iff.mpr fun x _ => hall x)
        refine Module.Finite.of_fg_top ?_
        refine ⟨{N.mkQ x}, ?_⟩
        simp only [Finset.coe_singleton]
        let Q := (Submodule.span R {N.mkQ x}).comap N.mkQ
        have hNQ : N < Q := by
          refine lt_of_le_of_ne (fun y hy => by
            show y ∈ Q
            change Submodule.Quotient.mk y ∈ Submodule.span R {N.mkQ x}
            rw [(Submodule.Quotient.mk_eq_zero N).mpr hy]
            exact Submodule.zero_mem _) ?_
          intro heq
          apply hx
          have : x ∈ Q := Submodule.subset_span (Set.mem_singleton (N.mkQ x))
          rwa [← heq] at this
        have hQtop : Q = ⊤ := hN.2 Q hNQ
        ext q
        constructor
        · intro _; trivial
        · intro _
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N q
          have : y ∈ Q := by rw [hQtop]; trivial
          exact this
      exact hno N hN.1 hfin
  · constructor
    · intro hno S hS F
      by_contra hne
      let N := Submodule.span R (S \ (F : Set M))
      have hNne : N ≠ ⊤ := hne
      have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hNne
      have hfin : Module.Finite R (M ⧸ N) := by
        classical
        refine Module.Finite.of_fg_top ⟨F.image N.mkQ, ?_⟩
        rw [Finset.coe_image]
        have hspan_q : ∀ x : M, x ∈ Submodule.span R S →
            N.mkQ x ∈ Submodule.span R (N.mkQ '' (F : Set M)) := by
          intro x hx
          induction hx using Submodule.span_induction with
          | mem y hy =>
            by_cases hF : y ∈ F
            · exact Submodule.subset_span ⟨y, Finset.mem_coe.mpr hF, rfl⟩
            · have hyN : y ∈ N := Submodule.subset_span ⟨hy, hF⟩
              rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hyN]
              exact Submodule.zero_mem _
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add y z _ _ ihy ihz => rw [map_add]; exact Submodule.add_mem _ ihy ihz
          | smul r y _ ihy => rw [map_smul]; exact Submodule.smul_mem _ r ihy
        ext q
        constructor
        · intro _; trivial
        · intro _
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
          exact hspan_q x (by rw [hS]; trivial)
      obtain ⟨K, hK⟩ := fg_has_maximal R (M ⧸ N) hfin inferInstance
      let P : Submodule R M := K.comap N.mkQ
      refine hno ⟨P, ?_, ?_⟩
      · intro htop; apply hK.1
        ext q; constructor
        · intro _; trivial
        · intro _
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
          have : x ∈ P := by rw [htop]; trivial
          exact this
      · intro Q hPQ
        have hNQ : N ≤ Q := le_trans (fun x hx => by
          change N.mkQ x ∈ K
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx]
          exact K.zero_mem) hPQ.le
        let K' : Submodule R (M ⧸ N) := Q.map N.mkQ
        have hKK' : K < K' := lt_of_le_of_ne
          (fun q hq => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
            exact ⟨x, hPQ.le hq, rfl⟩)
          (fun heq => hPQ.ne (by
            ext x; constructor
            · exact fun hx => hPQ.le hx
            · intro hx; exact (show N.mkQ x ∈ K by rw [heq]; exact ⟨x, hx, rfl⟩)))
        have hK'top : K' = ⊤ := hK.2 K' hKK'
        ext x; constructor
        · intro _; trivial
        · intro _
          have : N.mkQ x ∈ K' := by rw [hK'top]; trivial
          obtain ⟨y, hy, hyx⟩ := this
          have hsub : x - y ∈ N := by
            rw [← Submodule.Quotient.mk_eq_zero]
            simpa [map_sub, sub_eq_zero] using hyx.symm
          rw [show x = y + (x - y) by abel]
          exact Q.add_mem hy (hNQ hsub)
    · intro hdel ⟨N, hN⟩
      classical
      obtain ⟨x, hx⟩ : ∃ x : M, x ∉ N := by
        by_contra hall; push Not at hall
        exact hN.1 (eq_top_iff.mpr fun x _ => hall x)
      have hspan : Submodule.span R (insert x (N : Set M)) = ⊤ := by
        have hlt : N < Submodule.span R (insert x (N : Set M)) :=
          lt_of_le_of_ne (fun y hy => Submodule.subset_span (Set.mem_insert_of_mem x hy))
            (fun heq => hx (heq ▸ Submodule.subset_span (Set.mem_insert x _)))
        exact hN.2 _ hlt
      have hrem := hdel (insert x (N : Set M)) hspan {x}
      have hsub : insert x (N : Set M) \ (({x} : Finset M) : Set M) ⊆ (N : Set M) := by
        intro y hy
        simp only [Finset.coe_singleton, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        exact hy.1.resolve_left hy.2
      have hle : Submodule.span R (insert x (N : Set M) \ (({x} : Finset M) : Set M)) ≤ N :=
        Submodule.span_le.mpr hsub
      rw [hrem] at hle
      exact hN.1 (eq_top_iff.mpr hle)

private theorem zg_fails (G : Type) [Group G] :
    ¬ AllCountableHaveMaximal (MonoidAlgebra ℤ G) ∧
    ¬ AllHaveMaximal (MonoidAlgebra ℤ G) := by
  let aug : MonoidAlgebra ℤ G →+* ℤ :=
    (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom
  let : Module (MonoidAlgebra ℤ G) ℚ := Module.compHom ℚ aug
  have hno : ¬ ∃ N : Submodule (MonoidAlgebra ℤ G) ℚ, IsCoatom N := by
    rintro ⟨N, hN⟩
    obtain ⟨q0, hq0⟩ : ∃ q0 : ℚ, q0 ∉ N := by
      by_contra hall; push Not at hall
      exact hN.1 (eq_top_iff.mpr fun x _ => hall x)
    have hsmul_int : ∀ (r : ℤ) (x : ℚ), (MonoidAlgebra.single (1 : G) r) • x = (r : ℚ) * x :=
      fun r x => by
        change aug (MonoidAlgebra.single (1 : G) r) • x = (r : ℚ) * x
        simp [aug, MonoidAlgebra.lift_single, zsmul_eq_mul]
    have hspan_q0 : ∀ x : ℚ, ∃ k : ℤ, x - (k : ℚ) * q0 ∈ N := fun x => by
      let P : Submodule (MonoidAlgebra ℤ G) ℚ :=
        N ⊔ Submodule.span (MonoidAlgebra ℤ G) {q0}
      have hNP : N < P := lt_of_le_of_ne le_sup_left (fun heq => hq0 (by
        rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
      have hPtop : P = ⊤ := hN.2 P hNP
      obtain ⟨y, hyN, z, hz, hyz⟩ := Submodule.mem_sup.mp (show x ∈ P by rw [hPtop]; trivial)
      rw [Submodule.mem_span_singleton] at hz; obtain ⟨r, rfl⟩ := hz
      refine ⟨aug r, ?_⟩
      have hreq : r • q0 = (aug r : ℚ) * q0 := by change aug r • q0 = _; simp [zsmul_eq_mul]
      rw [show x - (aug r : ℚ) * q0 = y by rw [← hreq]; linarith [hyz]]
      exact hyN
    let I : Ideal ℤ :=
      { carrier := {n : ℤ | (n : ℚ) * q0 ∈ N}
        add_mem' := fun {a b} ha hb => by
          change ((a + b : ℤ) : ℚ) * q0 ∈ N
          push_cast; rw [add_mul]; exact N.add_mem ha hb
        zero_mem' := by change (0 : ℚ) * q0 ∈ N; simp
        smul_mem' := fun r {a} ha => by
          change ((r * a : ℤ) : ℚ) * q0 ∈ N
          push_cast; rw [mul_assoc, ← hsmul_int r ((a : ℚ) * q0)]
          exact N.smul_mem _ ha }
    have hI_max : I.IsMaximal := by
      refine Ideal.isMaximal_def.mpr ⟨fun h1 => hq0 (by
        have : (1 : ℤ) ∈ I := h1 ▸ Submodule.mem_top
        simpa [I] using this), fun J hIJ => ?_⟩
      obtain ⟨m, hmJ, hmI⟩ := SetLike.exists_of_lt hIJ
      let P : Submodule (MonoidAlgebra ℤ G) ℚ :=
        N ⊔ Submodule.span (MonoidAlgebra ℤ G) {(m : ℚ) * q0}
      have hNP : N < P := lt_of_le_of_ne le_sup_left (fun heq => hmI (by
        change (m : ℚ) * q0 ∈ N
        rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
      have hPtop : P = ⊤ := hN.2 P hNP
      obtain ⟨y, hyN, z, hz, hyz⟩ := Submodule.mem_sup.mp (show q0 ∈ P by rw [hPtop]; trivial)
      rw [Submodule.mem_span_singleton] at hz; obtain ⟨r, rfl⟩ := hz
      have h1sub : (1 - aug r * m) ∈ I := by
        change ((1 - aug r * m : ℤ) : ℚ) * q0 ∈ N
        have hreq : r • ((m : ℚ) * q0) = (aug r : ℚ) * ((m : ℚ) * q0) := by
          change aug r • ((m : ℚ) * q0) = _; rw [zsmul_eq_mul]
        have : ((1 - aug r * m : ℤ) : ℚ) * q0 = y := by
          push_cast; rw [hreq] at hyz; linarith [hyz]
        rw [this]; exact hyN
      have h1J : (1 : ℤ) ∈ J := by
        rw [show (1 : ℤ) = (1 - aug r * m) + aug r * m by ring]
        exact J.add_mem (hIJ.le h1sub) (J.mul_mem_left (aug r) hmJ)
      exact eq_top_iff.mpr fun k _ => by simpa using J.mul_mem_left k h1J
    have hI_ne_bot : I ≠ ⊥ := by
      intro hbot
      have h2_mem : (2 : ℤ) ∉ I := by rw [hbot]; simp
      have hmax := (Ideal.isMaximal_def.mp hI_max).2 (I ⊔ Ideal.span {(2 : ℤ)})
        (lt_of_le_of_ne le_sup_left (fun heq =>
          h2_mem (heq ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))))
      have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by
        rw [hbot, bot_sup_eq] at hmax; rw [hmax]; trivial
      rw [Ideal.mem_span_singleton] at h1; omega
    obtain ⟨p, hpI, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne_bot
    obtain ⟨k, hk⟩ := hspan_q0 (q0 / (p : ℚ))
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
    have h1 : (p : ℚ) * (q0 / (p : ℚ) - (k : ℚ) * q0) ∈ N := by
      rw [← hsmul_int p]; exact N.smul_mem _ hk
    have h2 : (k : ℚ) * ((p : ℚ) * q0) ∈ N := by
      rw [← hsmul_int k]; exact N.smul_mem _ hpI
    have hq_in : q0 ∈ N := by
      have : q0 = (p : ℚ) * (q0 / (p : ℚ) - (k : ℚ) * q0) + (k : ℚ) * ((p : ℚ) * q0) := by
        field_simp [hpq]; ring
      rw [this]; exact N.add_mem h1 h2
    exact hq0 hq_in
  have hcg : IsCountablyGenerated (MonoidAlgebra ℤ G) ℚ :=
    ⟨Set.univ, Set.to_countable _, eq_top_iff.mpr fun x _ => Submodule.subset_span (Set.mem_univ x)⟩
  exact ⟨fun h => hno (h ℚ inferInstance hcg), fun h => hno (h ℚ inferInstance)⟩

private theorem maschke_retraction {G M : Type} [Group G] [Fintype G]
    [AddCommGroup M] [Module (MonoidAlgebra ℂ G) M]
    (C : Submodule (MonoidAlgebra ℂ G) M) :
    ∃ p : M →ₗ[MonoidAlgebra ℂ G] C, ∀ c : C, p c.val = c := by
  let : Module ℂ M := Module.compHom M (algebraMap ℂ (MonoidAlgebra ℂ G))
  have hsmul_C : ∀ (a : ℂ) (x : M), (algebraMap ℂ (MonoidAlgebra ℂ G) a) • x = a • x :=
    fun _ _ => rfl
  let C_C : Submodule ℂ M :=
    { carrier := (C : Set M)
      add_mem' := fun ha hb => C.add_mem ha hb
      zero_mem' := C.zero_mem
      smul_mem' := fun a _ hx => C.smul_mem (algebraMap ℂ (MonoidAlgebra ℂ G) a) hx }
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl C_C
  let pC : M →ₗ[ℂ] C_C := C_C.projectionOnto W hW
  have hpC_id : ∀ c : C, (pC c.val).val = c.val := fun c =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hW ⟨c.val, c.prop⟩)
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let avgFun : M → C := fun x =>
    (algebraMap ℂ (MonoidAlgebra ℂ G) (Fintype.card G : ℂ)⁻¹) • ∑ g : G,
      (MonoidAlgebra.single g (1 : ℂ)) • (⟨(pC ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • x)).val,
        (pC ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • x)).prop⟩ : C)
  have hsingle_mul : ∀ (g h : G),
      MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.single h (1 : ℂ) =
      MonoidAlgebra.single (g * h) (1 : ℂ) := fun g h => by
    simp [MonoidAlgebra.single_mul_single]
  have havg_val : ∀ x : M, (avgFun x).val =
      (algebraMap ℂ (MonoidAlgebra ℂ G) (Fintype.card G : ℂ)⁻¹) •
      ∑ g : G, (MonoidAlgebra.single g (1 : ℂ)) • (pC ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • x)).val :=
    fun x => by
      dsimp [avgFun]
      change (algebraMap ℂ (MonoidAlgebra ℂ G) (Fintype.card G : ℂ)⁻¹) •
        (∑ g : G, (MonoidAlgebra.single g (1 : ℂ)) • (⟨(pC ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • x)).val,
          (pC ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • x)).prop⟩ : C)).val = _
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
  have havg_add : ∀ x y, avgFun (x + y) = avgFun x + avgFun y := fun x y => by
    apply Subtype.ext
    change (avgFun (x + y)).val = (avgFun x).val + (avgFun y).val
    rw [havg_val, havg_val, havg_val, ← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_add, map_add]
    change (MonoidAlgebra.single g (1 : ℂ)) • ((pC _).val + (pC _).val) = _
    exact smul_add _ _ _
  have havg_C : ∀ (a : ℂ) (x : M),
      avgFun ((algebraMap ℂ (MonoidAlgebra ℂ G) a) • x) =
      (algebraMap ℂ (MonoidAlgebra ℂ G) a) • avgFun x := fun a x => by
    apply Subtype.ext
    change (avgFun _).val = (algebraMap ℂ (MonoidAlgebra ℂ G) a) • (avgFun x).val
    rw [havg_val, havg_val]
    have hterm : ∀ g : G,
        (MonoidAlgebra.single g (1 : ℂ)) •
          (pC ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • ((algebraMap ℂ (MonoidAlgebra ℂ G) a) • x))).val =
        (algebraMap ℂ (MonoidAlgebra ℂ G) a) •
          ((MonoidAlgebra.single g (1 : ℂ)) • (pC ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • x)).val) := fun g => by
      rw [smul_smul, ← Algebra.commutes, ← smul_smul, hsmul_C, map_smul]
      change (MonoidAlgebra.single g (1 : ℂ)) • (a • (pC _).val) = _
      rw [← hsmul_C a (pC _).val, smul_smul, ← Algebra.commutes, ← smul_smul]
    rw [Finset.sum_congr rfl (fun g _ => hterm g), ← Finset.smul_sum, smul_smul, smul_smul,
      ← map_mul, mul_comm, map_mul]
  have havg_g : ∀ (k : G) (x : M),
      avgFun ((MonoidAlgebra.single k (1 : ℂ)) • x) = (MonoidAlgebra.single k (1 : ℂ)) • avgFun x := by
    intro k x
    apply Subtype.ext
    change (avgFun _).val = (MonoidAlgebra.single k (1 : ℂ)) • (avgFun x).val
    rw [havg_val, havg_val]
    have hcomm_inv : (MonoidAlgebra.single k (1 : ℂ)) •
        ((algebraMap ℂ (MonoidAlgebra ℂ G) (Fintype.card G : ℂ)⁻¹) •
          ∑ g : G, (MonoidAlgebra.single g (1 : ℂ)) • (pC ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • x)).val) =
        (algebraMap ℂ (MonoidAlgebra ℂ G) (Fintype.card G : ℂ)⁻¹) •
          ∑ g : G, (MonoidAlgebra.single (k * g) (1 : ℂ)) • (pC ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • x)).val := by
      rw [smul_smul, ← Algebra.commutes, ← smul_smul, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_smul, hsingle_mul]
    rw [hcomm_inv]
    congr 1
    refine (Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun g => ?_).symm
    simp only [Equiv.coe_mulLeft, smul_smul, hsingle_mul]
    congr 2; group
  have havg_smul : ∀ (r : MonoidAlgebra ℂ G) (x : M), avgFun (r • x) = r • avgFun x := by
    intro r x
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      have h0 : avgFun 0 = 0 := by simpa using havg_C 0 0
      simp [h0]
    | add r1 r2 ih1 ih2 => rw [add_smul, havg_add, ih1, ih2, add_smul]
    | single g a =>
      have hs : MonoidAlgebra.single g a = algebraMap ℂ (MonoidAlgebra ℂ G) a * MonoidAlgebra.single g 1 := by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MonoidAlgebra.smul_single,
          smul_eq_mul, mul_one]
      rw [hs, mul_smul, havg_C, havg_g, ← mul_smul]
  refine ⟨⟨⟨avgFun, havg_add⟩, havg_smul⟩, fun c => ?_⟩
  apply Subtype.ext
  change (avgFun c.val).val = c.val
  rw [havg_val]
  have hterm : ∀ g : G,
      (MonoidAlgebra.single g (1 : ℂ)) • (pC ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • c.val)).val = c.val := fun g => by
    have hmem : (MonoidAlgebra.single g⁻¹ (1 : ℂ)) • c.val =
        ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • c).val := rfl
    rw [hmem, hpC_id]
    change (MonoidAlgebra.single g (1 : ℂ)) • ((MonoidAlgebra.single g⁻¹ (1 : ℂ)) • c.val) = c.val
    rw [smul_smul, hsingle_mul, mul_inv_cancel,
      show MonoidAlgebra.single (1 : G) (1 : ℂ) = 1 from rfl, one_smul]
  rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_const, Finset.card_univ]
  rw [show (Fintype.card G) • c.val = (algebraMap ℂ (MonoidAlgebra ℂ G) (Fintype.card G : ℂ)) • c.val by
    rw [hsmul_C, ← Nat.cast_smul_eq_nsmul ℂ]]
  rw [smul_smul, ← map_mul, inv_mul_cancel₀ hcard, map_one, one_smul]

private theorem finite_all_have_maximal (G : Type) [Group G] [Finite G] :
    AllHaveMaximal (MonoidAlgebra ℂ G) := by
  classical
  cases nonempty_fintype G
  intro M _ _ hnt
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let C : Submodule (MonoidAlgebra ℂ G) M := Submodule.span (MonoidAlgebra ℂ G) {m}
  let mC : C := ⟨m, Submodule.subset_span (Set.mem_singleton m)⟩
  have hC_fin : Module.Finite (MonoidAlgebra ℂ G) C :=
    Module.Finite.of_fg_top ⟨{mC}, eq_top_iff.mpr fun c _ => by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp c.prop
      have hc : c = r • mC := Subtype.ext hr.symm
      rw [hc]
      exact Submodule.smul_mem _ r (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self mC)))⟩
  have : Nontrivial C := ⟨⟨mC, 0, fun h => hm (congrArg Subtype.val h)⟩⟩
  obtain ⟨L, hL⟩ := fg_has_maximal (MonoidAlgebra ℂ G) C hC_fin inferInstance
  obtain ⟨p, hp⟩ := maschke_retraction C
  let N : Submodule (MonoidAlgebra ℂ G) M := L.comap p
  refine ⟨N, ?_, ?_⟩
  · intro htop
    apply hL.1
    ext c; constructor
    · intro _; trivial
    · intro _
      have : c.val ∈ N := by rw [htop]; trivial
      change p c.val ∈ L at this
      rwa [hp c] at this
  · intro Q hNQ
    obtain ⟨x, hxQ, hxN⟩ := SetLike.exists_of_lt hNQ
    have hpx_not_L : p x ∉ L := hxN
    have hker_le : x - (p x).val ∈ N := by
      change p (x - (p x).val) ∈ L
      rw [map_sub, hp (p x), sub_self]; exact L.zero_mem
    have hpx_Q : (p x).val ∈ Q := by
      have : (p x).val = x - (x - (p x).val) := by abel
      rw [this]; exact Q.sub_mem hxQ (hNQ.le hker_le)
    let L' : Submodule (MonoidAlgebra ℂ G) C := Q.comap C.subtype
    have hLL' : L < L' := lt_of_le_of_ne
      (fun c hc => hNQ.le (show p c.val ∈ L by rwa [hp c]))
      (fun heq => hpx_not_L (by rw [heq]; exact hpx_Q))
    have hL'top : L' = ⊤ := hL.2 L' hLL'
    ext y; constructor
    · intro _; trivial
    · intro _
      have hpy_Q : (p y).val ∈ Q := by
        have : p y ∈ L' := by rw [hL'top]; trivial
        exact this
      have hky_N : y - (p y).val ∈ N := by
        change p (y - (p y).val) ∈ L
        rw [map_sub, hp (p y), sub_self]; exact L.zero_mem
      rw [show y = (p y).val + (y - (p y).val) by abel]
      exact Q.add_mem hpy_Q (hNQ.le hky_N)

private noncomputable def fallingBinom (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => fallingBinom q k * (q - k) / (k + 1)

private noncomputable def fBPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 => fBPoly k * (Polynomial.X - Polynomial.C (k : ℚ)) * Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹)

private theorem fBPoly_eval (q : ℚ) (k : ℕ) : (fBPoly k).eval q = fallingBinom q k := by
  induction k with
  | zero => simp [fBPoly, fallingBinom]
  | succ k ih =>
    simp [fBPoly, fallingBinom, ih, div_eq_mul_inv]

private theorem fallingBinom_nat (m k : ℕ) : fallingBinom (m : ℚ) k = (m.choose k : ℚ) := by
  induction k with
  | zero => simp [fallingBinom]
  | succ k ih =>
    dsimp [fallingBinom]
    rw [ih]
    have h := Nat.choose_succ_right_eq m k
    have hq : ((m.choose (k + 1) : ℕ) : ℚ) * (k + 1 : ℚ) = (m.choose k : ℚ) * (m - k : ℚ) := by
      have : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) := h
      by_cases hkm : k ≤ m
      · have hsub : ((m - k : ℕ) : ℚ) = (m : ℚ) - (k : ℚ) := Nat.cast_sub hkm
        rw [← hsub]; exact_mod_cast this
      · push Not at hkm
        rw [Nat.choose_eq_zero_of_lt (by omega : m < k + 1), Nat.choose_eq_zero_of_lt hkm]
        simp
    have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
    exact (eq_div_iff hk1).mpr hq |>.symm

private theorem fallingBinom_vandermonde (q r : ℚ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), fallingBinom q j * fallingBinom r (n - j) =
      fallingBinom (q + r) n := by
  have hnat_all : ∀ (a b k : ℕ),
      ∑ j ∈ Finset.range (k + 1), a.choose j * b.choose (k - j) = (a + b).choose k := by
    intro a
    induction a with
    | zero =>
      intro b k
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0; cases j <;> simp_all
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h
    | succ a ih =>
      intro b k
      cases k with
      | zero => simp
      | succ k =>
        rw [show a + 1 + b = (a + b) + 1 by omega, Nat.choose_succ_succ (a + b) k, ← ih b k, ← ih b (k + 1)]
        rw [Finset.sum_range_succ' (fun j => (a + 1).choose j * b.choose (k + 1 - j))]
        simp only [Nat.choose_zero_right, one_mul, Nat.choose_succ_succ, add_mul,
          Finset.sum_add_distrib, Nat.succ_sub_succ_eq_sub]
        have h2 : ∑ j ∈ Finset.range (k + 2), a.choose j * b.choose (k + 1 - j) =
            (∑ x ∈ Finset.range (k + 1), a.choose (x + 1) * b.choose (k - x)) + b.choose (k + 1) := by
          rw [Finset.sum_range_succ' (fun j => a.choose j * b.choose (k + 1 - j))]
          simp only [Nat.choose_zero_right, one_mul, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [h2]; abel
  have hnat : ∀ (a b : ℕ),
      ∑ j ∈ Finset.range (n + 1), fallingBinom (a : ℚ) j * fallingBinom (b : ℚ) (n - j) =
        fallingBinom ((a + b : ℕ) : ℚ) n := by
    intro a b
    simp_rw [fallingBinom_nat]
    exact_mod_cast hnat_all a b n
  have hpoly_nat : ∀ (a : ℕ) (r : ℚ),
      ∑ j ∈ Finset.range (n + 1), fallingBinom (a : ℚ) j * fallingBinom r (n - j) =
        fallingBinom ((a : ℚ) + r) n := by
    intro a r
    let P : Polynomial ℚ := ∑ j ∈ Finset.range (n + 1), Polynomial.C (fallingBinom (a : ℚ) j) * fBPoly (n - j)
    let Q : Polynomial ℚ := (fBPoly n).comp (Polynomial.C (a : ℚ) + Polynomial.X)
    have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q (Set.infinite_of_injective_forall_mem
      (f := fun b : ℕ => (b : ℚ)) Nat.cast_injective (fun b => by
        simp only [Set.mem_ofPred_eq, P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, fBPoly_eval]
        simpa [Nat.cast_add] using hnat a b))
    have := congrArg (Polynomial.eval r) hPQ
    simpa only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, fBPoly_eval] using this
  let P2 : Polynomial ℚ := ∑ j ∈ Finset.range (n + 1), fBPoly j * Polynomial.C (fallingBinom r (n - j))
  let Q2 : Polynomial ℚ := (fBPoly n).comp (Polynomial.X + Polynomial.C r)
  have hPQ2 : P2 = Q2 := Polynomial.eq_of_infinite_eval_eq P2 Q2 (Set.infinite_of_injective_forall_mem
    (f := fun a : ℕ => (a : ℚ)) Nat.cast_injective (fun a => by
      simp only [Set.mem_ofPred_eq, P2, Q2, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, fBPoly_eval]
      exact hpoly_nat a r))
  have := congrArg (Polynomial.eval q) hPQ2
  simpa only [P2, Q2, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, fBPoly_eval] using this

private noncomputable def shiftOp (q : ℚ) : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ (fun n : ℕ => LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ)
    (∑ j ∈ Finset.range (n + 1), Finsupp.single (n - j) ((fallingBinom q j : ℚ) : ℂ)))

private theorem shiftOp_single (q : ℚ) (n : ℕ) :
    shiftOp q (Finsupp.single n 1) =
      ∑ j ∈ Finset.range (n + 1), Finsupp.single (n - j) ((fallingBinom q j : ℚ) : ℂ) := by
  simp [shiftOp]

private theorem shiftOp_zero : shiftOp 0 = 1 := by
  apply Finsupp.lhom_ext'
  intro n; apply LinearMap.ext_ring
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.one_apply, shiftOp_single]
  have hz_all : ∀ k : ℕ, fallingBinom 0 (k + 1) = 0 := fun k => by
    induction k with
    | zero => simp [fallingBinom]
    | succ k ih =>
      change fallingBinom 0 (k + 1) * (0 - ↑(k + 1)) / (↑(k + 1) + 1) = 0
      rw [ih, zero_mul, zero_div]
  rw [Finset.sum_eq_single 0]
  · simp [fallingBinom]
  · intro j _ hj0
    cases j with
    | zero => exact absurd rfl hj0
    | succ k => simp [hz_all k]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h

private theorem shiftOp_add (q r : ℚ) : shiftOp (q + r) = shiftOp q * shiftOp r := by
  apply Finsupp.lhom_ext'
  intro n; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply, shiftOp_single, map_sum]
  have hrhs : ∑ j ∈ Finset.range (n + 1),
      shiftOp q (Finsupp.single (n - j) ((fallingBinom r j : ℚ) : ℂ)) =
      ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - j + 1),
        Finsupp.single (n - j - i) ((fallingBinom q i * fallingBinom r j : ℚ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have : Finsupp.single (n - j) ((fallingBinom r j : ℚ) : ℂ) =
        ((fallingBinom r j : ℚ) : ℂ) • Finsupp.single (n - j) (1 : ℂ) := by
      simp [Finsupp.smul_single]
    rw [this, map_smul, shiftOp_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finsupp.smul_single, mul_comm]
  rw [hrhs]
  ext m
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  by_cases hm : m ≤ n
  · rw [Finset.sum_eq_single (n - m)]
    · rw [if_pos (by omega)]
      have hl : ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - j + 1),
          (if n - j - i = m then ((fallingBinom q i * fallingBinom r j : ℚ) : ℂ) else 0) =
          ∑ j ∈ Finset.range (n - m + 1),
            ((fallingBinom q (n - m - j) * fallingBinom r j : ℚ) : ℂ) := by
        have hinner : ∀ j ∈ Finset.range (n + 1),
            ∑ i ∈ Finset.range (n - j + 1),
              (if n - j - i = m then ((fallingBinom q i * fallingBinom r j : ℚ) : ℂ) else 0) =
            if j ≤ n - m then ((fallingBinom q (n - m - j) * fallingBinom r j : ℚ) : ℂ) else 0 := by
          intro j hj
          have hj' := Finset.mem_range.mp hj
          by_cases hle : j ≤ n - m
          · rw [if_pos hle, Finset.sum_eq_single (n - m - j)]
            · rw [if_pos (by omega)]
            · intro i hi hne
              have hi' := Finset.mem_range.mp hi
              rw [if_neg]; omega
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [if_neg hle]
            exact Finset.sum_eq_zero fun i hi => by
              have hi' := Finset.mem_range.mp hi
              rw [if_neg]; omega
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hl, ← Rat.cast_sum, ← fallingBinom_vandermonde q r (n - m)]
      congr 1
      refine Finset.sum_nbij (fun j => n - m - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro j1 hj1 j2 hj2 heq'
        have h1 := Finset.mem_range.mp hj1; have h2 := Finset.mem_range.mp hj2
        dsimp only at heq'; omega
      · intro k hk
        have h := Finset.mem_range.mp hk
        exact ⟨n - m - k, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro j hj
        have := Finset.mem_range.mp hj
        rw [show n - m - (n - m - j) = j by omega]
    · intro k hk hne
      have := Finset.mem_range.mp hk
      rw [if_neg]; omega
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero (fun k hk => by rw [if_neg]; omega)]
    rw [Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun i _ => by rw [if_neg]; omega))]

private theorem prufer_no_maximal (G : Type) [Group G] (φ : G →* Multiplicative ℚ)
    (hnt : ∃ g : G, φ g ≠ 1) :
    ¬ AllCountableHaveMaximal (MonoidAlgebra ℂ G) := by
  obtain ⟨g0, hg0⟩ := hnt
  let q0 : ℚ := Multiplicative.toAdd (φ g0)
  have hq0 : q0 ≠ 0 := by
    intro h; apply hg0
    exact Multiplicative.toAdd.injective (by simpa [q0] using h)
  let ψ : G → ℚ := fun g => q0⁻¹ * Multiplicative.toAdd (φ g)
  have hψ_one : ψ 1 = 0 := by simp [ψ]
  have hψ_mul : ∀ g h, ψ (g * h) = ψ g + ψ h := fun g h => by
    dsimp [ψ]; rw [map_mul, toAdd_mul, mul_add]
  have hψ_g0 : ψ g0 = 1 := by dsimp [ψ]; exact inv_mul_cancel₀ hq0
  let ρMon : G →* Module.End ℂ (ℕ →₀ ℂ) :=
    { toFun := fun g => shiftOp (ψ g)
      map_one' := by rw [hψ_one, shiftOp_zero]
      map_mul' := fun g h => by rw [hψ_mul, shiftOp_add] }
  let ρAlg : MonoidAlgebra ℂ G →ₐ[ℂ] Module.End ℂ (ℕ →₀ ℂ) :=
    MonoidAlgebra.lift ℂ (Module.End ℂ (ℕ →₀ ℂ)) G ρMon
  let : Module (MonoidAlgebra ℂ G) (ℕ →₀ ℂ) := Module.compHom (ℕ →₀ ℂ) ρAlg.toRingHom
  have hntM : Nontrivial (ℕ →₀ ℂ) := ⟨⟨Finsupp.single 0 1, 0, fun h => by
    have := congrArg (fun f : ℕ →₀ ℂ => f 0) h; simp at this⟩⟩
  have hcgM : IsCountablyGenerated (MonoidAlgebra ℂ G) (ℕ →₀ ℂ) := by
    refine ⟨Set.range (fun n : ℕ => Finsupp.single n (1 : ℂ)), Set.countable_range _, ?_⟩
    have hmem : ∀ x : ℕ →₀ ℂ,
        x ∈ Submodule.span (MonoidAlgebra ℂ G) (Set.range (fun n : ℕ => Finsupp.single n (1 : ℂ))) := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => exact Submodule.zero_mem _
      | add x y ihx ihy => exact Submodule.add_mem _ ihx ihy
      | single n c =>
        have : Finsupp.single n c = (algebraMap ℂ (MonoidAlgebra ℂ G) c) • Finsupp.single n (1 : ℂ) := by
          change Finsupp.single n c = (ρAlg (algebraMap ℂ _ c)) (Finsupp.single n 1)
          rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
            Module.End.one_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    exact eq_top_iff.mpr fun x _ => hmem x
  intro hall
  obtain ⟨N, hN⟩ := hall (ℕ →₀ ℂ) hntM hcgM
  -- Operator T = shiftOp 1 - 1 commutes with every ρAlg r, is surjective, and satisfies T e_0 = 0, T e_{n+1} = e_n
  let T : (ℕ →₀ ℂ) →ₗ[MonoidAlgebra ℂ G] (ℕ →₀ ℂ) :=
    { toFun := fun x => (shiftOp 1 - 1) x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => by
        change (shiftOp 1 - 1) (ρAlg r x) = ρAlg r ((shiftOp 1 - 1) x)
        have hcomm : ∀ g : G, (shiftOp 1 - 1) * ρMon g = ρMon g * (shiftOp 1 - 1) := fun g => by
          apply LinearMap.ext; intro y
          have h1 := congrArg (fun f : Module.End ℂ (ℕ →₀ ℂ) => f y) (shiftOp_add 1 (ψ g))
          have h2 := congrArg (fun f : Module.End ℂ (ℕ →₀ ℂ) => f y) (shiftOp_add (ψ g) 1)
          simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub] at h1 h2 ⊢
          change shiftOp 1 (shiftOp (ψ g) y) - shiftOp (ψ g) y = shiftOp (ψ g) (shiftOp 1 y) - shiftOp (ψ g) y
          rw [← h1, ← h2, add_comm]
        have hcomm_r : ∀ s : MonoidAlgebra ℂ G, (shiftOp 1 - 1) * ρAlg s = ρAlg s * (shiftOp 1 - 1) := by
          intro s
          induction s using MonoidAlgebra.induction_linear with
          | zero => simp
          | add s1 s2 ih1 ih2 => rw [map_add, mul_add, add_mul, ih1, ih2]
          | single g c =>
            have hs : MonoidAlgebra.single g c = algebraMap ℂ _ c * MonoidAlgebra.single g 1 := by
              rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MonoidAlgebra.smul_single,
                smul_eq_mul, mul_one]
            rw [hs, map_mul, AlgHom.commutes, show ρAlg (MonoidAlgebra.single g 1) = ρMon g by
              simp [ρAlg, MonoidAlgebra.lift_single]]
            have hsc : ∀ (u : Module.End ℂ (ℕ →₀ ℂ)),
                (shiftOp 1 - 1) * (algebraMap ℂ _ c * u) = algebraMap ℂ _ c * ((shiftOp 1 - 1) * u) := by
              intro u; ext y; simp [Algebra.algebraMap_eq_smul_one]
            rw [hsc, hcomm g, mul_assoc]
        exact congrArg (fun f : Module.End ℂ (ℕ →₀ ℂ) => f x) (hcomm_r r) }
  have hT_zero : T (Finsupp.single 0 1) = 0 := by
    change shiftOp 1 (Finsupp.single 0 1) - Finsupp.single 0 1 = 0
    rw [shiftOp_single]; simp [fallingBinom]
  have hT_succ : ∀ n : ℕ, T (Finsupp.single (n + 1) 1) = Finsupp.single n 1 := fun n => by
    change shiftOp 1 (Finsupp.single (n + 1) 1) - Finsupp.single (n + 1) 1 = Finsupp.single n 1
    rw [shiftOp_single, Finset.sum_range_succ', Finset.sum_range_succ']
    have hz_all : ∀ k : ℕ, fallingBinom 1 (k + 2) = 0 := fun k => by
      induction k with
      | zero => norm_num [fallingBinom]
      | succ k ih =>
        change fallingBinom 1 (k + 2) * (1 - ↑(k + 2)) / (↑(k + 2) + 1) = 0
        rw [ih, zero_mul, zero_div]
    have hrest : ∑ k ∈ Finset.range n,
        Finsupp.single (n + 1 - (k + 1 + 1)) ((fallingBinom 1 (k + 1 + 1) : ℚ) : ℂ) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hz_all k]
    rw [hrest]; simp [fallingBinom]
  have hT_surj : Function.Surjective T := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero T⟩
    | add x y ihx ihy =>
      obtain ⟨ax, hax⟩ := ihx; obtain ⟨ay, hay⟩ := ihy
      exact ⟨ax + ay, by rw [map_add, hax, hay]⟩
    | single n c =>
      refine ⟨(algebraMap ℂ (MonoidAlgebra ℂ G) c) • Finsupp.single (n + 1) 1, ?_⟩
      rw [map_smul, hT_succ]
      change (ρAlg (algebraMap ℂ _ c)) (Finsupp.single n 1) = Finsupp.single n c
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Module.End.one_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  -- Push T down to the simple quotient Q = M / N
  have hT_mem : ∀ x ∈ N, T x ∈ N := fun x hx => by
    have hTeq : T x = (MonoidAlgebra.single g0 (1 : ℂ) - 1) • x := by
      change (shiftOp 1 - 1) x = (ρAlg (MonoidAlgebra.single g0 1 - 1)) x
      rw [map_sub, map_one, show ρAlg (MonoidAlgebra.single g0 1) = shiftOp 1 by
        simp [ρAlg, ρMon, MonoidAlgebra.lift_single, hψ_g0]]
    rw [hTeq]; exact N.smul_mem _ hx
  let Tbar : ((ℕ →₀ ℂ) ⧸ N) →ₗ[MonoidAlgebra ℂ G] ((ℕ →₀ ℂ) ⧸ N) :=
    Submodule.mapQ N N T hT_mem
  have hTbar_surj : Function.Surjective Tbar := fun q => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N q
    obtain ⟨x, hx⟩ := hT_surj y
    exact ⟨N.mkQ x, by change N.mkQ (T x) = N.mkQ y; rw [hx]⟩
  have : Nontrivial ((ℕ →₀ ℂ) ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN.1
  have hker_ne_top : LinearMap.ker Tbar ≠ ⊤ := by
    intro htop
    obtain ⟨q, hq⟩ := exists_ne (0 : (ℕ →₀ ℂ) ⧸ N)
    obtain ⟨p, hp⟩ := hTbar_surj q
    have : p ∈ LinearMap.ker Tbar := by rw [htop]; trivial
    exact hq (by rw [← hp]; exact this)
  have hker_bot : LinearMap.ker Tbar = ⊥ := by
    let P := (LinearMap.ker Tbar).comap N.mkQ
    have hNP : N ≤ P := fun x hx => by
      change Tbar (N.mkQ x) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]
    have hPne : P ≠ ⊤ := fun htop => hker_ne_top (by
      ext q; constructor
      · intro _; trivial
      · intro _
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
        exact (show x ∈ P by rw [htop]; trivial))
    have hPeq : P = N := by
      rcases eq_or_lt_of_le hNP with h | h
      · exact h.symm
      · exact absurd (hN.2 P h) hPne
    ext q; constructor
    · intro hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      have : x ∈ N := by rw [← hPeq]; exact hq
      exact (Submodule.Quotient.mk_eq_zero N).mpr this
    · intro hq; simp only [Submodule.mem_bot] at hq; rw [hq]; exact map_zero Tbar
  have hall_zero : ∀ n : ℕ, Finsupp.single n (1 : ℂ) ∈ N := by
    intro n
    induction n with
    | zero =>
      have : N.mkQ (Finsupp.single 0 1) ∈ LinearMap.ker Tbar := by
        change N.mkQ (T (Finsupp.single 0 1)) = 0; rw [hT_zero, map_zero]
      rw [hker_bot, Submodule.mem_bot] at this
      exact (Submodule.Quotient.mk_eq_zero N).mp this
    | succ n ih =>
      have : N.mkQ (Finsupp.single (n + 1) 1) ∈ LinearMap.ker Tbar := by
        change N.mkQ (T (Finsupp.single (n + 1) 1)) = 0
        rw [hT_succ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr ih]
      rw [hker_bot, Submodule.mem_bot] at this
      exact (Submodule.Quotient.mk_eq_zero N).mp this
  have hmemN : ∀ x : ℕ →₀ ℂ, x ∈ N := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => exact N.zero_mem
    | add x y ihx ihy => exact N.add_mem ihx ihy
    | single n c =>
      have : Finsupp.single n c = (algebraMap ℂ (MonoidAlgebra ℂ G) c) • Finsupp.single n (1 : ℂ) := by
        change Finsupp.single n c = (ρAlg (algebraMap ℂ _ c)) (Finsupp.single n 1)
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
          Module.End.one_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this]; exact N.smul_mem _ (hall_zero n)
  exact hN.1 (eq_top_iff.mpr fun x _ => hmemN x)

private theorem vnr_all_have_maximal (R : Type) [CommRing R]
    (hvnr : ∀ r : R, ∃ s : R, r * s * r = r) : AllHaveMaximal R := by
  intro M _ _ hnt
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let C : Submodule R M := Submodule.span R {m}
  let mC : C := ⟨m, Submodule.subset_span (Set.mem_singleton m)⟩
  have : Nontrivial C := ⟨⟨mC, 0, fun h => hm (congrArg Subtype.val h)⟩⟩
  have hC_fin : Module.Finite R C := Module.Finite.of_fg_top ⟨{mC}, eq_top_iff.mpr fun c _ => by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp c.prop
    have hc : c = r • mC := Subtype.ext hr.symm
    rw [hc]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self mC)))⟩
  obtain ⟨L, hL⟩ := fg_has_maximal R C hC_fin inferInstance
  -- Map R →ₗ[R] C / L via r ↦ (r • m) mod L; its kernel is a maximal ideal 𝔪
  let φ0 : R →ₗ[R] (C ⧸ L) := L.mkQ.comp (LinearMap.toSpanSingleton R C mC)
  let 𝔪 : Ideal R := LinearMap.ker φ0
  have hsurj : Function.Surjective φ0 := fun q => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective L q
    rw [Submodule.mem_span_singleton] at hx; obtain ⟨r, rfl⟩ := hx
    exact ⟨r, rfl⟩
  have : 𝔪.IsMaximal := by
    refine Ideal.isMaximal_def.mpr ⟨fun h1 => ?_, fun J hJ => ?_⟩
    · have h1m : (1 : R) ∈ 𝔪 := h1 ▸ Submodule.mem_top
      have hLtop : L = ⊤ := by
        ext c; constructor
        · intro _; trivial
        · intro _
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp c.prop
          have h1L : mC ∈ L :=
            (Submodule.Quotient.mk_eq_zero L).mp (show (Submodule.Quotient.mk mC : C ⧸ L) = 0 by
              have : φ0 1 = 0 := h1m
              simpa [φ0] using this)
          have hc : c = r • mC := Subtype.ext hr.symm
          rw [hc]
          exact L.smul_mem r h1L
      exact hL.1 hLtop
    · obtain ⟨a, haJ, ha𝔪⟩ := SetLike.exists_of_lt hJ
      have hφa : φ0 a ≠ 0 := ha𝔪
      have hspan : Submodule.span R {φ0 a} = ⊤ := by
        let P := (Submodule.span R {φ0 a}).comap L.mkQ
        have hLP : L < P := lt_of_le_of_ne (fun c hc => by
          show c ∈ P
          change Submodule.Quotient.mk c ∈ Submodule.span R {φ0 a}
          rw [(Submodule.Quotient.mk_eq_zero L).mpr hc]
          exact Submodule.zero_mem _)
          (fun heq => by
            have : a • mC ∈ P :=
              Submodule.subset_span (Set.mem_singleton (φ0 a))
            rw [← heq] at this
            exact hφa ((Submodule.Quotient.mk_eq_zero L).mpr this))
        have hPtop : P = ⊤ := hL.2 P hLP
        ext q; constructor
        · intro _; trivial
        · intro _; obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective L q
          exact (show c ∈ P by rw [hPtop]; trivial)
      have h1_mem : φ0 1 ∈ Submodule.span R {φ0 a} := by rw [hspan]; trivial
      rw [Submodule.mem_span_singleton] at h1_mem
      obtain ⟨r, hr⟩ := h1_mem
      have hsub : 1 - r * a ∈ 𝔪 := by
        change φ0 (1 - r * a) = 0
        rw [map_sub, show r * a = r • a from rfl, map_smul, hr, sub_self]
      have h1J : (1 : R) ∈ J := by
        rw [show (1 : R) = (1 - r * a) + r * a by ring]
        exact J.add_mem (hJ.le hsub) (J.mul_mem_left r haJ)
      exact eq_top_iff.mpr fun x _ => by simpa using J.mul_mem_left x h1J
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let e_quot : (R ⧸ 𝔪) ≃ₗ[R] (C ⧸ L) := LinearMap.quotKerEquivOfSurjective φ0 hsurj
  let f0 : C →ₗ[R] (R ⧸ 𝔪) := e_quot.symm.toLinearMap.comp L.mkQ
  -- Kaplansky extension: every R-linear map g : I →ₗ[R] R ⧸ 𝔪 extends to R →ₗ[R] R ⧸ 𝔪
  have hkap : ∀ (I : Ideal R) (g : I →ₗ[R] (R ⧸ 𝔪)), ∃ h : R →ₗ[R] (R ⧸ 𝔪), ∀ x : I, h x.val = g x := by
    intro I g
    by_cases hz : ∀ x : I, g x = 0
    · exact ⟨0, fun x => (hz x).symm⟩
    · push Not at hz
      obtain ⟨⟨a, haI⟩, hga⟩ := hz
      obtain ⟨b, haba⟩ := hvnr a
      let e : R := a * b
      have heI : e ∈ I := I.mul_mem_right b haI
      have he2 : e * e = e := by dsimp [e]; linear_combination b * haba
      have hea : e * a = a := by dsimp [e]; linear_combination haba
      have hqe_ne : Ideal.Quotient.mk 𝔪 e ≠ 0 := by
        intro h0
        apply hga
        have : e • g ⟨a, haI⟩ = g ⟨a, haI⟩ := by
          rw [← map_smul]; congr 1; exact Subtype.ext hea
        rw [← this]
        change Ideal.Quotient.mk 𝔪 e * g ⟨a, haI⟩ = 0
        rw [h0, zero_mul]
      have hqe1 : Ideal.Quotient.mk 𝔪 e = 1 := by
        have hsq : Ideal.Quotient.mk 𝔪 e * Ideal.Quotient.mk 𝔪 e = Ideal.Quotient.mk 𝔪 e := by
          rw [← map_mul, he2]
        exact mul_left_cancel₀ hqe_ne (by rw [hsq, mul_one])
      refine ⟨LinearMap.toSpanSingleton R (R ⧸ 𝔪) (g ⟨e, heI⟩), fun ⟨x, hxI⟩ => ?_⟩
      change Ideal.Quotient.mk 𝔪 x * g ⟨e, heI⟩ = g ⟨x, hxI⟩
      let z : R := x - e * x
      have hzI : z ∈ I := I.sub_mem hxI (I.mul_mem_left e hxI)
      obtain ⟨c, hzcz⟩ := hvnr z
      let e' : R := z * c
      have he'I : e' ∈ I := I.mul_mem_right c hzI
      have hez : e * z = 0 := by dsimp [z]; rw [mul_sub, ← mul_assoc, he2, sub_self]
      have hee' : e * e' = 0 := by dsimp [e']; rw [← mul_assoc, hez, zero_mul]
      have hqe'0 : Ideal.Quotient.mk 𝔪 e' = 0 := by
        have : Ideal.Quotient.mk 𝔪 e * Ideal.Quotient.mk 𝔪 e' = 0 := by rw [← map_mul, hee', map_zero]
        rwa [hqe1, one_mul] at this
      have hgz0 : g ⟨z, hzI⟩ = 0 := by
        have he'z : e' * z = z := by dsimp [e']; linear_combination hzcz
        have : e' • g ⟨z, hzI⟩ = g ⟨z, hzI⟩ := by rw [← map_smul]; congr 1; exact Subtype.ext he'z
        rw [← this]; change Ideal.Quotient.mk 𝔪 e' * g ⟨z, hzI⟩ = 0; rw [hqe'0, zero_mul]
      have hxeq : (⟨x, hxI⟩ : I) = x • ⟨e, heI⟩ + ⟨z, hzI⟩ := Subtype.ext (by dsimp [z]; ring)
      rw [hxeq, map_add, map_smul, hgz0, add_zero]; rfl
  -- Zorn extension of (C, f0) to (⊤, F)
  let S : Set (Σ P : Submodule R M, P →ₗ[R] (R ⧸ 𝔪)) :=
    {t | ∃ hCP : C ≤ t.1, ∀ c : C, t.2 ⟨c.val, hCP c.prop⟩ = f0 c}
  let : PartialOrder (Σ P : Submodule R M, P →ₗ[R] (R ⧸ 𝔪)) :=
    { le := fun a b => ∃ h : a.1 ≤ b.1, ∀ x : a.1, b.2 ⟨x.val, h x.prop⟩ = a.2 x
      le_refl := fun a => ⟨le_rfl, fun _ => rfl⟩
      le_trans := fun a b c ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨le_trans h1 h2, fun x => (e2 ⟨x.val, h1 x.prop⟩).trans (e1 x)⟩
      le_antisymm := fun a b ⟨h1, e1⟩ ⟨h2, _⟩ => by
        cases a with | mk P f => cases b with | mk Q g =>
        have hPQ : P = Q := le_antisymm h1 h2
        subst hPQ
        congr 1; exact LinearMap.ext fun x => (e1 x).symm }
  obtain ⟨⟨P, f⟩, hPf_mem, hPf_max⟩ := zorn_le_nonempty₀ S (by
    intro c hcS hchain a0 ha0
    let U : Submodule R M := ⨆ t ∈ c, t.1
    have hU_mem : ∀ x ∈ U, ∃ t ∈ c, x ∈ t.1 := fun x hx => by
      have : ∀ t ∈ c, ∀ s ∈ c, t.1 ≤ s.1 ∨ s.1 ≤ t.1 := fun t ht s hs => by
        rcases hchain.total ht hs with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      let W : Submodule R M :=
        { carrier := {y | ∃ t ∈ c, y ∈ t.1}
          zero_mem' := ⟨a0, ha0, a0.1.zero_mem⟩
          add_mem' := fun {y z} ⟨ty, hty, hy⟩ ⟨tz, htz, hz⟩ => by
            rcases hchain.total hty htz with ⟨h, _⟩ | ⟨h, _⟩
            · exact ⟨tz, htz, tz.1.add_mem (h hy) hz⟩
            · exact ⟨ty, hty, ty.1.add_mem hy (h hz)⟩
          smul_mem' := fun r {y} ⟨t, ht, hy⟩ => ⟨t, ht, t.1.smul_mem r hy⟩ }
      have hUW : U ≤ W := iSup₂_le fun t ht y hy => ⟨t, ht, hy⟩
      exact hUW hx
    let gFun : U → (R ⧸ 𝔪) := fun x =>
      let t := Classical.choose (hU_mem x.val x.prop)
      t.2 ⟨x.val, (Classical.choose_spec (hU_mem x.val x.prop)).2⟩
    have hg_eq : ∀ (t : Σ P : Submodule R M, P →ₗ[R] (R ⧸ 𝔪)) (ht : t ∈ c) (x : U) (hx : x.val ∈ t.1),
        gFun x = t.2 ⟨x.val, hx⟩ := fun t ht x hx => by
      dsimp [gFun]
      let s := Classical.choose (hU_mem x.val x.prop)
      have hs : s ∈ c ∧ x.val ∈ s.1 := Classical.choose_spec (hU_mem x.val x.prop)
      rcases hchain.total hs.1 ht with ⟨h, he⟩ | ⟨h, he⟩
      · exact (he ⟨x.val, hs.2⟩).symm
      · exact he ⟨x.val, hx⟩
    let g : U →ₗ[R] (R ⧸ 𝔪) :=
      { toFun := gFun
        map_add' := fun x y => by
          obtain ⟨tx, htx, hx⟩ := hU_mem x.val x.prop
          obtain ⟨ty, hty, hy⟩ := hU_mem y.val y.prop
          rcases hchain.total htx hty with ⟨h, _⟩ | ⟨h, _⟩
          · rw [hg_eq ty hty (x + y) (ty.1.add_mem (h hx) hy), hg_eq ty hty x (h hx), hg_eq ty hty y hy]
            exact map_add ty.2 ⟨x.val, h hx⟩ ⟨y.val, hy⟩
          · rw [hg_eq tx htx (x + y) (tx.1.add_mem hx (h hy)), hg_eq tx htx x hx, hg_eq tx htx y (h hy)]
            exact map_add tx.2 ⟨x.val, hx⟩ ⟨y.val, h hy⟩
        map_smul' := fun r x => by
          obtain ⟨t, ht, hx⟩ := hU_mem x.val x.prop
          rw [hg_eq t ht (r • x) (t.1.smul_mem r hx), hg_eq t ht x hx]
          exact map_smul t.2 r ⟨x.val, hx⟩ }
    obtain ⟨hCa0, ea0⟩ := hcS ha0
    have ha0U : a0.1 ≤ U := le_iSup₂ (f := fun t _ => t.1) a0 ha0
    refine ⟨⟨U, g⟩, ⟨le_trans hCa0 ha0U, fun x => by
      change gFun ⟨x.val, ha0U (hCa0 x.prop)⟩ = f0 x
      rw [hg_eq a0 ha0 ⟨x.val, ha0U (hCa0 x.prop)⟩ (hCa0 x.prop), ea0 x]⟩, fun t ht =>
      ⟨le_iSup₂ (f := fun t _ => t.1) t ht, fun x =>
        hg_eq t ht ⟨x.val, (le_iSup₂ (f := fun t _ => t.1) t ht : t.1 ≤ U) x.prop⟩ x.prop⟩⟩) ⟨C, f0⟩ ⟨le_rfl, fun _ => rfl⟩
  have hPtop : P = ⊤ := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x : M, x ∉ P := by
      by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun y _ => hall y)
    let I : Ideal R :=
      { carrier := {r : R | r • x ∈ P}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by change (a + b) • x ∈ P; rw [add_smul]; exact P.add_mem ha hb
        smul_mem' := fun r {a} ha => by change (r * a) • x ∈ P; rw [mul_smul]; exact P.smul_mem r ha }
    let gI : I →ₗ[R] (R ⧸ 𝔪) :=
      { toFun := fun r => f ⟨r.val • x, r.prop⟩
        map_add' := fun a b => by
          have heq : (⟨((a + b : I) : R) • x, (a + b).prop⟩ : P) =
              ⟨a.val • x, a.prop⟩ + ⟨b.val • x, b.prop⟩ :=
            Subtype.ext (add_smul a.val b.val x)
          rw [heq, map_add]
        map_smul' := fun r a => by
          have heq : (⟨((r • a : I) : R) • x, (r • a).prop⟩ : P) =
              r • ⟨a.val • x, a.prop⟩ :=
            Subtype.ext (mul_smul r a.val x)
          rw [heq, map_smul]; rfl }
    obtain ⟨h, hh⟩ := hkap I gI
    let P' : Submodule R M := P ⊔ Submodule.span R {x}
    have hex_decomp : ∀ y : P', ∃ p : P, ∃ r : R, y.val = p.val + r • x := fun y => by
      obtain ⟨p, hp, z, hz, hpz⟩ := Submodule.mem_sup.mp y.prop
      rw [Submodule.mem_span_singleton] at hz; obtain ⟨r, rfl⟩ := hz
      exact ⟨⟨p, hp⟩, r, hpz.symm⟩
    have hwell : ∀ (p1 p2 : P) (r1 r2 : R), p1.val + r1 • x = p2.val + r2 • x →
        f p1 + h r1 = f p2 + h r2 := fun p1 p2 r1 r2 heq => by
      have hdiff_eq : (r1 - r2) • x = p2.val - p1.val := by
        rw [sub_smul]
        exact eq_sub_of_add_eq (by
          calc r1 • x - r2 • x + p1.val = (p1.val + r1 • x) - r2 • x := by abel
            _ = (p2.val + r2 • x) - r2 • x := by rw [heq]
            _ = p2.val := by abel)
      have hdiff : (r1 - r2) • x ∈ P := by
        rw [hdiff_eq]; exact P.sub_mem p2.prop p1.prop
      have heq_f : f ⟨(r1 - r2) • x, hdiff⟩ = f p2 - f p1 := by
        rw [← map_sub]; congr 1; exact Subtype.ext hdiff_eq
      have hhh := hh ⟨r1 - r2, hdiff⟩
      dsimp [gI] at hhh
      rw [map_sub, heq_f] at hhh
      exact eq_of_sub_eq_zero (by rw [show f p1 + h r1 - (f p2 + h r2) = (h r1 - h r2) - (f p2 - f p1) by abel, hhh, sub_self])
    let f' : P' →ₗ[R] (R ⧸ 𝔪) :=
      { toFun := fun y =>
          let p := Classical.choose (hex_decomp y)
          let r := Classical.choose (Classical.choose_spec (hex_decomp y))
          f p + h r
        map_add' := fun y1 y2 => by
          set p1 := Classical.choose (hex_decomp y1)
          set r1 := Classical.choose (Classical.choose_spec (hex_decomp y1))
          have h1 : y1.val = p1.val + r1 • x := Classical.choose_spec (Classical.choose_spec (hex_decomp y1))
          set p2 := Classical.choose (hex_decomp y2)
          set r2 := Classical.choose (Classical.choose_spec (hex_decomp y2))
          have h2 : y2.val = p2.val + r2 • x := Classical.choose_spec (Classical.choose_spec (hex_decomp y2))
          set p3 := Classical.choose (hex_decomp (y1 + y2))
          set r3 := Classical.choose (Classical.choose_spec (hex_decomp (y1 + y2)))
          have h3 : (y1 + y2).val = p3.val + r3 • x := Classical.choose_spec (Classical.choose_spec (hex_decomp (y1 + y2)))
          have hw := hwell p3 (p1 + p2) r3 (r1 + r2) (by
            change p3.val + r3 • x = (p1.val + p2.val) + (r1 + r2) • x
            rw [← h3, add_smul]
            have : (y1 + y2).val = y1.val + y2.val := rfl
            rw [this, h1, h2]; abel)
          change f p3 + h r3 = (f p1 + h r1) + (f p2 + h r2)
          rw [hw, map_add, map_add]; abel
        map_smul' := fun s y => by
          set p := Classical.choose (hex_decomp y)
          set r := Classical.choose (Classical.choose_spec (hex_decomp y))
          have h1 : y.val = p.val + r • x := Classical.choose_spec (Classical.choose_spec (hex_decomp y))
          set p' := Classical.choose (hex_decomp (s • y))
          set r' := Classical.choose (Classical.choose_spec (hex_decomp (s • y)))
          have h2 : (s • y).val = p'.val + r' • x := Classical.choose_spec (Classical.choose_spec (hex_decomp (s • y)))
          have hw := hwell p' (s • p) r' (s * r) (by
            change p'.val + r' • x = s • p.val + (s * r) • x
            rw [← h2, mul_smul]
            have : (s • y).val = s • y.val := rfl
            rw [this, h1, smul_add])
          change f p' + h r' = s • (f p + h r)
          rw [hw, map_smul, show s * r = s • r from rfl, map_smul, smul_add] }
    have hle : (⟨P, f⟩ : Σ P : Submodule R M, P →ₗ[R] (R ⧸ 𝔪)) ≤ ⟨P', f'⟩ :=
      ⟨le_sup_left, fun p => by
        let p0 : P' := ⟨p.val, Submodule.mem_sup_left p.prop⟩
        set p' := Classical.choose (hex_decomp p0)
        set r' := Classical.choose (Classical.choose_spec (hex_decomp p0))
        have h' : p.val = p'.val + r' • x := Classical.choose_spec (Classical.choose_spec (hex_decomp p0))
        have := hwell p' p r' 0 (by simpa using h'.symm)
        simpa [f', p0] using this⟩
    have hmem : (⟨P', f'⟩ : Σ P : Submodule R M, P →ₗ[R] (R ⧸ 𝔪)) ∈ S :=
      ⟨le_trans hPf_mem.1 le_sup_left, fun c => by rw [hle.2 ⟨c.val, hPf_mem.1 c.prop⟩, hPf_mem.2 c]⟩
    have heq := hPf_max.eq_of_le hmem hle
    have hxP' : x ∈ P' := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
    rw [show P' = P from (congrArg Sigma.fst heq).symm] at hxP'
    exact hx hxP'
  -- Pull back ⊥ : Submodule R (R ⧸ 𝔪) along F : M →ₗ[R] R ⧸ 𝔪
  let F : M →ₗ[R] (R ⧸ 𝔪) := f.comp (LinearEquiv.ofTop P hPtop).symm.toLinearMap
  have hF_surj : Function.Surjective F := fun q => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨r • m, ?_⟩
    have h1 : F m = 1 := by
      change f ⟨m, hPtop ▸ Submodule.mem_top⟩ = 1
      rw [hPf_mem.2 mC]
      change e_quot.symm (L.mkQ mC) = 1
      have : e_quot 1 = L.mkQ mC := by
        change φ0 1 = L.mkQ mC
        change L.mkQ ((1 : R) • mC) = L.mkQ mC
        rw [one_smul]
      exact e_quot.symm_apply_eq.mpr this.symm
    rw [map_smul, h1]
    change Ideal.Quotient.mk 𝔪 r * 1 = Ideal.Quotient.mk 𝔪 r
    exact mul_one _
  let N : Submodule R M := LinearMap.ker F
  refine ⟨N, ?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hF_surj 1
    have : x ∈ N := by rw [htop]; trivial
    exact one_ne_zero (by rw [← hx]; exact this)
  · intro Q hNQ
    obtain ⟨x, hxQ, hxN⟩ := SetLike.exists_of_lt hNQ
    have hFx : F x ≠ 0 := hxN
    ext y; constructor
    · intro _; trivial
    · intro _
      let q : R ⧸ 𝔪 := F y * (F x)⁻¹
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective q
      have hdiff : y - r • x ∈ N := by
        change F (y - r • x) = 0
        rw [map_sub, map_smul]
        change F y - Ideal.Quotient.mk 𝔪 r * F x = 0
        rw [hr]; simp [q, inv_mul_cancel_right₀ hFx]
      rw [show y = r • x + (y - r • x) by abel]
      exact Q.add_mem (Q.smul_mem r hxQ) (hNQ.le hdiff)

private theorem comm_group_char (G : Type) [CommGroup G] :
    (AllHaveMaximal (MonoidAlgebra ℂ G) ↔ ∀ g : G, IsOfFinOrder g) ∧
    (AllCountableHaveMaximal (MonoidAlgebra ℂ G) ↔ ∀ g : G, IsOfFinOrder g) := by
  have htor_suff : (∀ g : G, IsOfFinOrder g) → AllHaveMaximal (MonoidAlgebra ℂ G) := by
    intro htor
    refine vnr_all_have_maximal (MonoidAlgebra ℂ G) fun r => ?_
    let H : Subgroup G := Subgroup.closure (r.coeff.support : Set G)
    have : Finite H := by
      have hfin_closure : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          have : Subgroup.closure ((∅ : Finset G) : Set G) = ⊥ := by simp
          rw [this]; infer_instance
        | insert g s _ ih =>
          have : Finite (Subgroup.closure (s : Set G)) := ih
          have : Finite (Subgroup.zpowers g) := by
            obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor g)
            have hk_ne : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
            have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk
            refine Finite.of_surjective (fun i : Fin k =>
              (⟨g ^ i.val, Subgroup.npow_mem_zpowers g i.val⟩ : Subgroup.zpowers g)) ?_
            rintro ⟨x, hx⟩
            obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
            have hm1 : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m hk_ne
            have hm2 : m % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos m hk_pos
            refine ⟨⟨(m % (k : ℤ)).toNat, by omega⟩, Subtype.ext ?_⟩
            have hq : m = (k : ℤ) * (m / (k : ℤ)) + m % (k : ℤ) := (Int.mul_ediv_add_emod m (k : ℤ)).symm
            calc g ^ ((m % (k : ℤ)).toNat)
                = g ^ (m % (k : ℤ)) := by rw [← zpow_natCast, Int.toNat_of_nonneg hm1]
              _ = (g ^ (k : ℤ)) ^ (m / (k : ℤ)) * g ^ (m % (k : ℤ)) := by
                  rw [show g ^ (k : ℤ) = g ^ k from zpow_natCast g k, hgk, one_zpow, one_mul]
              _ = g ^ m := by rw [← zpow_mul, ← zpow_add, ← hq]
          have h1 : Subgroup.zpowers g ≤ Subgroup.closure ((insert g s : Finset G) : Set G) :=
            Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
          have h2 : Subgroup.closure (s : Set G) ≤ Subgroup.closure ((insert g s : Finset G) : Set G) :=
            Subgroup.closure_mono (by intro x hx; simp [hx])
          refine Finite.of_surjective
            (fun p : Subgroup.zpowers g × Subgroup.closure (s : Set G) =>
              (⟨p.1.val * p.2.val, Subgroup.mul_mem _ (h1 p.1.prop) (h2 p.2.prop)⟩ :
                Subgroup.closure ((insert g s : Finset G) : Set G))) ?_
          let K : Subgroup G :=
            { carrier := {x | ∃ a ∈ Subgroup.zpowers g, ∃ b ∈ Subgroup.closure (s : Set G), x = a * b}
              one_mem' := ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
              mul_mem' := fun ⟨a1, ha1, b1, hb1, e1⟩ ⟨a2, ha2, b2, hb2, e2⟩ =>
                ⟨a1 * a2, Subgroup.mul_mem _ ha1 ha2, b1 * b2, Subgroup.mul_mem _ hb1 hb2, by
                  rw [e1, e2, mul_mul_mul_comm]⟩
              inv_mem' := fun ⟨a, ha, b, hb, e⟩ =>
                ⟨a⁻¹, Subgroup.inv_mem _ ha, b⁻¹, Subgroup.inv_mem _ hb, by
                  rw [e, mul_inv]⟩ }
          have hle : Subgroup.closure ((insert g s : Finset G) : Set G) ≤ K :=
            (Subgroup.closure_le K).mpr fun x hx => by
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
              rcases hx with rfl | hxs
              · exact ⟨x, Subgroup.mem_zpowers x, 1, Subgroup.one_mem _, by simp⟩
              · exact ⟨1, Subgroup.one_mem _, x, Subgroup.subset_closure hxs, by simp⟩
          rintro ⟨x, hx⟩
          obtain ⟨a, ha, b, hb, rfl⟩ := hle hx
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      exact hfin_closure r.coeff.support
    classical
    cases nonempty_fintype H
    let emb : MonoidAlgebra ℂ H →ₐ[ℂ] MonoidAlgebra ℂ G := MonoidAlgebra.mapDomainAlgHom ℂ ℂ H.subtype
    have hmem : ∃ r0 : MonoidAlgebra ℂ H, emb r0 = r := by
      refine ⟨∑ g : {x // x ∈ r.coeff.support},
        MonoidAlgebra.single ⟨g.val, Subgroup.subset_closure g.prop⟩ (r.coeff g.val), ?_⟩
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro x
      simp only [emb, map_sum, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
      rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      by_cases hx : x ∈ r.coeff.support
      · rw [Finset.sum_eq_single ⟨x, hx⟩]
        · change (Finsupp.single x (r.coeff x)) x = r.coeff x; simp
        · intro g _ hne
          change (Finsupp.single g.val (r.coeff g.val)) x = 0
          rw [Finsupp.single_apply, if_neg]; exact fun h => hne (Subtype.ext h)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero (fun g _ => by
          change (Finsupp.single g.val (r.coeff g.val)) x = 0
          rw [Finsupp.single_apply, if_neg]; exact fun h => hx (h ▸ g.prop))]
        exact (Finsupp.notMem_support_iff.mp hx).symm
    obtain ⟨r0, hr0⟩ := hmem
    let I : Submodule (MonoidAlgebra ℂ H) (MonoidAlgebra ℂ H) := Ideal.span {r0}
    obtain ⟨p, hp⟩ := maschke_retraction I
    obtain ⟨s0, hs0⟩ := Ideal.mem_span_singleton.mp (p 1).prop
    refine ⟨emb s0, ?_⟩
    rw [← hr0, ← map_mul, ← map_mul]
    congr 1
    have h1 : p r0 = r0 * (p 1).val := by
      have := map_smul p r0 (1 : MonoidAlgebra ℂ H)
      simpa [smul_eq_mul] using congrArg Subtype.val this
    have h2 : (p r0).val = r0 := congrArg Subtype.val (hp ⟨r0, Ideal.subset_span (Set.mem_singleton r0)⟩)
    rw [h2, hs0] at h1
    calc r0 * s0 * r0 = r0 * (s0 * r0) := mul_assoc r0 s0 r0
      _ = r0 * (r0 * s0) := by rw [mul_comm s0 r0]
      _ = r0 := h1.symm
  have hnontor_neg : (¬ ∀ g : G, IsOfFinOrder g) → ¬ AllCountableHaveMaximal (MonoidAlgebra ℂ G) := by
    intro hnt
    push Not at hnt
    obtain ⟨g0, hg0⟩ := hnt
    have hinf : ∀ n : ℤ, g0 ^ n = 1 → n = 0 := fun n hn => by
      by_contra hne
      apply hg0
      have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hne
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n.natAbs, hpos, ?_⟩
      rcases Int.natAbs_eq n with h | h
      · rw [← zpow_natCast, ← h, hn]
      · have : g0 ^ (-n) = 1 := by rw [zpow_neg, hn, inv_one]
        rw [← zpow_natCast, show (n.natAbs : ℤ) = -n by omega, this]
    let f0 : Subgroup.zpowers g0 →* Multiplicative ℚ :=
      { toFun := fun x => Multiplicative.ofAdd ((Classical.choose (Subgroup.mem_zpowers_iff.mp x.prop) : ℤ) : ℚ)
        map_one' := by
          have := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (Subgroup.one_mem (Subgroup.zpowers g0)))
          have := hinf _ this
          simp [this]
        map_mul' := fun x y => by
          have hx := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp x.prop)
          have hy := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp y.prop)
          have hxy := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (Subgroup.mul_mem _ x.prop y.prop))
          have heq : g0 ^ (Classical.choose (Subgroup.mem_zpowers_iff.mp (Subgroup.mul_mem _ x.prop y.prop)) -
              (Classical.choose (Subgroup.mem_zpowers_iff.mp x.prop) +
               Classical.choose (Subgroup.mem_zpowers_iff.mp y.prop))) = 1 := by
            rw [zpow_sub, zpow_add, hxy, hx, hy]; simp
          have := hinf _ heq
          have : (Classical.choose (Subgroup.mem_zpowers_iff.mp (Subgroup.mul_mem _ x.prop y.prop)) : ℤ) =
              Classical.choose (Subgroup.mem_zpowers_iff.mp x.prop) +
              Classical.choose (Subgroup.mem_zpowers_iff.mp y.prop) := by omega
          rw [← ofAdd_add]; congr 1; exact_mod_cast this }
    let : PartialOrder (Σ H : Subgroup G, H →* Multiplicative ℚ) :=
      { le := fun a b => ∃ h : a.1 ≤ b.1, ∀ x : a.1, b.2 ⟨x.val, h x.prop⟩ = a.2 x
        le_refl := fun a => ⟨le_rfl, fun _ => rfl⟩
        le_trans := fun a b c ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨le_trans h1 h2, fun x => (e2 ⟨x.val, h1 x.prop⟩).trans (e1 x)⟩
        le_antisymm := fun a b ⟨h1, e1⟩ ⟨h2, _⟩ => by
          cases a with | mk H f => cases b with | mk K g =>
          have : H = K := le_antisymm h1 h2; subst this
          congr 1; exact MonoidHom.ext fun x => (e1 x).symm }
    let S : Set (Σ H : Subgroup G, H →* Multiplicative ℚ) :=
      {t | (⟨Subgroup.zpowers g0, f0⟩ : Σ H : Subgroup G, H →* Multiplicative ℚ) ≤ t}
    obtain ⟨⟨H, f⟩, hHf_mem, hHf_max⟩ := zorn_le_nonempty₀ S (by
      intro c hcS hchain a0 ha0
      let U : Subgroup G :=
        { carrier := {x | ∃ t ∈ c, x ∈ t.1}
          one_mem' := ⟨a0, ha0, a0.1.one_mem⟩
          mul_mem' := fun ⟨tx, htx, hx⟩ ⟨ty, hty, hy⟩ => by
            rcases hchain.total htx hty with ⟨h, _⟩ | ⟨h, _⟩
            · exact ⟨ty, hty, ty.1.mul_mem (h hx) hy⟩
            · exact ⟨tx, htx, tx.1.mul_mem hx (h hy)⟩
          inv_mem' := fun ⟨t, ht, hx⟩ => ⟨t, ht, t.1.inv_mem hx⟩ }
      let gFun : U → Multiplicative ℚ := fun x =>
        (Classical.choose x.prop).2 ⟨x.val, (Classical.choose_spec x.prop).2⟩
      have hg_eq : ∀ (t : Σ H : Subgroup G, H →* Multiplicative ℚ) (ht : t ∈ c) (x : U) (hx : x.val ∈ t.1),
          gFun x = t.2 ⟨x.val, hx⟩ := fun t ht x hx => by
        dsimp [gFun]
        set s := Classical.choose x.prop
        have hs : s ∈ c ∧ x.val ∈ s.1 := Classical.choose_spec x.prop
        rcases hchain.total hs.1 ht with ⟨h, he⟩ | ⟨h, he⟩
        · exact (he ⟨x.val, hs.2⟩).symm
        · exact he ⟨x.val, hx⟩
      let g : U →* Multiplicative ℚ :=
        { toFun := gFun
          map_one' := by
            rw [hg_eq a0 ha0 1 a0.1.one_mem]; exact map_one a0.2
          map_mul' := fun x y => by
            obtain ⟨tx, htx, hx⟩ := x.prop
            obtain ⟨ty, hty, hy⟩ := y.prop
            rcases hchain.total htx hty with ⟨h, _⟩ | ⟨h, _⟩
            · rw [hg_eq ty hty (x * y) (ty.1.mul_mem (h hx) hy), hg_eq ty hty x (h hx), hg_eq ty hty y hy]
              exact map_mul ty.2 ⟨x.val, h hx⟩ ⟨y.val, hy⟩
            · rw [hg_eq tx htx (x * y) (tx.1.mul_mem hx (h hy)), hg_eq tx htx x hx, hg_eq tx htx y (h hy)]
              exact map_mul tx.2 ⟨x.val, hx⟩ ⟨y.val, h hy⟩ }
      have ha0U : a0 ≤ (⟨U, g⟩ : Σ H : Subgroup G, H →* Multiplicative ℚ) :=
        ⟨fun x hx => ⟨a0, ha0, hx⟩, fun x => hg_eq a0 ha0 ⟨x.val, ⟨a0, ha0, x.prop⟩⟩ x.prop⟩
      refine ⟨⟨U, g⟩, le_trans (hcS ha0) ha0U,
        fun t ht => ⟨fun x hx => ⟨t, ht, hx⟩, fun x => hg_eq t ht ⟨x.val, ⟨t, ht, x.prop⟩⟩ x.prop⟩⟩)
      ⟨Subgroup.zpowers g0, f0⟩ (show (⟨Subgroup.zpowers g0, f0⟩ : Σ H : Subgroup G, H →* Multiplicative ℚ) ≤
        ⟨Subgroup.zpowers g0, f0⟩ from le_rfl)
    have hHtop : H = ⊤ := by
      by_contra hne
      obtain ⟨x, hx⟩ : ∃ x : G, x ∉ H := by
        by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun y _ => hall y)
      let H' : Subgroup G := H ⊔ Subgroup.zpowers x
      have hex_dec : ∀ y : H', ∃ h : H, ∃ k : ℤ, y.val = h.val * x ^ k := fun y => by
        let K : Subgroup G :=
          { carrier := {w | ∃ h ∈ H, ∃ k : ℤ, w = h * x ^ k}
            one_mem' := ⟨1, H.one_mem, 0, by simp⟩
            mul_mem' := fun ⟨h1, hh1, k1, e1⟩ ⟨h2, hh2, k2, e2⟩ =>
              ⟨h1 * h2, H.mul_mem hh1 hh2, k1 + k2, by
                rw [e1, e2, zpow_add, mul_mul_mul_comm]⟩
            inv_mem' := fun ⟨h, hh, k, e⟩ =>
              ⟨h⁻¹, H.inv_mem hh, -k, by rw [e, zpow_neg, mul_inv, mul_comm]⟩ }
        have hle : H' ≤ K := sup_le
          (fun h hh => ⟨h, hh, 0, by simp⟩)
          (Subgroup.zpowers_le.mpr ⟨1, H.one_mem, 1, by simp⟩)
        obtain ⟨h, hh, k, e⟩ := hle y.prop
        exact ⟨⟨h, hh⟩, k, e⟩
      have hex_q : ∃ q : ℚ, ∀ (k : ℤ) (hk : x ^ k ∈ H), Multiplicative.toAdd (f ⟨x ^ k, hk⟩) = (k : ℚ) * q := by
        by_cases hpow : ∃ m : ℕ, 0 < m ∧ x ^ m ∈ H
        · classical
          let m := Nat.find hpow
          have hm_pos : 0 < m := (Nat.find_spec hpow).1
          have hm_mem : x ^ m ∈ H := (Nat.find_spec hpow).2
          refine ⟨Multiplicative.toAdd (f ⟨x ^ m, hm_mem⟩) / (m : ℚ), fun k hk => ?_⟩
          have hdvd : (m : ℤ) ∣ k := by
            let r := k % (m : ℤ)
            have hr0 : 0 ≤ r := Int.emod_nonneg k (by exact_mod_cast hm_pos.ne')
            have hrlt : r < (m : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hm_pos)
            have hrm : x ^ r.toNat ∈ H := by
              have hq : k = (m : ℤ) * (k / (m : ℤ)) + r := (Int.mul_ediv_add_emod k (m : ℤ)).symm
              have hxr : x ^ r.toNat = x ^ k * ((x ^ m) ^ (k / (m : ℤ)))⁻¹ := by
                rw [← zpow_natCast x r.toNat, Int.toNat_of_nonneg hr0,
                    ← zpow_natCast x m, ← zpow_mul, ← zpow_neg, ← zpow_add]
                congr 1; omega
              rw [hxr]
              exact H.mul_mem hk (H.inv_mem (Subgroup.zpow_mem H hm_mem _))
            have hr_eq : r.toNat = 0 := by
              by_contra hrn
              exact Nat.find_min hpow (by omega : r.toNat < m) ⟨Nat.pos_of_ne_zero hrn, hrm⟩
            exact Int.dvd_of_emod_eq_zero (by omega)
          obtain ⟨t, ht⟩ := hdvd
          have hfx : f ⟨x ^ k, hk⟩ = f ⟨x ^ m, hm_mem⟩ ^ t := by
            rw [← map_zpow]; congr 1
            exact Subtype.ext (by change x ^ k = (x ^ m) ^ t; rw [ht, zpow_mul, zpow_natCast])
          rw [hfx, toAdd_zpow, zsmul_eq_mul, ht]
          push_cast; field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']
        · push Not at hpow
          refine ⟨0, fun k hk => ?_⟩
          have hk0 : k = 0 := by
            by_contra hne0
            rcases lt_or_gt_of_ne hne0 with hlt | hgt
            · have : x ^ (-k).toNat ∈ H := by
                rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]; exact H.inv_mem hk
              exact hpow (-k).toNat (by omega) this
            · have : x ^ k.toNat ∈ H := by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]; exact hk
              exact hpow k.toNat (by omega) this
          subst hk0
          rw [show (⟨x ^ (0 : ℤ), hk⟩ : H) = 1 from Subtype.ext (zpow_zero x), map_one]
          simp
      obtain ⟨q, hq⟩ := hex_q
      have hwell : ∀ (h1 h2 : H) (k1 k2 : ℤ), h1.val * x ^ k1 = h2.val * x ^ k2 →
          Multiplicative.toAdd (f h1) + (k1 : ℚ) * q = Multiplicative.toAdd (f h2) + (k2 : ℚ) * q :=
        fun h1 h2 k1 k2 heq => by
          have hx_eq : x ^ (k1 - k2) = h1.val⁻¹ * h2.val := by
            calc x ^ (k1 - k2) = h1.val⁻¹ * (h1.val * x ^ k1) * (x ^ k2)⁻¹ := by
                  rw [zpow_sub]; group
              _ = h1.val⁻¹ * (h2.val * x ^ k2) * (x ^ k2)⁻¹ := by rw [heq]
              _ = h1.val⁻¹ * h2.val := by group
          have hmem : x ^ (k1 - k2) ∈ H := hx_eq ▸ H.mul_mem (H.inv_mem h1.prop) h2.prop
          have hf_eq := hq (k1 - k2) hmem
          have hf_val : Multiplicative.toAdd (f ⟨x ^ (k1 - k2), hmem⟩) =
              Multiplicative.toAdd (f h2) - Multiplicative.toAdd (f h1) := by
            have : (⟨x ^ (k1 - k2), hmem⟩ : H) = h1⁻¹ * h2 := Subtype.ext hx_eq
            rw [this, map_mul, map_inv, toAdd_mul, toAdd_inv]; ring
          rw [hf_val] at hf_eq; push_cast at hf_eq; linarith
      let f'Fun : H' → Multiplicative ℚ := fun y =>
        let h := Classical.choose (hex_dec y)
        let k := Classical.choose (Classical.choose_spec (hex_dec y))
        Multiplicative.ofAdd (Multiplicative.toAdd (f h) + (k : ℚ) * q)
      let f' : H' →* Multiplicative ℚ :=
        { toFun := f'Fun
          map_one' := by
            set h := Classical.choose (hex_dec 1)
            set k := Classical.choose (Classical.choose_spec (hex_dec 1))
            have h1 : (1 : G) = h.val * x ^ k := Classical.choose_spec (Classical.choose_spec (hex_dec 1))
            have hw := hwell h 1 k 0 (by simpa using h1.symm)
            change Multiplicative.ofAdd _ = 1
            rw [show Multiplicative.toAdd (f h) + (k : ℚ) * q = 0 by simpa using hw]; rfl
          map_mul' := fun y1 y2 => by
            set h1 := Classical.choose (hex_dec y1)
            set k1 := Classical.choose (Classical.choose_spec (hex_dec y1))
            have e1 : y1.val = h1.val * x ^ k1 := Classical.choose_spec (Classical.choose_spec (hex_dec y1))
            set h2 := Classical.choose (hex_dec y2)
            set k2 := Classical.choose (Classical.choose_spec (hex_dec y2))
            have e2 : y2.val = h2.val * x ^ k2 := Classical.choose_spec (Classical.choose_spec (hex_dec y2))
            set h3 := Classical.choose (hex_dec (y1 * y2))
            set k3 := Classical.choose (Classical.choose_spec (hex_dec (y1 * y2)))
            have e3 : (y1 * y2).val = h3.val * x ^ k3 := Classical.choose_spec (Classical.choose_spec (hex_dec (y1 * y2)))
            have hw := hwell h3 (h1 * h2) k3 (k1 + k2) (by
              rw [← e3, zpow_add]
              change y1.val * y2.val = (h1.val * h2.val) * (x ^ k1 * x ^ k2)
              rw [e1, e2, mul_mul_mul_comm])
            change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
            rw [← ofAdd_add]; congr 1
            rw [hw, map_mul, toAdd_mul]; push_cast; ring }
      have hle : (⟨H, f⟩ : Σ H : Subgroup G, H →* Multiplicative ℚ) ≤ ⟨H', f'⟩ :=
        ⟨le_sup_left, fun h => by
          have hh' : h.val ∈ H' := (le_sup_left : H ≤ H') h.prop
          set h' := Classical.choose (hex_dec ⟨h.val, hh'⟩)
          set k' := Classical.choose (Classical.choose_spec (hex_dec ⟨h.val, hh'⟩))
          have e' : h.val = h'.val * x ^ k' := Classical.choose_spec (Classical.choose_spec (hex_dec ⟨h.val, hh'⟩))
          have hw := hwell h' h k' 0 (by simpa using e'.symm)
          change Multiplicative.ofAdd _ = f h
          rw [show Multiplicative.toAdd (f h') + (k' : ℚ) * q = Multiplicative.toAdd (f h) by simpa using hw, ofAdd_toAdd]⟩
      have heq := hHf_max.eq_of_le (le_trans hHf_mem hle) hle
      have hxH' : x ∈ H' := (le_sup_right : Subgroup.zpowers x ≤ H') (Subgroup.mem_zpowers x)
      rw [show H' = H from (congrArg Sigma.fst heq).symm] at hxH'
      exact hx hxH'
    let φ : G →* Multiplicative ℚ := f.comp
      { toFun := fun g => ⟨g, hHtop ▸ Subgroup.mem_top g⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hφ_g0 : φ g0 ≠ 1 := by
      change f ⟨g0, _⟩ ≠ 1
      have := hHf_mem.2 ⟨g0, Subgroup.mem_zpowers g0⟩
      rw [this]
      intro h1
      have hch := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers g0))
      have hcz : Classical.choose (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers g0)) = 0 := by
        have := congrArg Multiplicative.toAdd h1
        change ((Classical.choose _ : ℤ) : ℚ) = 0 at this
        exact_mod_cast this
      rw [hcz, zpow_zero] at hch
      have := hinf 1 (by simpa using hch.symm)
      omega
    exact prufer_no_maximal G φ ⟨g0, hφ_g0⟩
  refine ⟨⟨fun h => by_contra fun hnt => hnontor_neg hnt (fun M _ _ hm _ => h M hm), htor_suff⟩,
    ⟨fun h => by_contra fun hnt => hnontor_neg hnt h,
     fun htor M _ _ hm _ => htor_suff htor M hm⟩⟩

end Mo308598Proof

theorem OMA.solution : type_of% @OMA.S_mo_308598_c2.main :=
  ⟨fun R M _ _ _ hfin hnt => Mo308598Proof.fg_has_maximal R M hfin hnt,
   fun R M _ _ _ hnt => Mo308598Proof.char_equiv R M hnt,
   fun G _ => Mo308598Proof.zg_fails G,
   fun G _ _ => Mo308598Proof.finite_all_have_maximal G,
   fun G _ φ hnt => Mo308598Proof.prufer_no_maximal G φ hnt,
   fun G _ => Mo308598Proof.comm_group_char G⟩
