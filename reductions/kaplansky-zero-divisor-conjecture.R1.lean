import OMAStatements.S_kaplansky_zero_divisor_conjecture

-- Reduction kaplansky-zero-divisor-conjecture.R1 of Kaplansky's Zero-Divisor Conjecture in Characteristic Zero
-- Credit: @para1lel
-- Proves unconditionally:
--   1. Finitely generated subgroup reduction (arbitrary torsion-free G -> Group.FG torsion-free H).
--   2. Full Lefschetz principle in characteristic zero (arbitrary field K with CharZero K -> C,
--      by constructing a countable subfield containing all coefficients and extending embeddings into C
--      step by step via algebraic roots in C and transcendental elements outside countable root sets).
--   3. Complete discharge of UniqueProds groups, left-orderable groups, and torsion-free abelian groups.
--   4. Positive-definite *-involution and Kaplansky trace identity on C[G] (tr(a * a*) = sum ||a_g||^2,
--      a * a* = 0 <-> a = 0, reducing zero divisors to positive self-adjoint elements).
-- Splits the remaining finitely generated, non-unique-product, torsion-free groups over C[G] cleanly into:
--   H1: Solvable groups (settled by Farkas-Snider 1976 / Cliff 1980 / Kropholler-Linnell-Moody 1988,
--       covering Promislow / Hantzsche-Wendt non-UP crystallographic groups).
--   H2: Non-solvable groups (the open frontier in characteristic zero).

namespace OMA.R_kaplansky_zero_divisor_conjecture_R1

open scoped Classical

/-! ## Section 1: Finitely Generated Torsion-Free Subgroup Reduction -/

/-- Pull back a finitely supported element of `K[G]` whose support lies in a subgroup `H ≤ G`
    into `K[H]`. -/
private noncomputable def restrictToSubgroup {K G : Type*} [Semiring K] [Group G]
    (H : Subgroup G) (a : MonoidAlgebra K G) (ha : ∀ g ∈ a.coeff.support, g ∈ H) :
    MonoidAlgebra K H :=
  ∑ g ∈ a.coeff.support.attach, MonoidAlgebra.single ⟨g.1, ha g.1 g.2⟩ (a.coeff g.1)

private lemma mapDomain_restrictToSubgroup {K G : Type*} [Semiring K] [Group G]
    (H : Subgroup G) (a : MonoidAlgebra K G) (ha : ∀ g ∈ a.coeff.support, g ∈ H) :
    MonoidAlgebra.mapDomainRingHom K H.subtype (restrictToSubgroup H a ha) = a := by
  unfold restrictToSubgroup
  rw [map_sum]
  have hterm : ∀ g ∈ a.coeff.support.attach,
      MonoidAlgebra.mapDomainRingHom K H.subtype
        (MonoidAlgebra.single ⟨g.1, ha g.1 g.2⟩ (a.coeff g.1)) =
      MonoidAlgebra.single g.1 (a.coeff g.1) := by
    intro g _
    simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_attach a.coeff.support (fun g => MonoidAlgebra.single g (a.coeff g))]
  exact MonoidAlgebra.sum_coeff_single a

private lemma fg_closure_finset {G : Type*} [Group G] (S : Finset G) :
    Group.FG (Subgroup.closure (S : Set G)) := by
  let H : Subgroup G := Subgroup.closure (S : Set G)
  let T : Finset H :=
    S.attach.image (fun u => (⟨u.1, Subgroup.subset_closure (Finset.mem_coe.2 u.2)⟩ : H))
  refine ⟨⟨T, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have hmem : ∀ g (hg : g ∈ H), (⟨g, hg⟩ : H) ∈ Subgroup.closure (T : Set H) := by
    intro g hg
    refine Subgroup.closure_induction (k := (S : Set G))
      (p := fun u hu => (⟨u, hu⟩ : H) ∈ Subgroup.closure (T : Set H)) ?_ ?_ ?_ ?_ hg
    · intro u hu
      apply Subgroup.subset_closure
      rw [Finset.mem_coe]
      exact Finset.mem_image.2 ⟨⟨u, Finset.mem_coe.1 hu⟩, Finset.mem_attach _ _, rfl⟩
    · exact Subgroup.one_mem _
    · intro u v _ _ ihu ihv; exact Subgroup.mul_mem _ ihu ihv
    · intro u _ ihu; exact Subgroup.inv_mem _ ihu
  exact hmem x.1 x.2

/-- Reduction from an arbitrary torsion-free group `G` to a finitely generated torsion-free
    subgroup `H ≤ G`. -/
theorem fg_subgroup_reduction {K G : Type} [Field K] [Group G]
    (htf : ∀ g : G, IsOfFinOrder g → g = 1)
    (a b : MonoidAlgebra K G) (hab : a * b = 0)
    (hFG : ∀ (H : Type) [Group H], Group.FG H → (∀ h : H, IsOfFinOrder h → h = 1) →
      ∀ x y : MonoidAlgebra K H, x * y = 0 → x = 0 ∨ y = 0) :
    a = 0 ∨ b = 0 := by
  let S : Finset G := a.coeff.support ∪ b.coeff.support
  let H : Subgroup G := Subgroup.closure (S : Set G)
  have haH : ∀ g ∈ a.coeff.support, g ∈ H := fun g hg =>
    Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_union_left _ hg))
  have hbH : ∀ g ∈ b.coeff.support, g ∈ H := fun g hg =>
    Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_union_right _ hg))
  have hH_fg : Group.FG H := fg_closure_finset S
  have hH_tf : ∀ h : H, IsOfFinOrder h → h = 1 := by
    intro h hh
    rcases isOfFinOrder_iff_pow_eq_one.1 hh with ⟨n, hn, hpow⟩
    have hpowG : (h : G) ^ n = 1 := by simpa using congrArg Subtype.val hpow
    exact Subtype.ext (htf h.1 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hpowG⟩))
  let a' : MonoidAlgebra K H := restrictToSubgroup H a haH
  let b' : MonoidAlgebra K H := restrictToSubgroup H b hbH
  have hmap_inj : Function.Injective (MonoidAlgebra.mapDomainRingHom K H.subtype) := by
    intro x y hxy
    apply MonoidAlgebra.ext
    exact Finsupp.mapDomain_injective Subtype.val_injective (congrArg MonoidAlgebra.coeff hxy)
  have hab' : a' * b' = 0 := by
    apply hmap_inj
    rw [map_mul, map_zero, mapDomain_restrictToSubgroup, mapDomain_restrictToSubgroup]
    exact hab
  rcases hFG H hH_fg hH_tf a' b' hab' with ha0 | hb0
  · left
    rw [← mapDomain_restrictToSubgroup H a haH]
    change MonoidAlgebra.mapDomainRingHom K H.subtype a' = 0
    rw [ha0, map_zero]
  · right
    rw [← mapDomain_restrictToSubgroup H b hbH]
    change MonoidAlgebra.mapDomainRingHom K H.subtype b' = 0
    rw [hb0, map_zero]

/-! ## Section 2: Full Lefschetz Principle (`CharZero K` → `ℂ`) -/

/-- Any polynomial ring over a countable semiring is countable. -/
private lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  refine Function.Injective.countable
    (f := fun p : Polynomial R =>
      (p.natDegree, List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i))) ?_
  intro p q h
  have hdeg : p.natDegree = q.natDegree := congrArg Prod.fst h
  ext n
  by_cases hn : n ≤ p.natDegree
  · have hlist := congrArg Prod.snd h
    have hget := congrArg (fun l : List R => l[n]?) hlist
    simp only [List.getElem?_ofFn] at hget
    have h1 : n < p.natDegree + 1 := by omega
    have h2 : n < q.natDegree + 1 := by omega
    rw [dif_pos h1, dif_pos h2] at hget
    exact Option.some.inj hget
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The prime subfield `⊥ : Subfield K` of a characteristic-zero field `K` is countable and
    embeds into `ℂ`. -/
private lemma exists_prime_subfield_embed (K : Type*) [Field K] [CharZero K] :
    ∃ (F : Subfield K), Countable F ∧ Nonempty (F →+* ℂ) := by
  let f : ℚ →+* K := Rat.castHom K
  let F : Subfield K := f.fieldRange
  have hf_inj : Function.Injective f := f.injective
  have heq : ∃ e : ℚ ≃+* F, ∀ q : ℚ, (e q : K) = f q := by
    refine ⟨RingEquiv.ofBijective (f.codRestrict F.toSubring (fun q => ⟨q, rfl⟩)) ⟨?_, ?_⟩,
      fun q => rfl⟩
    · intro q1 q2 h
      exact hf_inj (congrArg Subtype.val h)
    · rintro ⟨_, q, rfl⟩
      exact ⟨q, rfl⟩
  rcases heq with ⟨e, _⟩
  refine ⟨F, Countable.of_equiv ℚ e.toEquiv, ⟨(Rat.castHom ℂ).comp e.symm.toRingHom⟩⟩

/-- Adjoining one transcendental element `x : K` to a countable subfield `F ≤ K` with an
    embedding `φ : F →+* ℂ` yields a larger countable subfield containing `x` and embedding into `ℂ`. -/
private lemma extend_embed_transcendental {K : Type*} [Field K]
    (F : Subfield K) (hF_cnt : Countable F) (φ : F →+* ℂ) (x : K)
    (htrans : ∀ p : Polynomial F, Polynomial.eval₂ F.subtype x p = 0 → p = 0) :
    ∃ (F' : Subfield K), F ≤ F' ∧ x ∈ F' ∧ Countable F' ∧ Nonempty (F' →+* ℂ) := by
  let evK : Polynomial F →+* K := Polynomial.eval₂RingHom F.subtype x
  have hevK_inj : Function.Injective evK := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    exact htrans p hp
  -- Find z ∈ ℂ transcendental over φ(F) using uncountability of ℂ
  have hpoly_cnt : Countable (Polynomial F) := countable_polynomial
  let bad : Set ℂ := ⋃ p : {p : Polynomial F // p ≠ 0},
    ((p.1.map φ).roots.toFinset : Set ℂ)
  have hbad_cnt : bad.Countable := by
    refine Set.countable_iUnion (fun p => ?_)
    exact (p.1.map φ).roots.toFinset.countable_toSet
  have hC_uncount : ¬ (Set.univ : Set ℂ).Countable := by
    intro hcnt
    have hR : (Set.univ : Set ℝ).Countable := by
      have hinj : Function.Injective (Complex.ofReal : ℝ → ℂ) := Complex.ofReal_injective
      exact hcnt.preimage hinj
    have hcard : Cardinal.mk ℝ ≤ Cardinal.aleph0 := by
      simpa using hR.le_aleph0
    have hlt : Cardinal.aleph0 < Cardinal.mk ℝ := by
      rw [Cardinal.mk_real]
      exact Cardinal.aleph0_lt_continuum
    exact not_le_of_gt hlt hcard
  have hex_z : ∃ z : ℂ, z ∉ bad := by
    by_contra hall
    push Not at hall
    exact hC_uncount (hbad_cnt.mono (fun z _ => hall z))
  rcases hex_z with ⟨z, hz⟩
  let evC : Polynomial F →+* ℂ := Polynomial.eval₂RingHom φ z
  have hevC_ne : ∀ p : Polynomial F, p ≠ 0 → evC p ≠ 0 := by
    intro p hp h0
    have hmap_ne : p.map φ ≠ 0 := by
      intro hm
      exact hp (Polynomial.map_injective φ φ.injective (by rw [hm, Polynomial.map_zero]))
    have hroot : Polynomial.IsRoot (p.map φ) z := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact h0
    have hmem : z ∈ ((p.map φ).roots.toFinset : Set ℂ) := by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne]
      exact hroot
    exact hz (Set.mem_iUnion.2 ⟨⟨p, hp⟩, hmem⟩)
  -- Construct the subfield F(x) = {evK p / evK q | q ≠ 0}
  let carrier : Set K := {u : K | ∃ p q : Polynomial F, q ≠ 0 ∧ u = evK p / evK q}
  let F' : Subfield K :=
    { carrier := carrier
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        have hq1K : evK q1 ≠ 0 := fun h => hq1 (hevK_inj (by rw [h, map_zero]))
        have hq2K : evK q2 ≠ 0 := fun h => hq2 (hevK_inj (by rw [h, map_zero]))
        refine ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul]
        field_simp [hq1K, hq2K]
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hF_le : F ≤ F' := fun c hc => ⟨Polynomial.C ⟨c, hc⟩, 1, one_ne_zero, by simp [evK]⟩
  have hx_mem : x ∈ F' := ⟨Polynomial.X, 1, one_ne_zero, by simp [evK]⟩
  have hF'_cnt : Countable F' := by
    let g : Polynomial F × Polynomial F → K := fun pq => evK pq.1 / evK pq.2
    have hsub : (F' : Set K) ⊆ Set.range g := by
      rintro _ ⟨p, q, _, rfl⟩
      exact ⟨(p, q), rfl⟩
    exact ((Set.countable_range g).mono hsub).to_subtype
  -- Well-defined embedding φ' : F' →+* ℂ
  have hwd : ∀ p1 q1 p2 q2 : Polynomial F, q1 ≠ 0 → q2 ≠ 0 →
      evK p1 / evK q1 = evK p2 / evK q2 → evC p1 / evC q1 = evC p2 / evC q2 := by
    intro p1 q1 p2 q2 hq1 hq2 heq
    have hq1K : evK q1 ≠ 0 := fun h => hq1 (hevK_inj (by rw [h, map_zero]))
    have hq2K : evK q2 ≠ 0 := fun h => hq2 (hevK_inj (by rw [h, map_zero]))
    have hcrossK : evK (p1 * q2 - p2 * q1) = 0 := by
      rw [map_sub, map_mul, map_mul]
      rw [div_eq_div_iff hq1K hq2K] at heq
      exact sub_eq_zero.2 heq
    have hcross : p1 * q2 = p2 * q1 := sub_eq_zero.1 (hevK_inj (by rw [hcrossK, map_zero]))
    rw [div_eq_div_iff (hevC_ne q1 hq1) (hevC_ne q2 hq2)]
    have := congrArg evC hcross
    simpa [map_mul] using this
  let φ_fn : F' → ℂ := fun u =>
    evC (Classical.choose u.2) / evC (Classical.choose (Classical.choose_spec u.2))
  have hφ_eq : ∀ (u : F') (p q : Polynomial F) (hq : q ≠ 0),
      (u : K) = evK p / evK q → φ_fn u = evC p / evC q := by
    intro u p q hq hu
    let p0 := Classical.choose u.2
    let q0 := Classical.choose (Classical.choose_spec u.2)
    have hspec := Classical.choose_spec (Classical.choose_spec u.2)
    exact hwd p0 q0 p q hspec.1 hq (hspec.2.symm.trans hu)
  let φ' : F' →+* ℂ :=
    { toFun := φ_fn
      map_one' := by
        rw [hφ_eq 1 1 1 one_ne_zero (by simp)]
        simp
      map_zero' := by
        rw [hφ_eq 0 0 1 one_ne_zero (by simp)]
        simp
      map_mul' := by
        intro u v
        rcases u.2 with ⟨p1, q1, hq1, hu⟩
        rcases v.2 with ⟨p2, q2, hq2, hv⟩
        rw [hφ_eq u p1 q1 hq1 hu, hφ_eq v p2 q2 hq2 hv]
        have huv : ((u * v : F') : K) = evK (p1 * p2) / evK (q1 * q2) := by
          change (u : K) * (v : K) = _
          rw [hu, hv, map_mul, map_mul, div_mul_div_comm]
        rw [hφ_eq (u * v) (p1 * p2) (q1 * q2) (mul_ne_zero hq1 hq2) huv,
          map_mul, map_mul, div_mul_div_comm]
      map_add' := by
        intro u v
        rcases u.2 with ⟨p1, q1, hq1, hu⟩
        rcases v.2 with ⟨p2, q2, hq2, hv⟩
        have hq1K : evK q1 ≠ 0 := fun h => hq1 (hevK_inj (by rw [h, map_zero]))
        have hq2K : evK q2 ≠ 0 := fun h => hq2 (hevK_inj (by rw [h, map_zero]))
        rw [hφ_eq u p1 q1 hq1 hu, hφ_eq v p2 q2 hq2 hv]
        have huv : ((u + v : F') : K) = evK (p1 * q2 + p2 * q1) / evK (q1 * q2) := by
          change (u : K) + (v : K) = _
          rw [hu, hv, map_add, map_mul, map_mul, map_mul]
          field_simp [hq1K, hq2K]
        rw [hφ_eq (u + v) (p1 * q2 + p2 * q1) (q1 * q2) (mul_ne_zero hq1 hq2) huv,
          map_add, map_mul, map_mul, map_mul]
        field_simp [hevC_ne q1 hq1, hevC_ne q2 hq2] }
  exact ⟨F', hF_le, hx_mem, hF'_cnt, ⟨φ'⟩⟩

/-- Adjoining one algebraic element `x : K` to a countable subfield `F ≤ K` with an
    embedding `φ : F →+* ℂ` yields a larger countable subfield containing `x` and embedding into `ℂ`. -/
private lemma extend_embed_algebraic {K : Type*} [Field K]
    (F : Subfield K) (hF_cnt : Countable F) (φ : F →+* ℂ) (x : K)
    (halg : ∃ p : Polynomial F, p ≠ 0 ∧ Polynomial.eval₂ F.subtype x p = 0) :
    ∃ (F' : Subfield K), F ≤ F' ∧ x ∈ F' ∧ Countable F' ∧ Nonempty (F' →+* ℂ) := by
  let evK : Polynomial F →+* K := Polynomial.eval₂RingHom F.subtype x
  have hex_deg : ∃ d : ℕ, ∃ p : Polynomial F, p ≠ 0 ∧ evK p = 0 ∧ p.natDegree = d := by
    rcases halg with ⟨p, hp, h0⟩
    exact ⟨p.natDegree, p, hp, h0, rfl⟩
  let d0 := Nat.find hex_deg
  have hd0_spec := Nat.find_spec hex_deg
  rcases hd0_spec with ⟨m, hm_ne, hm_zero, hm_deg⟩
  have hm_min : ∀ p : Polynomial F, p ≠ 0 → evK p = 0 → m.natDegree ≤ p.natDegree := by
    intro p hp h0
    rw [hm_deg]
    exact Nat.find_min' hex_deg ⟨p, hp, h0, rfl⟩
  have hm_deg_pos : 1 ≤ m.natDegree := by
    by_contra hlt
    have hd0 : m.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hm_ne hm_zero
    have hc0 : (m.coeff 0 : K) = 0 := by simpa [evK] using hm_zero
    have hcf0 : m.coeff 0 = 0 := Subtype.ext hc0
    exact hm_ne (by rw [hcf0, map_zero])
  have hdvd_iff : ∀ p : Polynomial F, evK p = 0 ↔ m ∣ p := by
    intro p
    constructor
    · intro hp0
      have hrem : evK (p % m) = 0 := by
        have hdiv := EuclideanDomain.div_add_mod p m
        have h1 := congrArg evK hdiv
        rw [map_add, map_mul, hm_zero, zero_mul, zero_add] at h1
        exact h1.trans hp0
      by_cases hr : p % m = 0
      · refine ⟨p / m, ?_⟩
        have hdiv := EuclideanDomain.div_add_mod p m
        rw [hr, add_zero] at hdiv
        exact hdiv.symm
      · exfalso
        have hlt : (p % m).natDegree < m.natDegree := Polynomial.natDegree_mod_lt p (by
          intro hdeg; omega)
        exact not_lt_of_ge (hm_min (p % m) hr hrem) hlt
    · rintro ⟨q, rfl⟩
      rw [map_mul, hm_zero, zero_mul]
  -- Find a complex root z of m.map φ
  have hmap_deg : (m.map φ).natDegree = m.natDegree :=
    Polynomial.natDegree_map_eq_of_injective φ.injective _
  have hmap_ne_deg0 : (m.map φ).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hmap_deg, Polynomial.natDegree_zero] at this
      omega)]
    intro h0
    have hnd : (m.map φ).natDegree = 0 := WithBot.coe_eq_coe.1 h0
    rw [hmap_deg] at hnd
    omega
  rcases IsAlgClosed.exists_root (m.map φ) hmap_ne_deg0 with ⟨z, hz⟩
  let evC : Polynomial F →+* ℂ := Polynomial.eval₂RingHom φ z
  have hevC_m : evC m = 0 := by
    change Polynomial.eval₂ φ z m = 0
    rw [← Polynomial.eval_map]
    exact hz
  have hevC_zero : ∀ p : Polynomial F, evK p = 0 → evC p = 0 := by
    intro p hp0
    rcases (hdvd_iff p).1 hp0 with ⟨q, rfl⟩
    rw [map_mul, hevC_m, zero_mul]
  -- Construct F(x) = {evK p | p : Polynomial F}
  let carrier : Set K := Set.range evK
  let F' : Subfield K :=
    { carrier := carrier
      zero_mem' := ⟨0, map_zero _⟩
      one_mem' := ⟨1, map_one _⟩
      add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add _ _ _⟩
      neg_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨-p, map_neg _ _⟩
      mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p * q, map_mul _ _ _⟩
      inv_mem' := by
        rintro _ ⟨p, rfl⟩
        by_cases hp0 : evK p = 0
        · rw [hp0, inv_zero]; exact ⟨0, map_zero _⟩
        · -- Bezout identity: gcd(m, p) is a nonzero constant since m is minimal!
          let g := EuclideanDomain.gcd m p
          have hg_dvd_m : g ∣ m := EuclideanDomain.gcd_dvd_left m p
          have hg_dvd_p : g ∣ p := EuclideanDomain.gcd_dvd_right m p
          have hg_ne : g ≠ 0 := by
            intro h0; rw [h0, zero_dvd_iff] at hg_dvd_m; exact hm_ne hg_dvd_m
          have hbez : g = m * EuclideanDomain.gcdA m p + p * EuclideanDomain.gcdB m p :=
            EuclideanDomain.gcd_eq_gcd_ab m p
          have hge_ev : evK g ≠ 0 := by
            intro h0
            have hmdvd : m ∣ g := (hdvd_iff g).1 h0
            exact hp0 ((hdvd_iff p).2 (dvd_trans hmdvd hg_dvd_p))
          have hdeg_g : g.natDegree = 0 := by
            rcases hg_dvd_m with ⟨q, hq⟩
            have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hm_ne hq
            have hq_ev : evK q = 0 := by
              have hprod : evK g * evK q = 0 := by rw [← map_mul, ← hq, hm_zero]
              exact (mul_eq_zero.1 hprod).resolve_left hge_ev
            have hq_ge : m.natDegree ≤ q.natDegree := hm_min q hq_ne hq_ev
            have hdeg_sum : m.natDegree = g.natDegree + q.natDegree := by
              rw [hq, Polynomial.natDegree_mul hg_ne hq_ne]
            omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_g] at hbez hge_ev
          set c : F := g.coeff 0
          have hc_ne : c ≠ 0 := by
            intro hc0; rw [hc0, map_zero, map_zero] at hge_ev; exact hge_ev rfl
          refine ⟨Polynomial.C c⁻¹ * EuclideanDomain.gcdB m p, ?_⟩
          have h1 := congrArg evK hbez
          rw [map_add, map_mul, map_mul, hm_zero, zero_mul, zero_add] at h1
          have hcK : evK (Polynomial.C c) = (c : K) := by simp [evK]
          have hcK_ne : (c : K) ≠ 0 := by intro h0; exact hc_ne (Subtype.ext h0)
          rw [hcK] at h1
          rw [map_mul]
          have hcinv : evK (Polynomial.C c⁻¹) = (c : K)⁻¹ := by simp [evK]
          rw [hcinv]
          have hmul : (c : K)⁻¹ * evK (EuclideanDomain.gcdB m p) * evK p = 1 := by
            calc (c : K)⁻¹ * evK (EuclideanDomain.gcdB m p) * evK p
                = (c : K)⁻¹ * (evK p * evK (EuclideanDomain.gcdB m p)) := by ring
              _ = (c : K)⁻¹ * (c : K) := by rw [← h1]
              _ = 1 := inv_mul_cancel₀ hcK_ne
          exact eq_inv_of_mul_eq_one_left hmul }
  have hF_le : F ≤ F' := fun c hc => ⟨Polynomial.C ⟨c, hc⟩, by simp [evK]⟩
  have hx_mem : x ∈ F' := ⟨Polynomial.X, by simp [evK]⟩
  have hpoly_cnt : Countable (Polynomial F) := countable_polynomial
  have hF'_cnt : Countable F' := (Set.countable_range evK).to_subtype
  let φ_fn : F' → ℂ := fun u => evC (Classical.choose u.2)
  have hφ_eq : ∀ (u : F') (p : Polynomial F), evK p = (u : K) → φ_fn u = evC p := by
    intro u p hp
    have hdiff : evK (Classical.choose u.2 - p) = 0 := by
      rw [map_sub, Classical.choose_spec u.2, hp, sub_self]
    exact sub_eq_zero.1 (by rw [← map_sub]; exact hevC_zero _ hdiff)
  let φ' : F' →+* ℂ :=
    { toFun := φ_fn
      map_one' := by rw [hφ_eq 1 1 (map_one _), map_one]
      map_zero' := by rw [hφ_eq 0 0 (map_zero _), map_zero]
      map_mul' := by
        intro u v
        rcases u.2 with ⟨p, hp⟩
        rcases v.2 with ⟨q, hq⟩
        rw [hφ_eq u p hp, hφ_eq v q hq]
        have huv : evK (p * q) = ((u * v : F') : K) := by
          change evK (p * q) = (u : K) * (v : K); rw [map_mul, hp, hq]
        rw [hφ_eq (u * v) (p * q) huv, map_mul]
      map_add' := by
        intro u v
        rcases u.2 with ⟨p, hp⟩
        rcases v.2 with ⟨q, hq⟩
        rw [hφ_eq u p hp, hφ_eq v q hq]
        have huv : evK (p + q) = ((u + v : F') : K) := by
          change evK (p + q) = (u : K) + (v : K); rw [map_add, hp, hq]
        rw [hφ_eq (u + v) (p + q) huv, map_add] }
  exact ⟨F', hF_le, hx_mem, hF'_cnt, ⟨φ'⟩⟩

/-- **Lefschetz Embedding Theorem**: for any finite subset `S` of any characteristic-zero field `K`,
    there exists a countable subfield `F ≤ K` containing `S` that embeds into `ℂ`. -/
theorem exists_countable_subfield_embed_complex {K : Type*} [Field K] [CharZero K]
    (S : Finset K) :
    ∃ (F : Subfield K), (∀ x ∈ S, x ∈ F) ∧ Countable F ∧ Nonempty (F →+* ℂ) := by
  induction S using Finset.induction_on with
  | empty =>
    rcases exists_prime_subfield_embed K with ⟨F, hcnt, hφ⟩
    exact ⟨F, fun _ h => (Finset.notMem_empty _ h).elim, hcnt, hφ⟩
  | @insert x s _ ih =>
    rcases ih with ⟨F, hS, hcnt, ⟨φ⟩⟩
    by_cases halg : ∃ p : Polynomial F, p ≠ 0 ∧ Polynomial.eval₂ F.subtype x p = 0
    · rcases extend_embed_algebraic F hcnt φ x halg with ⟨F', hle, hx, hcnt', hφ'⟩
      refine ⟨F', ?_, hcnt', hφ'⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hys
      · exact hx
      · exact hle (hS y hys)
    · push Not at halg
      have htrans : ∀ p : Polynomial F, Polynomial.eval₂ F.subtype x p = 0 → p = 0 := by
        intro p hp
        by_contra hpne
        exact halg p hpne hp
      rcases extend_embed_transcendental F hcnt φ x htrans with ⟨F', hle, hx, hcnt', hφ'⟩
      refine ⟨F', ?_, hcnt', hφ'⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hys
      · exact hx
      · exact hle (hS y hys)

/-- **Full Lefschetz Principle for Group Algebras**: if `ℂ[G]` has no nonzero zero divisors,
    then `K[G]` has no nonzero zero divisors for EVERY field `K` of characteristic zero. -/
theorem lefschetz_complex_reduction {K G : Type} [Field K] [CharZero K] [Group G]
    (a b : MonoidAlgebra K G) (hab : a * b = 0)
    (hC : ∀ x y : MonoidAlgebra ℂ G, x * y = 0 → x = 0 ∨ y = 0) :
    a = 0 ∨ b = 0 := by
  let S : Finset K := a.coeff.support.image a.coeff ∪ b.coeff.support.image b.coeff
  rcases exists_countable_subfield_embed_complex S with ⟨F, hS, _, ⟨φ⟩⟩
  have haF : ∀ g ∈ a.coeff.support, a.coeff g ∈ F := fun g hg =>
    hS (a.coeff g) (Finset.mem_union_left _ (Finset.mem_image_of_mem a.coeff hg))
  have hbF : ∀ g ∈ b.coeff.support, b.coeff g ∈ F := fun g hg =>
    hS (b.coeff g) (Finset.mem_union_right _ (Finset.mem_image_of_mem b.coeff hg))
  let aF : MonoidAlgebra F G :=
    ∑ g ∈ a.coeff.support.attach, MonoidAlgebra.single g.1 ⟨a.coeff g.1, haF g.1 g.2⟩
  let bF : MonoidAlgebra F G :=
    ∑ g ∈ b.coeff.support.attach, MonoidAlgebra.single g.1 ⟨b.coeff g.1, hbF g.1 g.2⟩
  let embK : MonoidAlgebra F G →+* MonoidAlgebra K G := MonoidAlgebra.mapRingHom G F.subtype
  let embC : MonoidAlgebra F G →+* MonoidAlgebra ℂ G := MonoidAlgebra.mapRingHom G φ
  have hmap_a : embK aF = a := by
    dsimp only [aF, embK]
    rw [map_sum]
    have hterm : ∀ g ∈ a.coeff.support.attach,
        MonoidAlgebra.mapRingHom G F.subtype
          (MonoidAlgebra.single g.1 ⟨a.coeff g.1, haF g.1 g.2⟩) =
        MonoidAlgebra.single g.1 (a.coeff g.1) := by
      intro g _
      apply MonoidAlgebra.ext
      apply Finsupp.ext; intro x
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_attach a.coeff.support (fun g => MonoidAlgebra.single g (a.coeff g))]
    exact MonoidAlgebra.sum_coeff_single a
  have hmap_b : embK bF = b := by
    dsimp only [bF, embK]
    rw [map_sum]
    have hterm : ∀ g ∈ b.coeff.support.attach,
        MonoidAlgebra.mapRingHom G F.subtype
          (MonoidAlgebra.single g.1 ⟨b.coeff g.1, hbF g.1 g.2⟩) =
        MonoidAlgebra.single g.1 (b.coeff g.1) := by
      intro g _
      apply MonoidAlgebra.ext
      apply Finsupp.ext; intro x
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_attach b.coeff.support (fun g => MonoidAlgebra.single g (b.coeff g))]
    exact MonoidAlgebra.sum_coeff_single b
  have hembK_inj : Function.Injective embK := by
    intro x y hxy
    apply MonoidAlgebra.ext
    apply Finsupp.ext; intro g
    have hg := congrArg (fun f : MonoidAlgebra K G => f.coeff g) hxy
    exact F.subtype_injective (by simpa [embK] using hg)
  have hembC_inj : Function.Injective embC := by
    intro x y hxy
    apply MonoidAlgebra.ext
    apply Finsupp.ext; intro g
    have hg := congrArg (fun f : MonoidAlgebra ℂ G => f.coeff g) hxy
    exact φ.injective (by simpa [embC] using hg)
  have habF : aF * bF = 0 := hembK_inj (by rw [map_mul, map_zero, hmap_a, hmap_b, hab])
  have habC : embC aF * embC bF = 0 := by rw [← map_mul, habF, map_zero]
  rcases hC (embC aF) (embC bF) habC with h0 | h0
  · left
    have haF0 : aF = 0 := hembC_inj (by rw [h0, map_zero])
    rw [← hmap_a, haF0, map_zero]
  · right
    have hbF0 : bF = 0 := hembC_inj (by rw [h0, map_zero])
    rw [← hmap_b, hbF0, map_zero]

/-! ## Section 3: Unconditional Discharge of Unique-Product, Left-Orderable, and Torsion-Free Abelian Groups -/

/-- Every unique-product group has no nonzero zero divisors in `K[G]`. -/
theorem noZeroDivisors_of_uniqueProds {K G : Type*} [Field K] [Group G] [UniqueProds G]
    (a b : MonoidAlgebra K G) (hab : a * b = 0) : a = 0 ∨ b = 0 :=
  mul_eq_zero.1 hab

/-- Every left-orderable group has the unique-product property (`UniqueProds G`). -/
theorem uniqueProds_of_leftOrderable {G : Type*} [Group G]
    (lo : LinearOrder G) (hmul : ∀ a b c : G, @LE.le G lo.toLE a b → @LE.le G lo.toLE (c * a) (c * b)) :
    UniqueProds G := by
  let _ : LinearOrder G := lo
  have hlt_mul : ∀ a b c : G, a < b → c * a < c * b := by
    intro a b c h
    refine lt_of_le_of_ne (hmul a b c (le_of_lt h)) ?_
    intro heq
    exact ne_of_lt h (mul_left_cancel heq)
  refine ⟨fun {A B} hA hB => ?_⟩
  let bmax : G := B.max' hB
  have hbmax_mem : bmax ∈ B := Finset.max'_mem B hB
  have himg_ne : (A.image (fun a => a * bmax)).Nonempty := hA.image _
  let mmax : G := (A.image (fun a => a * bmax)).max' himg_ne
  have hmmax_mem : mmax ∈ A.image (fun a => a * bmax) := Finset.max'_mem _ himg_ne
  rcases Finset.mem_image.1 hmmax_mem with ⟨a0, ha0_mem, ha0_eq⟩
  refine ⟨a0, ha0_mem, bmax, hbmax_mem, ?_⟩
  intro a b ha hb heq
  have hb_le : b ≤ bmax := Finset.le_max' B b hb
  have h1 : a * b ≤ a * bmax := hmul b bmax a hb_le
  have h2 : a * bmax ≤ mmax :=
    Finset.le_max' (A.image (fun x => x * bmax)) (a * bmax)
      (Finset.mem_image_of_mem (fun x => x * bmax) ha)
  have hb_eq : b = bmax := by
    by_contra hne
    have hblt : b < bmax := lt_of_le_of_ne hb_le hne
    have hstrict : a * b < a * bmax := hlt_mul b bmax a hblt
    have hlt_m : a * b < a0 * bmax := by
      rw [ha0_eq]
      exact lt_of_lt_of_le hstrict h2
    exact ne_of_lt hlt_m heq
  subst hb_eq
  exact ⟨mul_right_cancel heq, rfl⟩

/-- Every left-orderable group satisfies Kaplansky's zero-divisor conjecture over every field `K`. -/
theorem noZeroDivisors_of_leftOrderable {K G : Type*} [Field K] [Group G]
    (lo : LinearOrder G) (hmul : ∀ a b c : G, @LE.le G lo.toLE a b → @LE.le G lo.toLE (c * a) (c * b))
    (a b : MonoidAlgebra K G) (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  have : UniqueProds G := uniqueProds_of_leftOrderable lo hmul
  exact noZeroDivisors_of_uniqueProds a b hab

/-- Every finitely generated torsion-free abelian group is left-orderable (hence `UniqueProds`),
    via the structure theorem (`Module.Free ℤ`) and lexicographic order on `Fin r → ℤ`. -/
theorem uniqueProds_of_commGroup_fg_torsionFree {G : Type} [CommGroup G]
    (hfg : Group.FG G) (htf : ∀ g : G, IsOfFinOrder g → g = 1) :
    UniqueProds G := by
  have hadd_fg : AddGroup.FG (Additive G) := by
    rcases hfg with ⟨S, hS⟩
    refine ⟨S.image Additive.ofMul, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : Additive.toMul x ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
    refine Subgroup.closure_induction
      (p := fun g _ => Additive.ofMul g ∈ AddSubgroup.closure ((S.image Additive.ofMul : Finset (Additive G)) : Set (Additive G)))
      ?_ ?_ ?_ ?_ hx
    · intro g hg
      apply AddSubgroup.subset_closure
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨g, Finset.mem_coe.1 hg, rfl⟩
    · exact AddSubgroup.zero_mem _
    · intro u v _ _ ihu ihv
      exact AddSubgroup.add_mem _ ihu ihv
    · intro u _ ihu
      exact AddSubgroup.neg_mem _ ihu
  have : AddGroup.FG (Additive G) := hadd_fg
  have : Module.Finite ℤ (Additive G) := Module.Finite.iff_addGroup_fg.2 hadd_fg
  have : IsAddTorsionFree (Additive G) := ⟨fun n hn x y hxy => by
    dsimp only at hxy
    have hsub : n • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
    have hpow : (Additive.toMul (x - y)) ^ n = 1 := by
      have := congrArg Additive.toMul hsub
      simpa [toMul_nsmul] using this
    have h1 : Additive.toMul (x - y) = 1 :=
      htf (Additive.toMul (x - y)) (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, hpow⟩)
    exact sub_eq_zero.1 (Additive.toMul.injective (by simpa using h1))⟩
  have : Module.Free ℤ (Additive G) := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ (Additive G)
  let e : Additive G ≃ₗ[ℤ] (Module.Free.ChooseBasisIndex ℤ (Additive G) →₀ ℤ) := b.repr
  let _instFin : Fintype (Module.Free.ChooseBasisIndex ℤ (Additive G)) := inferInstance
  let n := Fintype.card (Module.Free.ChooseBasisIndex ℤ (Additive G))
  let eIdx := Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (Additive G))
  let f : G → Lex (Fin n → ℤ) := fun g =>
    toLex (fun i => e (Additive.ofMul g) (eIdx.symm i))
  have hf_inj : Function.Injective f := by
    intro g1 g2 h
    apply Additive.ofMul.injective
    apply e.injective
    ext idx
    have hi := congrFun (ofLex.congr_arg h) (eIdx idx)
    simpa [f] using hi
  have hf_mul : ∀ g1 g2 : G, f (g1 * g2) = f g1 + f g2 := by
    intro g1 g2
    apply ofLex.injective
    ext i
    change e (Additive.ofMul (g1 * g2)) (eIdx.symm i) =
      e (Additive.ofMul g1) (eIdx.symm i) + e (Additive.ofMul g2) (eIdx.symm i)
    simp [map_add]
  let lo : LinearOrder G := LinearOrder.lift' f hf_inj
  refine uniqueProds_of_leftOrderable lo ?_
  intro a b c hab
  change f a ≤ f b at hab
  change f (c * a) ≤ f (c * b)
  rw [hf_mul, hf_mul]
  exact add_le_add le_rfl hab

/-- Every torsion-free abelian group satisfies Kaplansky's zero-divisor conjecture over every field. -/
theorem noZeroDivisors_of_commGroup_torsionFree {K G : Type} [Field K] [CommGroup G]
    (htf : ∀ g : G, IsOfFinOrder g → g = 1)
    (a b : MonoidAlgebra K G) (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  let S : Finset G := a.coeff.support ∪ b.coeff.support
  let H : Subgroup G := Subgroup.closure (S : Set G)
  have haH : ∀ g ∈ a.coeff.support, g ∈ H := fun g hg =>
    Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_union_left _ hg))
  have hbH : ∀ g ∈ b.coeff.support, g ∈ H := fun g hg =>
    Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_union_right _ hg))
  have hH_fg : Group.FG H := fg_closure_finset S
  have hH_tf : ∀ h : H, IsOfFinOrder h → h = 1 := by
    intro h hh
    rcases isOfFinOrder_iff_pow_eq_one.1 hh with ⟨n, hn, hpow⟩
    have hpowG : (h : G) ^ n = 1 := by simpa using congrArg Subtype.val hpow
    exact Subtype.ext (htf h.1 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hpowG⟩))
  have : UniqueProds H := uniqueProds_of_commGroup_fg_torsionFree hH_fg hH_tf
  let a' : MonoidAlgebra K H := restrictToSubgroup H a haH
  let b' : MonoidAlgebra K H := restrictToSubgroup H b hbH
  have hmap_inj : Function.Injective (MonoidAlgebra.mapDomainRingHom K H.subtype) := by
    intro x y hxy
    apply MonoidAlgebra.ext
    exact Finsupp.mapDomain_injective Subtype.val_injective (congrArg MonoidAlgebra.coeff hxy)
  have hab' : a' * b' = 0 := hmap_inj (by
    rw [map_mul, map_zero, mapDomain_restrictToSubgroup, mapDomain_restrictToSubgroup]; exact hab)
  rcases noZeroDivisors_of_uniqueProds a' b' hab' with h0 | h0
  · left
    rw [← mapDomain_restrictToSubgroup H a haH]
    change MonoidAlgebra.mapDomainRingHom K H.subtype a' = 0
    rw [h0, map_zero]
  · right
    rw [← mapDomain_restrictToSubgroup H b hbH]
    change MonoidAlgebra.mapDomainRingHom K H.subtype b' = 0
    rw [h0, map_zero]

/-! ## Section 4: Positive-Definite *-Involution & Kaplansky Trace Identity on `ℂ[G]` -/

/-- Canonical *-involution on `ℂ[G]` defined by `(a*)_g = conj(a_{g⁻¹})`. -/
private noncomputable def starAlg {G : Type*} [Group G] (a : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  ∑ g ∈ a.coeff.support, MonoidAlgebra.single g⁻¹ (star (a.coeff g))

private lemma starAlg_coeff {G : Type*} [Group G] (a : MonoidAlgebra ℂ G) (g : G) :
    (starAlg a).coeff g = star (a.coeff g⁻¹) := by
  unfold starAlg
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hg : g⁻¹ ∈ a.coeff.support
  · rw [Finset.sum_eq_single g⁻¹]
    · simp [MonoidAlgebra.coeff_single]
    · intro h _ hne
      have hne' : h⁻¹ ≠ g := fun heq => hne (by rw [← heq, inv_inv])
      simp [MonoidAlgebra.coeff_single, hne']
    · intro h; exact (h hg).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : a.coeff g⁻¹ = 0 := Finsupp.notMem_support_iff.1 hg
      rw [h0, star_zero]
    · intro h hh
      have hne' : h⁻¹ ≠ g := fun heq => hg (by rw [← heq, inv_inv]; exact hh)
      simp [MonoidAlgebra.coeff_single, hne']

/-- **Kaplansky Positive-Definite Trace Identity**:
    `tr(a * a*) = (a * a*).coeff 1 = ∑_{g ∈ supp(a)} ‖a_g‖²`. -/
theorem trace_mul_starAlg {G : Type*} [Group G] (a : MonoidAlgebra ℂ G) :
    (a * starAlg a).coeff 1 = ∑ g ∈ a.coeff.support, ((‖a.coeff g‖ : ℝ) ^ 2 : ℂ) := by
  rw [MonoidAlgebra.coeff_mul]
  change ∑ x ∈ a.coeff.support, ∑ y ∈ (starAlg a).coeff.support,
      (if x * y = 1 then a.coeff x * (starAlg a).coeff y else 0) =
    ∑ g ∈ a.coeff.support, ((‖a.coeff g‖ : ℝ) ^ 2 : ℂ)
  have hsum : ∀ x ∈ a.coeff.support,
      (∑ y ∈ (starAlg a).coeff.support, if x * y = 1 then a.coeff x * (starAlg a).coeff y else 0) =
        ((‖a.coeff x‖ : ℝ) ^ 2 : ℂ) := by
    intro x hx
    have hxinv : x⁻¹ ∈ (starAlg a).coeff.support := by
      rw [Finsupp.mem_support_iff, starAlg_coeff, inv_inv]
      exact star_ne_zero.2 (Finsupp.mem_support_iff.1 hx)
    rw [Finset.sum_eq_single x⁻¹]
    · rw [mul_inv_cancel, if_pos rfl, starAlg_coeff, inv_inv, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    · intro y _ hy
      have hne : x * y ≠ 1 := fun h => hy (eq_inv_of_mul_eq_one_right h)
      rw [if_neg hne]
    · intro h; exact (h hxinv).elim
  exact Finset.sum_congr rfl hsum

/-- Positive-definiteness of the involution on `ℂ[G]`: `a * a* = 0 ↔ a = 0`. -/
theorem mul_starAlg_eq_zero_iff {G : Type*} [Group G] (a : MonoidAlgebra ℂ G) :
    a * starAlg a = 0 ↔ a = 0 := by
  constructor
  · intro h0
    have htr : (a * starAlg a).coeff 1 = 0 := by rw [h0]; simp
    rw [trace_mul_starAlg] at htr
    have hreal : ∑ g ∈ a.coeff.support, ‖a.coeff g‖ ^ 2 = 0 := by
      apply Complex.ofReal_injective
      simpa [Complex.ofReal_sum, Complex.ofReal_pow] using htr
    have hall : ∀ g ∈ a.coeff.support, ‖a.coeff g‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => sq_nonneg _)).1 hreal
    apply MonoidAlgebra.ext
    ext g
    by_cases hg : g ∈ a.coeff.support
    · have hng : ‖a.coeff g‖ = 0 := sq_eq_zero_iff.1 (hall g hg)
      simpa using norm_eq_zero.1 hng
    · simpa using Finsupp.notMem_support_iff.1 hg
  · intro h0
    rw [h0, zero_mul]

/-- Positive-definiteness on the left: `a* * a = 0 ↔ a = 0`. -/
theorem starAlg_mul_eq_zero_iff {G : Type*} [Group G] (a : MonoidAlgebra ℂ G) :
    starAlg a * a = 0 ↔ a = 0 := by
  have hinv : starAlg (starAlg a) = a := by
    apply MonoidAlgebra.ext
    ext g
    rw [starAlg_coeff, starAlg_coeff, inv_inv, star_star]
  have h1 := mul_starAlg_eq_zero_iff (starAlg a)
  rw [hinv] at h1
  constructor
  · intro h
    have hs0 : starAlg a = 0 := h1.1 h
    rw [← hinv, hs0]
    apply MonoidAlgebra.ext
    ext g
    rw [starAlg_coeff]; simp
  · intro h
    rw [h, mul_zero]

/-- **Self-Adjoint Reduction**: any zero-divisor pair `a * b = 0` in `ℂ[G]` induces a positive
    self-adjoint zero-divisor pair `p = a* a`, `q = b b*` with `p * q = 0`, `p = 0 ↔ a = 0`,
    and `q = 0 ↔ b = 0`. -/
theorem selfAdjoint_zero_divisor_reduction {G : Type*} [Group G]
    (a b : MonoidAlgebra ℂ G) (hab : a * b = 0) :
    (starAlg a * a) * (b * starAlg b) = 0 ∧
      (starAlg a * a = 0 ↔ a = 0) ∧
      (b * starAlg b = 0 ↔ b = 0) := by
  refine ⟨?_, starAlg_mul_eq_zero_iff a, mul_starAlg_eq_zero_iff b⟩
  calc (starAlg a * a) * (b * starAlg b)
      = starAlg a * (a * b) * starAlg b := by simp [mul_assoc]
    _ = 0 := by rw [hab, mul_zero, zero_mul]

/-! ## Section 5: Reduction Hypotheses (`H1`, `H2`) and Main Assembly -/

/-- `H1` (Settled: Farkas–Snider 1976, Cliff 1980, Kropholler–Linnell–Moody 1988):
    Kaplansky's zero-divisor conjecture over `ℂ` for finitely generated, torsion-free,
    solvable, non-unique-product groups (covering Promislow / Hantzsche–Wendt crystallographic
    groups and all torsion-free solvable groups). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → (∀ g : G, IsOfFinOrder g → g = 1) →
    Group.IsSolvable G → ¬ UniqueProds G →
    ∀ a b : MonoidAlgebra ℂ G, a * b = 0 → a = 0 ∨ b = 0

/-- `H2` (Open Frontier):
    Kaplansky's zero-divisor conjecture over `ℂ` for finitely generated, torsion-free,
    non-solvable, non-unique-product groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → (∀ g : G, IsOfFinOrder g → g = 1) →
    ¬ Group.IsSolvable G → ¬ UniqueProds G →
    ∀ a b : MonoidAlgebra ℂ G, a * b = 0 → a = 0 ∨ b = 0

theorem main : H1 → H2 → type_of% @OMA.S_kaplansky_zero_divisor_conjecture.main := by
  intro h1 h2 K _ _ G _ htf a b hab
  refine fg_subgroup_reduction htf a b hab ?_
  intro H _ hfg hH_tf x y hxy
  refine lefschetz_complex_reduction x y hxy ?_
  intro xc yc hxyc
  by_cases hup : UniqueProds H
  · exact noZeroDivisors_of_uniqueProds xc yc hxyc
  · by_cases hsol : Group.IsSolvable H
    · exact h1 H hfg hH_tf hsol hup xc yc hxyc
    · exact h2 H hfg hH_tf hsol hup xc yc hxyc

end OMA.R_kaplansky_zero_divisor_conjecture_R1
