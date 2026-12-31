import OMAStatements.S_taylor_totally_split_solvable_points

-- Reduction taylor-totally-split-solvable-points.R1 of Taylor's question: is the field of totally S-split solvable numbers PSC?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_taylor_totally_split_solvable_points_R1

open Polynomial IntermediateField
open scoped TensorProduct

lemma permFour : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have hk : Group.IsSolvable (alternatingGroup.kleinFour (Fin 4)) := by
    have h := (alternatingGroup.kleinFour_isKleinFour h4).isMulCommutative
    exact Group.isSolvable_of_comm h.is_comm.comm
  have ha : Group.IsSolvable (alternatingGroup (Fin 4)) := by
    refine Group.isSolvable_of_ker_le_range (alternatingGroup.kleinFour (Fin 4)).subtype
      Abelianization.of ?_
    rw [Abelianization.ker_of, Subgroup.range_subtype, alternatingGroup.kleinFour_eq_commutator h4]
  refine Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 4)).subtype Equiv.Perm.sign ?_
  rw [Subgroup.range_subtype]
  exact le_rfl

lemma smallGal {F : Type} [Field F] (p : F[X]) (hp : p.natDegree ≤ 4) :
    Group.IsSolvable p.Gal := by
  classical
  let K := AlgebraicClosure F
  have : Fact ((p.map (algebraMap F K)).Splits) := ⟨IsAlgClosed.splits _⟩
  let := (p.rootSet_finite K).fintype
  have bound : Fintype.card (p.rootSet K) ≤ Fintype.card (Fin 4) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_fin]
    exact (p.ncard_rootSet_le K).trans hp
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le bound
  have h₄ := permFour
  have hperm : Group.IsSolvable (Equiv.Perm (p.rootSet K)) :=
    Group.isSolvable_of_isSolvable_injective (Equiv.Perm.viaEmbeddingHom_injective j)
  exact Group.isSolvable_of_isSolvable_injective (Gal.galActionHom_injective p K)

lemma factorGal {K : Type} [Field K] (p : K[X])
    (h : ∀ t : K[X], Irreducible t → t ∣ p → t.natDegree ≤ 4) :
    Group.IsSolvable p.Gal := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact smallGal _ (by simp)
  | unit u hu => exact smallGal _ (by rw [natDegree_eq_zero_of_isUnit hu]; decide)
  | mul a i _ hi ih =>
    exact gal_mul_isSolvable (smallGal _ (h i hi (dvd_mul_right i a)))
      (ih fun t ht hta => h t ht (dvd_mul_of_dvd_right hta i))

-- The auxiliary splitting field need not split at the local places.
-- Only the original modulus will be used to construct the final field.
lemma towerGal (q r : ℚ[X]) (hq : q ≠ 0) (hr : r ≠ 0)
    (sq : Group.IsSolvable q.Gal)
    (h : ∀ t : q.SplittingField[X], Irreducible t →
      t ∣ r.map (algebraMap ℚ q.SplittingField) → t.natDegree ≤ 4) :
    Group.IsSolvable r.Gal := by
  have hqr := mul_ne_zero hq hr
  have hs : Group.IsSolvable (q * r).Gal := by
    refine gal_isSolvable_tower q (q * r) ?_ sq ?_
    · exact (SplittingField.splits _).of_dvd (Polynomial.map_ne_zero hqr)
        (Polynomial.map_dvd _ (dvd_mul_right q r))
    · rw [Polynomial.map_mul]
      refine gal_mul_isSolvable ?_ (factorGal _ h)
      have hs := SplittingField.splits q
      exact gal_isSolvable_of_splits (q := (1 : q.SplittingField[X])) ⟨hs.map _⟩
        (smallGal _ (by simp))
  exact @Group.isSolvable_of_surjective _ _ _ _ _ (Gal.restrictDvd_surjective (dvd_mul_left r q) hqr) hs

lemma constantSection (F : ℚ[X][X]) (g : ℚ[X]) (a : ℚ) (hg : g.eval a ≠ 0) :
    ∃ u v : ℚ[X], F.map (evalRingHom a) ∣ F.eval₂ (aeval (R := ℚ) u).toRingHom v ∧
      IsCoprime (F.map (evalRingHom a)) (g.comp u) := by
  refine ⟨C a, X, ?_, ?_⟩
  · have e : (aeval (R := ℚ) (C a : ℚ[X])).toRingHom = C.comp (evalRingHom a) := by
      apply RingHom.ext
      intro p
      change aeval (C a : ℚ[X]) p = C (eval a p)
      rw [Polynomial.aeval_def, Polynomial.algebraMap_eq, eval₂_at_apply]
    rw [e, ← Polynomial.eval₂_map, eval₂_C_X]
  · rw [comp_C]
    exact ⟨0, C (g.eval a)⁻¹, by simp [← C_mul, hg]⟩

lemma smallerModulus {r t G : ℚ[X]} (htr : t ∣ r) (h : IsCoprime r G) :
    IsCoprime t G := by
  obtain ⟨z, rfl⟩ := htr
  obtain ⟨a, b, h⟩ := h
  exact ⟨a * z, b, by rw [mul_right_comm, mul_assoc]; exact h⟩

lemma derivedFactor {r t : ℚ[X]} (htr : t ∣ r) (hr : r ≠ 0) (n : ℕ) :
    Nat.card (derivedSeries t.Gal n) ≤ Nat.card (derivedSeries r.Gal n) := by
  rw [← map_derivedSeries_eq (Gal.restrictDvd_surjective htr hr) n]
  exact Nat.card_le_card_of_surjective _ ((Gal.restrictDvd htr).subgroupMap_surjective _)

-- Minimise over both the modulus and the index in the derived series.
-- Restriction to a factor is surjective, so an irreducible factor still
-- attains the minimum. The next subgroup has to be the same size.
lemma dropToSolvable (P : ℚ[X] → Prop)
    (start : ∃ r, P r)
    (pos : ∀ r, P r → 0 < r.natDegree)
    (down : ∀ r t, P r → t ∣ r → Irreducible t → P t)
    (drop : ∀ (r : ℚ[X]) (n : ℕ), P r → Irreducible r →
      4 < r.natDegree →
      derivedSeries r.Gal (n + 1) = derivedSeries r.Gal n →
      derivedSeries r.Gal n ≠ ⊥ →
      ∃ (s : ℚ[X]) (k : ℕ), P s ∧
        Nat.card (derivedSeries s.Gal k) < Nat.card (derivedSeries r.Gal n)) :
    ∃ r, P r ∧ Group.IsSolvable r.Gal := by
  classical
  let W : ℕ → Prop := fun m => ∃ (r : ℚ[X]) (n : ℕ), P r ∧ Nat.card (derivedSeries r.Gal n) = m
  have hw : ∃ m, W m := by
    obtain ⟨r, h⟩ := start
    exact ⟨_, r, 0, h, rfl⟩
  obtain ⟨s, n, hs, hn⟩ := Nat.find_spec hw
  have hspos := pos s hs
  have hs0 : s ≠ 0 := by rintro rfl; simp at hspos
  obtain ⟨r, hir, hrs⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun h => (natDegree_eq_zero_of_isUnit h).not_gt hspos) hs0
  have hr := down s r hs hrs hir
  have best (u : ℚ[X]) (k : ℕ) (hu : P u) :
      Nat.card (derivedSeries r.Gal n) ≤ Nat.card (derivedSeries u.Gal k) :=
    (derivedFactor hrs hs0 n).trans (hn.le.trans (Nat.find_min' hw ⟨u, k, hu, rfl⟩))
  have stable : derivedSeries r.Gal (n + 1) = derivedSeries r.Gal n :=
    Subgroup.eq_of_le_of_card_ge (derivedSeries_antitone _ (Nat.le_succ n)) (best r (n + 1) hr)
  refine ⟨r, hr, ?_⟩
  by_contra bad
  have large : 4 < r.natDegree :=
    lt_of_not_ge fun h => bad (smallGal r h)
  have nontriv : derivedSeries r.Gal n ≠ ⊥ :=
    fun h => bad ((Group.isSolvable_def _).mpr ⟨n, h⟩)
  obtain ⟨u, k, hu, lt⟩ := drop r n hr hir large stable nontriv
  exact lt.not_ge (best u k hu)

lemma openPoint {B K : Type} [CommRing B] [Algebra ℚ B] [Field K] [Algebra ℚ K]
    (g : B) (u : B →ₐ[ℚ] K) (h : u g ≠ 0) :
    Nonempty (Localization.Away g →ₐ[ℚ] K) := by
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := u) ?_⟩
  rintro ⟨z, n, rfl⟩
  exact isUnit_iff_ne_zero.mpr (by simp [h])

lemma fromCongruence {K : Type} [Field K] [Algebra ℚ K]
    (F : ℚ[X][X]) (g r u v : ℚ[X]) (a : K) (hroot : aeval a r = 0)
    (hd : r ∣ F.eval₂ (aeval (R := ℚ) u).toRingHom v) (hc : IsCoprime r (g.comp u)) :
    Nonempty (Localization.Away (AdjoinRoot.of F g) →ₐ[ℚ] K) := by
  let x := aeval a u
  let y := aeval a v
  have e : (aeval (R := ℚ) a).toRingHom.comp (aeval (R := ℚ) u).toRingHom =
      (aeval (R := ℚ) x).toRingHom := by
    apply RingHom.ext
    intro p
    exact (aeval_algHom_apply (aeval (R := ℚ) a) u p).symm
  have h : F.eval₂ (aeval (R := ℚ) x).toRingHom y = 0 := by
    rw [← e, show y = (aeval (R := ℚ) a).toRingHom v from rfl, ← Polynomial.hom_eval₂]
    obtain ⟨d, hd⟩ := hd
    rw [hd, map_mul]
    change aeval a r * _ = 0
    rw [hroot, zero_mul]
  let w := (AdjoinRoot.lift (aeval (R := ℚ) x).toRingHom y h).toRatAlgHom
  apply openPoint _ w
  dsimp only [w]
  rw [RingHom.toRatAlgHom_apply, AdjoinRoot.lift_of]
  have hu := hc.map (aeval (R := ℚ) a).toRingHom
  change IsCoprime (aeval a r) (aeval a (g.comp u)) at hu
  rw [hroot, isCoprime_zero_left, aeval_comp] at hu
  exact hu.ne_zero

-- The statement of jointField on line 170 suggested adjoining the root set.
-- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/mo-500472.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.lean
lemma inClosure (r : ℚ[X]) (hr : 0 < r.natDegree) (hs : Group.IsSolvable r.Gal) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ L ∧
      IsGalois ℚ L ∧ Group.IsSolvable (L ≃ₐ[ℚ] L) ∧ (∃ a : L, aeval a r = 0) ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K], (r.map (algebraMap ℚ K)).Splits →
        Nonempty (L →ₐ[ℚ] K) := by
  let L := IntermediateField.adjoin ℚ (r.rootSet (AlgebraicClosure ℚ))
  let : IsSplittingField ℚ L r :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional L r
  let : Normal ℚ L := Normal.of_isSplittingField r
  refine ⟨L, inferInstance, IsGalois.mk, ?_, ?_, fun K _ _ h => ⟨IsSplittingField.lift L r h⟩⟩
  · let e := (IsSplittingField.algEquiv L r).autCongr
    exact @Group.isSolvable_of_isSolvable_injective _ _ _ _ e.toMonoidHom e.injective hs
  · obtain ⟨a, ha⟩ := (IsSplittingField.splits L r).exists_eval_eq_zero
      (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_map]; exact hr)))
    exact ⟨a, by rw [aeval_def, eval₂_eq_eval_map]; exact ha⟩

-- Seek a map from an open plane curve to the variety. The fibre at zero
-- should be reduced and split at each prescribed place. Its Galois group
-- is unrestricted. One route is to cut to a curve and choose a pencil
-- with a locally split divisor, keeping that divisor in the affine chart.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (b : Bool), (∀ p ∈ S, Nat.Prime p) →
  ∀ (A : Type) [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A],
    IsDomain (AlgebraicClosure ℚ ⊗[ℚ] A) →
    (∀ p ∈ S, ∀ [Fact p.Prime], Nonempty (A →ₐ[ℚ] ℚ_[p])) →
    (b = true → Nonempty (A →ₐ[ℚ] ℝ)) →
    ∃ (F : ℚ[X][X]) (g : ℚ[X]),
      let f := F.map (evalRingHom 0)
      F.Monic ∧ Irreducible (F.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))) ∧
      0 < f.natDegree ∧ f.Separable ∧ g.eval 0 ≠ 0 ∧
      (∀ p ∈ S, ∀ [Fact p.Prime], (f.map (algebraMap ℚ ℚ_[p])).Splits) ∧
      (b = true → (f.map (algebraMap ℚ ℝ)).Splits) ∧
      Nonempty (A →ₐ[ℚ] Localization.Away (AdjoinRoot.of F g))

-- A hit is a polynomial solution modulo a nonconstant polynomial r
-- that splits at the required places. Coprimality keeps g invertible.
-- On a curve where no rational line section passes the factor test,
-- ask for one strict decrease in the order of a stable nontrivial
-- derived subgroup. The new modulus may even be reducible.
def H2 : Prop :=
  ∀ (S : Finset ℕ) (b : Bool), (∀ p ∈ S, Nat.Prime p) →
  ∀ (F : ℚ[X][X]) (g : ℚ[X]),
    let f := F.map (evalRingHom 0)
    let split := fun r : ℚ[X] =>
      (∀ p ∈ S, ∀ [Fact p.Prime], (r.map (algebraMap ℚ ℚ_[p])).Splits) ∧
      (b = true → (r.map (algebraMap ℚ ℝ)).Splits)
    let hit := fun r : ℚ[X] => 0 < r.natDegree ∧ split r ∧
      ∃ u v : ℚ[X], r ∣ F.eval₂ (aeval (R := ℚ) u).toRingHom v ∧ IsCoprime r (g.comp u)
    F.Monic → Irreducible (F.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))) →
    0 < f.natDegree → f.Separable → g.eval 0 ≠ 0 → split f →
    (∀ u v p : ℚ[X], u.natDegree ≤ 1 → v.natDegree ≤ 1 →
      Irreducible p → p ∣ F.eval₂ (aeval (R := ℚ) u).toRingHom v →
      IsCoprime p (g.comp u) → split p →
      ∀ q : ℚ[X], q ≠ 0 → Group.IsSolvable q.Gal →
        ∃ t : q.SplittingField[X], Irreducible t ∧
          t ∣ p.map (algebraMap ℚ q.SplittingField) ∧ 4 < t.natDegree) →
    ∀ (r : ℚ[X]) (n : ℕ), hit r → Irreducible r → 4 < r.natDegree →
      derivedSeries r.Gal (n + 1) = derivedSeries r.Gal n →
      derivedSeries r.Gal n ≠ ⊥ →
      ∃ (s : ℚ[X]) (k : ℕ), hit s ∧
        Nat.card (derivedSeries s.Gal k) < Nat.card (derivedSeries r.Gal n)

theorem main : H1 → H2 → type_of% @OMA.S_taylor_totally_split_solvable_points.main := by
  intro geo arith S b hS A _ _ _ hdom hp hinf
  obtain ⟨F, g, hmon, hir, hpos, hsep, hg, hp0, hr0, ⟨chart⟩⟩ :=
    geo S b hS A hdom hp hinf
  let split := fun r : ℚ[X] =>
    (∀ p ∈ S, ∀ [Fact p.Prime], (r.map (algebraMap ℚ ℚ_[p])).Splits) ∧
    (b = true → (r.map (algebraMap ℚ ℝ)).Splits)
  let hit := fun r : ℚ[X] => 0 < r.natDegree ∧ split r ∧
    ∃ u v : ℚ[X], r ∣ F.eval₂ (aeval (R := ℚ) u).toRingHom v ∧ IsCoprime r (g.comp u)
  have start : ∃ r, hit r :=
    ⟨F.map (evalRingHom 0), hpos, ⟨hp0, hr0⟩, constantSection F g 0 hg⟩
  have down : ∀ r t, hit r → t ∣ r → Irreducible t → hit t := by
    rintro r t ⟨hr, ⟨hp', hr'⟩, u, v, hd, hc⟩ ht hi
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr
    refine ⟨hi.natDegree_pos, ⟨?_, ?_⟩, u, v, ht.trans hd, smallerModulus ht hc⟩
    · intro p hmem inst
      exact (hp' p hmem).of_dvd (Polynomial.map_ne_zero hr0) (Polynomial.map_dvd _ ht)
    · intro hb
      exact (hr' hb).of_dvd (Polynomial.map_ne_zero hr0) (Polynomial.map_dvd _ ht)
  have solved : ∃ r, hit r ∧ Group.IsSolvable r.Gal := by
    by_contra bad
    have obstruction (u v p : ℚ[X]) (_hu : u.natDegree ≤ 1) (_hv : v.natDegree ≤ 1)
        (hi : Irreducible p) (hd : p ∣ F.eval₂ (aeval (R := ℚ) u).toRingHom v)
        (hc : IsCoprime p (g.comp u)) (hsp : split p)
        (q : ℚ[X]) (hq : q ≠ 0) (sq : Group.IsSolvable q.Gal) :
        ∃ t : q.SplittingField[X], Irreducible t ∧
          t ∣ p.map (algebraMap ℚ q.SplittingField) ∧ 4 < t.natDegree := by
      by_contra! small
      exact bad ⟨p, ⟨hi.natDegree_pos, hsp, u, v, hd, hc⟩,
        towerGal q p hq hi.ne_zero sq small⟩
    exact bad (dropToSolvable hit start (fun _ h => h.1) down
      (arith S b hS F g hmon hir hpos hsep hg ⟨hp0, hr0⟩ obstruction))
  obtain ⟨r, ⟨hr, ⟨hpr, hrr⟩, u, v, hd, hc⟩, hs⟩ := solved
  obtain ⟨L, hfin, hgal, hsol, ⟨a, ha⟩, hlift⟩ := inClosure r hr hs
  obtain ⟨point⟩ := fromCongruence F g r u v a ha hd hc
  exact ⟨L, hfin, hgal, hsol, fun p h _ => hlift _ (hpr p h),
    fun h => hlift _ (hrr h), ⟨point.comp chart⟩⟩

end OMA.R_taylor_totally_split_solvable_points_R1
