import OMAStatements.S_mo_209304
import Mathlib
open OMA.S_mo_209304 Subgroup Filter
open scoped commutatorElement IsMulCommutative

lemma w {G : Type*} [CommGroup G] (a b : G) : a = firstWord a b^(-5:ℤ) * secondWord a b^(-3:ℤ) ∧ b = firstWord a b^3 * secondWord a b^2 ∧ target a b = firstWord a b * secondWord a b := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Additive.ofMul.injective <;> simp only [firstWord, secondWord, target, ofMul_mul, ofMul_zpow, ofMul_pow] <;> abel

abbrev T (n : ℕ) (u v : F) := target x y * (conjugateProduct (firstWord x y) (secondWord x y) u v)⁻¹ ∈ lower (n+1)

abbrev Q (n : ℕ) := F ⧸ lower (G := F) (n+2)

lemma c {n : ℕ} {u v : F} (h : T n u v) : ∃ a b : F, a ∈ lower n ∧ b ∈ lower n ∧ T (n+1) (a*u) (b*v) := by
  let q : F →* Q n := QuotientGroup.mk' _
  have k (a : lower (G := F) n) g : ⁅q a, q g⁆ ∈ center (Q n) := by
    refine mem_center_iff.2 fun z => ?_
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ z
    rw [eq_comm, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 (commutator_mem_commutator (commutator_mem_commutator a.2 (mem_top _)) (mem_top _))
  let P : lower (G := F) n →* F →* center (Q n) := .mk' (fun a => .mk' (fun g => ⟨_, k a g⟩) fun g h => Subtype.ext (by
      change ⁅q a, q (g*h)⁆ = ⁅q a, q g⁆ * ⁅q a, q h⁆
      rw [map_mul, commutatorElement_mul_right_eq_mul_conj, mul_assoc _ (q g), mem_center_iff.1 (k a h), ← mul_assoc, mul_inv_cancel_right])) fun a b => MonoidHom.ext fun g => Subtype.ext (by
      change ⁅q (a*b), q g⁆ = ⁅q a, q g⁆ * ⁅q b, q g⁆
      have := mem_center_iff.1 (k b g)
      rw [map_mul, commutatorElement_mul_left_eq_conj_mul, this, mul_inv_cancel_right, this])
  let B := u * firstWord x y * u⁻¹
  let D := v * secondWord x y * v⁻¹
  let K := ((P.flip B).coprod (P.flip D)).range
  have M a g : P a g ∈ K := by
    have X : P a B ∈ K := ⟨(a, 1), by rw [MonoidHom.coprod_apply, map_one, mul_one]; rfl⟩
    have Y : P a D ∈ K := ⟨(1, a), by rw [MonoidHom.coprod_apply, map_one, one_mul]; rfl⟩
    simp only [B, D, map_mul, map_inv, mul_inv_cancel_comm, firstWord, secondWord, map_zpow, map_pow] at X Y
    have W := w (P a x) (P a y)
    refine (FreeGroup.closure_range_of Bool).ge.trans ((closure_le (K.comap (P a))).2 ?_) (mem_top g)
    rintro _ ⟨_|_, rfl⟩
    · exact W.1.symm.subst (motive := (· ∈ K)) (K.mul_mem (K.zpow_mem X _) (K.zpow_mem Y _))
    · exact W.2.1.symm.subst (motive := (· ∈ K)) (K.mul_mem (K.pow_mem X _) (K.pow_mem Y _))
  obtain ⟨_, ⟨⟨a, b⟩, rfl⟩, z⟩ := (commutator_le.2 fun a h g _ => ⟨_, M ⟨a, h⟩ g, rfl⟩ : ⁅lower n, ⊤⁆ ≤ (K.map (center _).subtype).comap q) h
  refine ⟨a, b, a.2, b.2, (QuotientGroup.eq_one_iff _).1 ?_⟩
  change ⁅q a, _⁆ * ⁅q b, _⁆ = q (_ * _⁻¹) at z
  change q (_ * _⁻¹) = 1
  have : Commute _ (q B) := (mem_center_iff.1 (k b D) _).symm
  rw [map_mul _ (target _ _), map_inv _ (conjugateProduct _ _ _ _), eq_mul_inv_iff_mul_eq] at z
  rw [map_mul, map_inv, mul_inv_eq_one, ← z, conjugateProduct, map_mul q (u * _ * _), this.mul_mul_mul_comm]
  simp only [B, D, conjugateProduct, commutatorElement_def, map_mul, map_inv]
  group

lemma k {p : ℕ} [Fact p.Prime] (I : FinitePQuotient p) : ∀ᶠ m in atTop, ∀ a ∈ lower m, I.project a = 1 := by
  have := I.finite
  obtain ⟨N, h⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 I.pGroup.isNilpotent
  refine eventually_atTop.2 ⟨N, fun m k a b => ?_⟩
  have := Subgroup.lowerCentralSeries.map I.project N ⟨a, Subgroup.lowerCentralSeries_antitone _ k b, rfl⟩
  rwa [h] at this

lemma l {p : ℕ} [Fact p.Prime] (s : ℕ → F) (h : ∀ n, s (n+1) * (s n)⁻¹ ∈ lower n) : ∃ u : ProPElement p, ∀ I, ∀ᶠ m in atTop, I.project (s m) = u.1 I := by
  have (I : FinitePQuotient p) : ∃ c, ∀ᶠ m in atTop, I.project (s m) = c := by
    obtain ⟨N, h'⟩ := eventually_atTop.1 (k I)
    refine ⟨_, eventually_atTop.2 ⟨N, fun m i => Nat.le_induction rfl (fun m i u => ?_) m i⟩⟩
    rw [← u, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    exact h' m i _ (h m)
  choose c hc using this
  refine ⟨⟨c, fun I J h => ?_⟩, hc⟩
  obtain ⟨m, a, b⟩ := ((hc I).and (hc J)).exists
  rw [← a, ← b]
  rfl

-- Successive approximation along the lower central series: modulo the next term the commutator is a bihomomorphism P
-- into the center, and the two words generate the abelianized free group, so each error is a product of two commutators.
theorem OMA.solution : type_of% @OMA.S_mo_209304.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have (n : ℕ) (s : F × F) : ∃ t : F × F, T n s.1 s.2 → T (n+1) t.1 t.2 ∧ t.1 * s.1⁻¹ ∈ lower n ∧ t.2 * s.2⁻¹ ∈ lower n := by
    by_cases h : T n s.1 s.2
    · obtain ⟨a, b, A, B, h⟩ := c h
      exact ⟨(a * s.1, b * s.2), fun _ => ⟨h, by simpa, by simpa⟩⟩
    · exact ⟨1, fun k => (h k).elim⟩
  choose f hf using this
  let S : ℕ → F × F := Nat.rec (1, 1) f
  have E n : T n (S n).1 (S n).2 := by
    induction n with
    | zero =>
      refine (QuotientGroup.eq_one_iff _).1 (show Abelianization.of _ = 1 from ?_)
      rw [map_mul, map_inv, mul_inv_eq_one]
      simpa [S, conjugateProduct, target, firstWord, secondWord] using (w (Abelianization.of x) (Abelianization.of y)).2.2
    | succ n u => exact (hf n _ u).1
  have D n := (hf n _ (E n)).2
  obtain ⟨u, hu⟩ := l (p := p) (S · |>.1) (D · |>.1)
  obtain ⟨v, hv⟩ := l (p := p) (S · |>.2) (D · |>.2)
  refine ⟨S, u, v, rfl, E, D, fun I => ⟨?_, eventually_atTop.1 ((hu I).and (hv I))⟩⟩
  obtain ⟨m, a, b, K⟩ := ((hu I).and ((hv I).and (k I))).exists
  have := K _ (Subgroup.lowerCentralSeries_antitone _ m.le_succ (E m))
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  simpa [conjugateProduct, ← a, ← b] using this
