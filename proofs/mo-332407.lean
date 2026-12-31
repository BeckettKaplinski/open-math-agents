import OMAStatements.S_mo_332407
-- Evaluate sections at the generic point of the second plane: every value there is a polynomial, by unique
-- factorization, while flatness and the idempotent of the second patch would write 1 as an element of the maximal ideal.
open OMA.S_mo_332407 Polynomial AlgebraicGeometry StructureSheaf CategoryTheory PrimeSpectrum LocalizedModule

theorem OMA.solution : type_of% @OMA.S_mo_332407.main := by
  intro k _
  let B : Subalgebra (Plane k) (Plane k × Plane k) := {meetingPlanes k with algebraMap_mem' := fun _ => rfl}
  refine ⟨(isNoetherian_of_tower (Plane k) (isNoetherian_submodule' B.toSubmodule) : IsNoetherian B B), fun _ => ?_⟩
  classical
  let R := meetingPlanes k
  let a := firstCoordinate k X (by simp [origin])
  let b := secondCoordinate k X (by simp [origin])
  let c := secondCoordinate k (C X) (by simp [origin])
  let ψ := (RingHom.snd (Plane k) (Plane k)).comp R.subtype
  have Q p (h : p ∈ secondPatch k) : ∃ t ∉ p.asIdeal, t.1.1 = 0 := h.elim (⟨_, ·, rfl⟩) (⟨_, ·, rfl⟩)
  have N p (h : p ∈ firstPatch k) (i : p ∈ secondPatch k) : False := by
    obtain ⟨t, u, v⟩ := Q p i
    obtain h | h := h <;> exact p.2.mul_notMem u h (by convert p.asIdeal.zero_mem; ext <;> simp [v])
  have Z p (h : p ∈ secondPatch k) {r s : R} (i : ψ r = ψ s) : (mk r 1 : Localizations R p) = mk s 1 := by
    obtain ⟨t, u, v⟩ := Q p h
    exact mk_eq.2 ⟨⟨t, u⟩, Subtype.ext (Prod.ext (by change t.1.1 * _ = t.1.1 * _; simp [v]) (congrArg (t.1.2 * ·) (congrArg (1 * ·) i)))⟩
  let e : ActualSections R (fourChartOpen k) :=
    ⟨fun p => mk (if p.1 ∈ secondPatch k then 1 else 0) 1, fun p =>
      if h : p.1 ∈ secondPatch k then ⟨secondPatch k, h, homOfLE le_sup_right, 1, 1, fun q => ⟨q.1.2.one_notMem, congrArg (mk · 1) (if_pos q.2)⟩⟩
      else ⟨firstPatch k, p.2.resolve_right h, homOfLE le_sup_left, 0, 1, fun q => ⟨q.1.2.one_notMem, congrArg (mk · 1) (if_neg (N _ q.2))⟩⟩⟩
  have z : a • e = 0 :=
    Subtype.ext (funext fun p => (smul'_mk _ _ _).trans (.trans (if h : p.1 ∈ secondPatch k then Z _ h (by simp [h, a, ψ]) else by simp [h]) (zero_mk 1)))
  let η : PrimeSpectrum R := ⟨RingHom.ker ψ, RingHom.ker_isPrime _⟩
  have := η.2
  have hb : b ∉ η.asIdeal := X_ne_zero
  have hc : c ∉ η.asIdeal := C_ne_zero.2 X_ne_zero
  let A := mkLinearMap η.asIdeal.primeCompl R
  let E : ActualSections R (fourChartOpen k) →ₗ[R] Localizations R η :=
    {toFun s := s.1 ⟨η, .inr (.inl hb)⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl}
  have K {r s} (h : A r = A s) : ψ r = ψ s :=
    let ⟨s, h⟩ := (IsLocalizedModule.eq_iff_exists η.asIdeal.primeCompl A).1 h
    mul_left_cancel₀ s.2 (congrArg ψ h)
  have G r (h : r ∉ η.asIdeal) (i : basicOpen r ≤ fourChartOpen k) t : ∃ u, ∃ n : ℕ, r ^ n • E t = A u := by
    obtain ⟨⟨u, _, n, rfl⟩, h⟩ := IsLocalizedModule.surj (.powers r) (toOpenₗ R R (basicOpen r)) ((structureSheafInType _ _).1.map (homOfLE i).op t)
    exact ⟨u, n, congrArg (·.1 ⟨η, ‹_›⟩) h⟩
  have T t : ∃ w, E t = A w := by
    obtain ⟨u, n, h⟩ := G b hb (le_sup_left.trans le_sup_right) t
    obtain ⟨v, m, i⟩ := G c hc (le_sup_right.trans le_sup_right) t
    have j : A (c ^ m • u) = A (b ^ n • v) := by rw [map_smul, map_smul, ← h, ← i, smul_comm]
    obtain ⟨w, o⟩ := prime_X.pow_dvd_of_dvd_mul_left n (fun h => by simpa [c, X_dvd_iff] using prime_X.dvd_of_dvd_pow h) ⟨_, K j⟩
    let w : R := ⟨(w, w), rfl⟩
    refine ⟨w, IsLocalizedModule.smul_injective A (⟨b, hb⟩ ^ n : η.asIdeal.primeCompl) ?_⟩
    exact h.trans ((Z η (.inl hb) (s := b ^ n • w) o).trans (map_smul A (b ^ n) _))
  obtain ⟨n, d, y, h, i⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := fun _ : Unit => a) (x := fun _ => e) (by simpa using z)
  choose w hw using fun j => T (y j)
  have j : A 1 = A (∑ j, d () j • w j) := (congrArg (mk · 1) (if_pos (c := _ ∈ secondPatch k) (.inl hb))).symm.trans
    ((congrArg E (h ())).trans (by simp only [map_sum, map_smul, hw]))
  have o j : origin k (ψ (d () j)) = 0 := by
    refine (d () j).2.symm.trans ?_
    rw [(mul_eq_zero.1 (congrArg (·.1.1) ((by simpa using i j) : a * d () j = 0))).resolve_left X_ne_zero, map_zero]
  simpa [o] using congrArg (origin k) (K j)
