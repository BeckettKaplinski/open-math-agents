import OMAStatements.S_oeis_a344185_c2

open Polynomial OMA.S_oeis_a344185_c2

private abbrev F := ZMod 2

private theorem tailDegree (k : ℕ) : (X ^ k + 1 : F[X]).natDegree = k := by
  simpa using (natDegree_X_pow_add_C (n := k) (r := (1 : F)))

private theorem transfer (n m k : ℕ)
    (hd : ((X ^ k + 1 : F[X]) ^ m).natDegree < n)
    (hf : Irreducible (X ^ n + (X ^ k + 1 : F[X]) ^ m)) :
    Irreducible (X ^ n + (X ^ (m * k) + 1 : F[X])) := by
  let f : F[X] := X ^ n + (X ^ k + 1) ^ m
  let g : F[X] := X ^ n + (X ^ (m * k) + 1)
  have df : f.natDegree = n := by
    unfold f
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using hd), natDegree_X_pow]
  rw [natDegree_pow, tailDegree] at hd
  have lt : (X ^ (m * k) + 1 : F[X]).natDegree < n := by rwa [tailDegree]
  have dg : g.natDegree = n := by
    unfold g
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using lt), natDegree_X_pow]
  have mg : g.Monic := monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast lt))
  apply (mg.irreducible_iff_lt_natDegree_lt (mg.natDegree_pos.mp (by omega))).mpr
  intro q mq hq hdiv
  rw [Finset.mem_Ioc, dg] at hq
  let : Nontrivial (AdjoinRoot q) := AdjoinRoot.nontrivial q (by
    rw [degree_eq_natDegree mq.ne_zero]
    exact_mod_cast hq.1.ne')
  let : Module.Finite F (AdjoinRoot q) := mq.finite_adjoinRoot
  let : Fact (Irreducible f) := ⟨hf⟩
  let : CharP (AdjoinRoot q) 2 :=
    charP_of_injective_ringHom (algebraMap F (AdjoinRoot q)).injective 2
  let x := AdjoinRoot.root q
  have hx : aeval x g = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hdiv
  simp only [g, map_add, map_pow, aeval_X, map_one] at hx
  have eq : x ^ n = x ^ (m * k) + 1 := by
    rw [eq_neg_of_add_eq_zero_left hx, CharTwo.neg_eq]
  have hy : aeval (x ^ m) f = 0 := by
    simp only [f, map_add, map_pow, aeval_X, map_one]
    rw [← pow_mul, Nat.mul_comm m n, pow_mul, eq, ← pow_mul x m k,
      CharTwo.add_self_eq_zero]
  let φ : AdjoinRoot f →ₐ[F] AdjoinRoot q :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId F _) (x ^ m) hy
  have le := LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) φ.injective
  rw [(AdjoinRoot.powerBasis hf.ne_zero).finrank, (AdjoinRoot.powerBasis mq.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, AdjoinRoot.powerBasis_dim] at le
  change f.natDegree ≤ q.natDegree at le
  omega

private theorem smaller (m k : ℕ) (hm : 0 < m) (hne : ∀ d : ℕ, m ≠ 2 ^ d)
    (hk : 0 < k) :
    code (X ^ (m * k) + 1) < code ((X ^ k + 1) ^ m) := by
  let p : F[X] := (X ^ k + 1) ^ m
  let t : F[X] := X ^ (m * k) + 1
  have c (i : ℕ) : p.coeff (i * k) = (m.choose i : F) := by
    have e := coeff_expand_mul hk ((X + 1 : F[X]) ^ m) i
    rw [map_pow, map_add, expand_X, map_one, coeff_X_add_one_pow] at e
    exact e
  have sub : t.support ⊆ p.support := by
    intro j hj
    unfold t at hj
    rw [mem_support_iff, coeff_add, coeff_X_pow, coeff_one] at hj
    rw [mem_support_iff]
    by_cases h : j = m * k
    · rw [h, c]
      simp
    by_cases h0 : j = 0
    · rw [h0]
      simpa using (show p.coeff (0 * k) ≠ 0 by rw [c]; simp)
    simp [h, h0] at hj
  by_contra! h
  apply hne (multiplicity 2 m)
  apply Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hm
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff, ← c]
  by_contra hn
  have hi0 : i * k ≠ 0 := (Nat.mul_pos (by omega) hk).ne'
  have him : i * k ≠ m * k := (Nat.mul_lt_mul_of_pos_right (by omega) hk).ne
  have out : i * k ∉ t.support := by
    simp [t, mem_support_iff, coeff_add, coeff_X_pow, coeff_one, hi0, him]
  have ins : insert (i * k) t.support ⊆ p.support :=
    Finset.insert_subset (mem_support_iff.mpr hn) sub
  have le := Finset.sum_le_sum_of_subset (f := fun j => (2 : ℕ) ^ j) ins
  rw [Finset.sum_insert out] at le
  change code p ≤ code t at h
  unfold code at h
  exact (Nat.not_lt_of_ge (le.trans h)) (Nat.lt_add_of_pos_left (by positivity))

theorem OMA.solution : type_of% @OMA.S_oeis_a344185_c2.main := by
  intro n m k _ hm hne hk h
  have hd := h.1
  rw [natDegree_pow, tailDegree] at hd
  exact (smaller m k hm hne hk.pos).not_ge
    (h.2.2 _ (by rw [tailDegree]; exact hd) (transfer n m k h.1 h.2.1))
