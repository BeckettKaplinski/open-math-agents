import OMAStatements.S_mo_503270

-- Problem: mo-503270
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_503270

private theorem rankOneProof : rankOneLocal := by
  intro G L K V _ _ _ _ _ loc logarithm H _ hloc hlog P hP
  apply linearIndependent_unique_iff.mpr
  intro hz
  have hi : 0 < H.index := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_pos
  apply hP H.index hi
  apply hloc
  rw [map_nsmul, map_zero]
  apply hlog (H.nsmul_index_mem (loc P)) H.zero_mem
  rw [map_nsmul, hz, smul_zero, map_zero]

private theorem independenceProof : localIndependence := by
  intro r K V _ _ _ _ A d v f hA hd hf
  -- Normalize the functionals so their values on v are the columns of A.
  let F : V →ₗ[K] (Fin r → K) := LinearMap.pi fun i => (d i)⁻¹ • f i
  apply LinearIndependent.of_comp F
  have he : F ∘ v = ((Int.castRingHom K).mapMatrix A).col := by
    funext j i
    change (d i)⁻¹ * f i (v j) = (A i j : K)
    rw [hf, inv_mul_cancel_left₀ (hd i)]
  rw [he]
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hA

private theorem outsideClosure {J C : Type} [TopologicalSpace J] [TopologicalSpace C]
    [T1Space C] {π : J → C} {G : Set J} {S : Set C} {z : J}
    (hS : S.Finite) (hπ : Continuous π) (hG : G ⊆ π ⁻¹' S)
    (hz : π z ∉ S) : z ∉ closure G :=
  fun h => hz (closure_minimal hG (hS.isClosed.preimage hπ) h)

private theorem quotientProof : finiteQuotient := by
  intro X B q T ht hf
  refine ⟨ht.preimage' hf, ?_⟩
  intro J C _ _ _ ι j π G hπ hG hj x hx
  apply outsideClosure (ht.image ι) hπ hG
  rw [hj]
  exact fun ⟨b, hb, he⟩ => hx (ι.injective he ▸ hb)

private theorem quadraticIrreducible (n : ℕ) (hn : 0 < n) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C ((↑(n ^ 2 + 1 : ℕ)) : ℚ)) := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  obtain ⟨k, hk⟩ := Rat.isSquare_natCast_iff.mp ⟨b, by rw [← hb, sq]⟩
  -- The putative square lies strictly between consecutive squares.
  rcases le_or_gt k n with h | h
  · nlinarith [Nat.mul_self_le_mul_self h]
  · nlinarith [Nat.mul_self_le_mul_self (show n + 1 ≤ k from h)]

private theorem firstCubic {K : Type} [Field K] [CharZero K] {x y : K}
    (hy : y ≠ 0) (he : y ^ 2 = x ^ 6 + 2 * x ^ 4 + x ^ 2 + 1) :
    (rankOneCurve K).Nonsingular (x ^ 2 + 1) y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  constructor
  · simp only [rankOneCurve, he]
    ring
  · right
    simpa [rankOneCurve] using mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) hy

private theorem secondCubic {K : Type} [Field K] [CharZero K] {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (he : y ^ 2 = x ^ 6 + 2 * x ^ 4 + x ^ 2 + 1) :
    (rankZeroCurve K).Nonsingular (1 / x ^ 2) (y / x ^ 3) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  constructor
  · simp only [rankZeroCurve, div_pow, he]
    field_simp
    ring
  · right
    simp [rankZeroCurve, hx, hy]

private theorem outsideImages {K : Type} [Field K] [CharZero K] {x y : K}
    (hx : x ≠ 0) (h : (rankZeroCurve K).Nonsingular x y) :
    WeierstrassCurve.Affine.Point.some x y h ∉ rationalImages K := by
  simp [rationalImages, plusPoint, minusPoint, hx]

private theorem familyProof : quadraticFamily := by
  intro m hm
  refine ⟨quadraticIrreducible (m * (m ^ 2 + 1)) (by positivity), ?_⟩
  intro K _ _ y hy
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hyK : y ≠ 0 := by
    intro hz
    have hn : (radicand m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact hn (by rw [← hy, hz, zero_pow (by decide : 2 ≠ 0)])
  have he : y ^ 2 = (m : K) ^ 6 + 2 * (m : K) ^ 4 + (m : K) ^ 2 + 1 := by
    rw [hy, radicand]
    push_cast
    ring
  have h := secondCubic hmK hyK he
  have hout := outsideImages (one_div_ne_zero (pow_ne_zero 2 hmK)) h
  refine ⟨he, firstCubic hyK he, h, hout, ?_⟩
  intro J _ _ _ π G z hπ hG hz
  apply outsideClosure (S := rationalImages K) (by unfold rationalImages; simp) hπ hG
  rw [hz]
  exact hout

theorem OMA.solution : type_of% @OMA.S_mo_503270.main := by
  exact ⟨rankOneProof, independenceProof, quotientProof, familyProof⟩
