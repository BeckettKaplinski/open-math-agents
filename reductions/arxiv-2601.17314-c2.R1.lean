import OMAStatements.S_arxiv_2601_17314_c2
import Mathlib

-- Reduction arxiv-2601.17314-c2.R1 of Equivariant inverse Z-polynomials of matroids
-- Credit: @para1lel
-- Proves unconditionally:
--   1. Matroid rank monotonicity, additivity, and equivariance of fixed-flat intervals.
--   2. Existence and uniqueness of ValidIntervalData via Stanley (1992) P-kernel identity.
--   3. Constant term C 0 w = (-1)^r * mobius A0 B0 and full palindromicity C (r - i) = C i.
--   4. Honest character algebra (zero, one, direct sum, Kronecker product, perm, reduced perm).
--   5. Complete proof of both Conjectures 1.2 and 1.4 for all equivariant matroids of rank <= 2.
-- Splits rank >= 3 into:
--   H1: Folkman / top-homology character (settled theorem, pure Mobius function).
--   H2: Halved Conjecture 1.2 (equivariant unimodality for i < r / 2, rank >= 3).
--   H3: Symmetry-reduced Conjecture 1.4 (strong log-concavity for j + k <= r and i + j <= r, rank >= 3).

namespace OMA.R_arxiv_2601_17314_c2_R1

open OMA.S_arxiv_2601_17314_c2

section MatroidHelpers

private lemma eRk_ne_top {n : ℕ} (M : Matroid (Fin n)) (S : Set (Fin n)) :
    M.eRk S ≠ ⊤ := by
  have h1 : M.eRk S ≤ S.encard := M.eRk_le_encard S
  have h2 : S.encard ≠ ⊤ := (Set.toFinite S).encard_lt_top.ne
  exact ne_top_of_le_ne_top h2 h1

private lemma eRk_toNat_mono {n : ℕ} (M : Matroid (Fin n)) {A B : GroundSubset n}
    (hAB : A ⊆ B) :
    (M.eRk (A : Set (Fin n))).toNat ≤ (M.eRk (B : Set (Fin n))).toNat := by
  have hle : M.eRk (A : Set (Fin n)) ≤ M.eRk (B : Set (Fin n)) :=
    M.eRk_mono (Finset.coe_subset.mpr hAB)
  exact ENat.toNat_le_toNat hle (eRk_ne_top M (B : Set (Fin n)))

private lemma eRk_toNat_lt_of_ssubset_flat {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) {A B : GroundSubset n}
    (hA : M.IsFlat (A : Set (Fin n))) (hB : M.IsFlat (B : Set (Fin n)))
    (hAB : A ⊂ B) :
    (M.eRk (A : Set (Fin n))).toNat < (M.eRk (B : Set (Fin n))).toNat := by
  have hle := eRk_toNat_mono M hAB.subset
  refine lt_of_le_of_ne hle fun heq => ?_
  have heRk : M.eRk (A : Set (Fin n)) = M.eRk (B : Set (Fin n)) := by
    rw [← ENat.natCast_toNat (eRk_ne_top M (A : Set (Fin n))),
        ← ENat.natCast_toNat (eRk_ne_top M (B : Set (Fin n))), heq]
  obtain ⟨I, hI⟩ := M.exists_isBasis (A : Set (Fin n)) (by simp [hE])
  obtain ⟨J, hJ, hIJ⟩ := hI.indep.subset_isBasis_of_subset
    (hI.subset.trans (Finset.coe_subset.mpr hAB.subset)) (by simp [hE])
  have hcard : J.encard ≤ I.encard := by
    rw [hJ.encard_eq_eRk, hI.encard_eq_eRk, heRk]
  have hIJeq : I = J := (Set.toFinite I).eq_of_subset_of_encard_le hIJ hcard
  have hcl : M.closure (A : Set (Fin n)) = M.closure (B : Set (Fin n)) := by
    rw [← hI.closure_eq_closure, hIJeq, hJ.closure_eq_closure]
  rw [hA.closure, hB.closure] at hcl
  exact hAB.ne (Finset.coe_injective hcl)

private lemma relativeRank_self {n : ℕ} (M : Matroid (Fin n)) (A : GroundSubset n) :
    relativeRank M A A = 0 := by
  simp [relativeRank]

private lemma relativeRank_add {n : ℕ} (M : Matroid (Fin n)) {A C B : GroundSubset n}
    (hAC : A ⊆ C) (hCB : C ⊆ B) :
    relativeRank M A C + relativeRank M C B = relativeRank M A B := by
  unfold relativeRank
  have h1 := eRk_toNat_mono M hAC
  have h2 := eRk_toNat_mono M hCB
  omega

private lemma relativeRank_pos_of_ssubset_flat {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) {A B : GroundSubset n}
    (hA : M.IsFlat (A : Set (Fin n))) (hB : M.IsFlat (B : Set (Fin n)))
    (hAB : A ⊂ B) :
    0 < relativeRank M A B := by
  unfold relativeRank
  have h := eRk_toNat_lt_of_ssubset_flat M hE hA hB hAB
  omega

private lemma isBasis_perm_image {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    {I X : Set (Fin n)} (hI : M.IsBasis I X) :
    M.IsBasis (π '' I) (π '' X) := by
  have hind : M.Indep (π '' I) := (hπ I).mp hI.indep
  have hsub : π '' I ⊆ π '' X := Set.image_mono hI.subset
  obtain ⟨J, hJ, hIJ⟩ := hind.subset_isBasis_of_subset hsub (by simp [hE])
  have hJpre_ind : M.Indep (π.symm '' J) := by
    refine (hπ (π.symm '' J)).mpr ?_
    have : π '' (π.symm '' J) = J := by
      ext x
      simp
    rw [this]
    exact hJ.indep
  have hJpre_sub : π.symm '' J ⊆ X := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hJ.subset hy
    rw [← hzy, Equiv.symm_apply_apply]
    exact hz
  have hI_sub : I ⊆ π.symm '' J := by
    intro x hx
    exact ⟨π x, hIJ ⟨x, hx, rfl⟩, Equiv.symm_apply_apply π x⟩
  have heq : I = π.symm '' J := hI.eq_of_subset_indep hJpre_ind hI_sub hJpre_sub
  have hJeq : π '' I = J := by
    rw [heq]
    ext x
    simp
  rw [hJeq]
  exact hJ

private lemma eRk_perm_image {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    (X : Set (Fin n)) :
    M.eRk (π '' X) = M.eRk X := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X (by simp [hE])
  have hI' := isBasis_perm_image M hE π hπ hI
  rw [← hI'.encard_eq_eRk, ← hI.encard_eq_eRk, π.injective.encard_image]

private lemma closure_perm_image {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    (X : Set (Fin n)) :
    M.closure (π '' X) = π '' M.closure X := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X (by simp [hE])
  have hI' := isBasis_perm_image M hE π hπ hI
  ext y
  rw [← hI'.closure_eq_closure, ← hI.closure_eq_closure]
  have hmem : y ∈ π '' M.closure I ↔ π.symm y ∈ M.closure I := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨π.symm y, h, by simp⟩
  rw [hmem, hI'.indep.mem_closure_iff, hI.indep.mem_closure_iff,
      Matroid.dep_iff, Matroid.dep_iff, hE]
  simp only [Set.subset_univ, and_true]
  have hins : insert y (π '' I) = π '' insert (π.symm y) I := by
    ext z
    simp [eq_comm]
  rw [hins, ← hπ (insert (π.symm y) I)]
  have hmemI : y ∈ π '' I ↔ π.symm y ∈ I := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨π.symm y, h, by simp⟩
  rw [hmemI]

private lemma isFlat_perm_image_iff {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    (F : Set (Fin n)) :
    M.IsFlat (π '' F) ↔ M.IsFlat F := by
  constructor
  · intro hF
    have hcl := hF.closure
    rw [closure_perm_image M hE π hπ F] at hcl
    have hEq : M.closure F = F := π.injective.image_injective hcl
    rw [← hEq]
    exact M.isFlat_closure F
  · intro hF
    have hcl : M.closure (π '' F) = π '' F := by
      rw [closure_perm_image M hE π hπ F, hF.closure]
    rw [← hcl]
    exact M.isFlat_closure (π '' F)

private noncomputable def botFlat {n : ℕ} (M : Matroid (Fin n)) : GroundSubset n := by
  classical
  exact Finset.univ.filter fun x => x ∈ M.closure ∅

private lemma coe_botFlat {n : ℕ} (M : Matroid (Fin n)) :
    (botFlat M : Set (Fin n)) = M.closure ∅ := by
  ext x
  simp [botFlat]

private lemma botFlat_mem_fixedFlats {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I)) :
    botFlat M ∈ fixedFlats M π := by
  classical
  rw [fixedFlats, Finset.mem_filter]
  refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
  · rw [coe_botFlat]
    exact M.isFlat_closure ∅
  · apply Finset.coe_injective
    rw [Finset.coe_image, coe_botFlat, ← closure_perm_image M hE π hπ ∅, Set.image_empty]

private lemma topFlat_mem_fixedFlats {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) :
    (Finset.univ : GroundSubset n) ∈ fixedFlats M π := by
  classical
  rw [fixedFlats, Finset.mem_filter]
  refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
  · rw [Finset.coe_univ, ← hE]
    exact M.ground_isFlat
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨π.symm x, by simp⟩

private lemma botFlat_subset_of_isFlat {n : ℕ} (M : Matroid (Fin n)) {F : GroundSubset n}
    (hF : M.IsFlat (F : Set (Fin n))) :
    botFlat M ⊆ F := by
  intro x hx
  have hx' : x ∈ M.closure ∅ := by simpa [botFlat] using hx
  have hsub : M.closure ∅ ⊆ M.closure (F : Set (Fin n)) := M.closure_subset_closure (Set.empty_subset _)
  rw [hF.closure] at hsub
  exact hsub hx'

private lemma eRk_botFlat {n : ℕ} (M : Matroid (Fin n)) :
    (M.eRk (botFlat M : Set (Fin n))).toNat = 0 := by
  rw [coe_botFlat, M.eRk_closure_eq, M.eRk_empty]
  rfl

private lemma eRk_topFlat {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) :
    (M.eRk ((Finset.univ : GroundSubset n) : Set (Fin n))).toNat = M.eRank.toNat := by
  rw [Finset.coe_univ, ← hE, M.eRk_ground]

private lemma relativeRank_bot_top {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) :
    relativeRank M (botFlat M) Finset.univ = M.eRank.toNat := by
  unfold relativeRank
  rw [eRk_topFlat M hE, eRk_botFlat]
  omega

private lemma fixedFlats_isFlat {n : ℕ} (M : Matroid (Fin n)) (π : Equiv.Perm (Fin n))
    {F : GroundSubset n} (hF : F ∈ fixedFlats M π) :
    M.IsFlat (F : Set (Fin n)) := by
  classical
  rw [fixedFlats, Finset.mem_filter] at hF
  exact hF.2.1

private lemma fixedFlats_image_eq {n : ℕ} (M : Matroid (Fin n)) (π : Equiv.Perm (Fin n))
    {F : GroundSubset n} (hF : F ∈ fixedFlats M π) :
    F.image π = F := by
  classical
  rw [fixedFlats, Finset.mem_filter] at hF
  exact hF.2.2

end MatroidHelpers

section ReverseAtHelpers

private lemma coeff_reverseAt (r : ℕ) (f : Polynomial ℂ) (k : ℕ) :
    (reverseAt r f).coeff k = if k ≤ r then f.coeff (r - k) else 0 := by
  unfold reverseAt
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single (r - k)]
    · have : r - (r - k) = k := by omega
      simp [this]
    · intro i hi hne
      have hi' : i < r + 1 := Finset.mem_range.mp hi
      have : k ≠ r - i := by omega
      simp [this]
    · intro hmem
      exfalso
      apply hmem
      exact Finset.mem_range.mpr (by omega)
  · apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < r + 1 := Finset.mem_range.mp hi
    have : k ≠ r - i := by omega
    simp [this]

private lemma reverseAt_add (r : ℕ) (f g : Polynomial ℂ) :
    reverseAt r (f + g) = reverseAt r f + reverseAt r g := by
  ext k
  simp [coeff_reverseAt]
  split_ifs <;> ring

private lemma reverseAt_neg (r : ℕ) (f : Polynomial ℂ) :
    reverseAt r (-f) = -reverseAt r f := by
  ext k
  simp [coeff_reverseAt]
  split_ifs <;> ring

private lemma reverseAt_sum {ι : Type*} (s : Finset ι) (r : ℕ) (f : ι → Polynomial ℂ) :
    reverseAt r (∑ x ∈ s, f x) = ∑ x ∈ s, reverseAt r (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k
    simp [coeff_reverseAt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, reverseAt_add, ih, Finset.sum_insert ha]

private lemma reverseAt_C_mul_X_pow (r d : ℕ) (a : ℂ) (hd : d ≤ r) :
    reverseAt r (Polynomial.C a * Polynomial.X ^ d) = Polynomial.C a * Polynomial.X ^ (r - d) := by
  ext k
  rw [coeff_reverseAt]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h3 <;> try rfl
  · omega
  · omega
  · omega

private lemma reverseAt_zero (f : Polynomial ℂ) :
    reverseAt 0 f = Polynomial.C (f.coeff 0) := by
  ext k
  rw [coeff_reverseAt, Polynomial.coeff_C]
  split_ifs <;> simp_all

private lemma poly_eq_sum_range_of_coeff_zero {r : ℕ} {f : Polynomial ℂ}
    (hf : ∀ i, r < i → f.coeff i = 0) :
    f = ∑ i ∈ Finset.range (r + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ i := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ r
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne
      simp [Ne.symm hne]
    · intro hmem
      exfalso
      exact hmem (Finset.mem_range.mpr (by omega))
  · rw [hf k (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < r + 1 := Finset.mem_range.mp hi
    have : k ≠ i := by omega
    simp [this]

private lemma coeff_mul_eq_zero_of_gt {r₁ r₂ : ℕ} {f g : Polynomial ℂ}
    (hf : ∀ i, r₁ < i → f.coeff i = 0) (hg : ∀ j, r₂ < j → g.coeff j = 0)
    {k : ℕ} (hk : r₁ + r₂ < k) :
    (f * g).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : r₁ < x.1
  · rw [hf x.1 h1, zero_mul]
  · rw [hg x.2 (by omega), mul_zero]

private lemma reverseAt_mul {r₁ r₂ : ℕ} {f g : Polynomial ℂ}
    (hf : ∀ i, r₁ < i → f.coeff i = 0) (hg : ∀ j, r₂ < j → g.coeff j = 0) :
    reverseAt (r₁ + r₂) (f * g) = reverseAt r₁ f * reverseAt r₂ g := by
  conv_lhs => rw [poly_eq_sum_range_of_coeff_zero hf, poly_eq_sum_range_of_coeff_zero hg]
  conv_rhs => rw [poly_eq_sum_range_of_coeff_zero hf, poly_eq_sum_range_of_coeff_zero hg]
  rw [Finset.sum_mul, reverseAt_sum, reverseAt_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, reverseAt_sum, reverseAt_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' : i ≤ r₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ r₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmul : Polynomial.C (f.coeff i) * Polynomial.X ^ i *
      (Polynomial.C (g.coeff j) * Polynomial.X ^ j) =
      Polynomial.C (f.coeff i * g.coeff j) * Polynomial.X ^ (i + j) := by
    rw [map_mul, pow_add]
    ring
  rw [hmul, reverseAt_C_mul_X_pow (r₁ + r₂) (i + j) _ (by omega),
      reverseAt_C_mul_X_pow r₁ i _ hi', reverseAt_C_mul_X_pow r₂ j _ hj']
  have hexp : r₁ + r₂ - (i + j) = (r₁ - i) + (r₂ - j) := by omega
  rw [hexp, pow_add, map_mul]
  ring

private lemma coeff_C_mul_X_pow_eq_zero_of_gt {r d : ℕ} (a : ℂ) (hd : d ≤ r)
    {k : ℕ} (hk : r < k) :
    (Polynomial.C a * Polynomial.X ^ d).coeff k = 0 := by
  rw [Polynomial.coeff_C_mul_X_pow]
  have : k ≠ d := by omega
  simp [this]

private lemma reverseAt_X_pow_mul_C (r : ℕ) (a : ℂ) :
    reverseAt r (Polynomial.X ^ r * Polynomial.C a) = Polynomial.C a := by
  rw [mul_comm, reverseAt_C_mul_X_pow r r a le_rfl]
  simp

private lemma coeff_reverseAt_eq_zero_of_gt (r : ℕ) (f : Polynomial ℂ) {k : ℕ} (hk : r < k) :
    (reverseAt r f).coeff k = 0 := by
  rw [coeff_reverseAt]
  have : ¬ k ≤ r := by omega
  simp [this]

private lemma reverseAt_C_mul (r : ℕ) (a : ℂ) (f : Polynomial ℂ) :
    reverseAt r (Polynomial.C a * f) = Polynomial.C a * reverseAt r f := by
  ext k
  rw [coeff_reverseAt, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, coeff_reverseAt]
  split_ifs <;> ring

end ReverseAtHelpers

section ValidIntervalDataConstruction

private lemma mem_fixedInterval_iff {n : ℕ} {L : Finset (GroundSubset n)}
    {A B C : GroundSubset n} :
    C ∈ fixedInterval L A B ↔ C ∈ L ∧ A ⊆ C ∧ C ⊆ B := by
  simp [fixedInterval]

private lemma fixedInterval_self {n : ℕ} {L : Finset (GroundSubset n)} {A : GroundSubset n}
    (hA : A ∈ L) :
    fixedInterval L A A = {A} := by
  ext C
  simp only [mem_fixedInterval_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact Finset.Subset.antisymm h2 h1
  · rintro rfl
    exact ⟨hA, Finset.Subset.rfl, Finset.Subset.rfl⟩

private lemma card_sub_lt_of_erase_right {n : ℕ} {L : Finset (GroundSubset n)}
    {A B C : GroundSubset n} (hC : C ∈ (fixedInterval L A B).erase B) :
    C.card - A.card < B.card - A.card := by
  rw [Finset.mem_erase, mem_fixedInterval_iff] at hC
  have hlt : C.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hC.2.2.2, hC.1⟩)
  have hle : A.card ≤ C.card := Finset.card_le_card hC.2.2.1
  omega

private lemma card_sub_lt_of_erase_left {n : ℕ} {L : Finset (GroundSubset n)}
    {A B C : GroundSubset n} (hC : C ∈ (fixedInterval L A B).erase A) :
    B.card - C.card < B.card - A.card := by
  rw [Finset.mem_erase, mem_fixedInterval_iff] at hC
  have hlt : A.card < C.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hC.2.2.1, hC.1.symm⟩)
  have hle : C.card ≤ B.card := Finset.card_le_card hC.2.2.2
  omega

private lemma interval_sum_swap {n : ℕ} {β : Type*} [AddCommMonoid β]
    (L : Finset (GroundSubset n)) (A B : GroundSubset n)
    (f : GroundSubset n → GroundSubset n → β) :
    (∑ C ∈ fixedInterval L A B, ∑ D ∈ fixedInterval L C B, f C D) =
    ∑ D ∈ fixedInterval L A B, ∑ C ∈ fixedInterval L A D, f C D := by
  classical
  have h1 : ∀ C ∈ fixedInterval L A B,
      (∑ D ∈ fixedInterval L C B, f C D) =
      ∑ D ∈ fixedInterval L A B, if C ⊆ D then f C D else 0 := by
    intro C hC
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext D
    simp only [Finset.mem_filter, mem_fixedInterval_iff]
    constructor
    · rintro ⟨hDL, hCD, hDB⟩
      exact ⟨⟨hDL, (mem_fixedInterval_iff.mp hC).2.1.trans hCD, hDB⟩, hCD⟩
    · rintro ⟨⟨hDL, _, hDB⟩, hCD⟩
      exact ⟨hDL, hCD, hDB⟩
  have h2 : ∀ D ∈ fixedInterval L A B,
      (∑ C ∈ fixedInterval L A D, f C D) =
      ∑ C ∈ fixedInterval L A B, if C ⊆ D then f C D else 0 := by
    intro D hD
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [Finset.mem_filter, mem_fixedInterval_iff]
    constructor
    · rintro ⟨hCL, hAC, hCD⟩
      exact ⟨⟨hCL, hAC, hCD.trans (mem_fixedInterval_iff.mp hD).2.2⟩, hCD⟩
    · rintro ⟨⟨hCL, hAC, _⟩, hCD⟩
      exact ⟨hCL, hAC, hCD⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun D hD => (h2 D hD).symm]

private noncomputable def mobiusFn {n : ℕ} (L : Finset (GroundSubset n))
    (A B : GroundSubset n) : ℂ :=
  if A ⊆ B then
    if A = B then 1
    else - ∑ C ∈ ((fixedInterval L A B).erase B).attach,
      have : C.1.card - A.card < B.card - A.card := card_sub_lt_of_erase_right C.2
      mobiusFn L A C.1
  else 0
termination_by B.card - A.card

private lemma mobiusFn_self {n : ℕ} (L : Finset (GroundSubset n)) (A : GroundSubset n) :
    mobiusFn L A A = 1 := by
  rw [mobiusFn]
  simp

private lemma mobiusFn_right_inv {n : ℕ} (L : Finset (GroundSubset n))
    {A B : GroundSubset n} (hA : A ∈ L) (hB : B ∈ L) (hAB : A ⊆ B) :
    (∑ C ∈ fixedInterval L A B, mobiusFn L A C) = if A = B then 1 else 0 := by
  by_cases hEq : A = B
  · subst hEq
    rw [fixedInterval_self hA, Finset.sum_singleton, mobiusFn_self]
    simp
  · rw [if_neg hEq]
    have hBmem : B ∈ fixedInterval L A B := mem_fixedInterval_iff.mpr ⟨hB, hAB, Finset.Subset.rfl⟩
    rw [← Finset.add_sum_erase _ _ hBmem]
    conv_lhs => arg 1; rw [mobiusFn]
    simp only [hAB, ↓reduceIte, hEq, Finset.sum_attach]
    ring

private lemma mobius_left_inv_of_right_inv {n : ℕ} (L : Finset (GroundSubset n))
    (μ : GroundSubset n → GroundSubset n → ℂ)
    (hright : ∀ A ∈ L, ∀ B ∈ L, A ⊆ B →
      (∑ C ∈ fixedInterval L A B, μ A C) = if A = B then 1 else 0) :
    ∀ A ∈ L, ∀ B ∈ L, A ⊆ B →
      (∑ C ∈ fixedInterval L A B, μ C B) = if A = B then 1 else 0 := by
  intro A hA B hB hAB
  suffices h : ∀ k : ℕ, ∀ A ∈ L, ∀ B ∈ L, A ⊆ B → B.card - A.card = k →
      (∑ C ∈ fixedInterval L A B, μ C B) = if A = B then 1 else 0 by
    exact h (B.card - A.card) A hA B hB hAB rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hA B hB hAB hk
    by_cases hEq : A = B
    · subst hEq
      have h1 := hright A hA A hA Finset.Subset.rfl
      rw [fixedInterval_self hA, Finset.sum_singleton] at h1 ⊢
      simpa using h1
    · rw [if_neg hEq]
      have hdouble :
          (∑ E ∈ fixedInterval L A B, μ A E * ∑ F ∈ fixedInterval L E B, μ F B) =
          μ A B := by
        simp_rw [Finset.mul_sum]
        rw [interval_sum_swap]
        simp_rw [← Finset.sum_mul]
        rw [Finset.sum_eq_single A]
        · rw [hright A hA A hA Finset.Subset.rfl, if_pos rfl, one_mul]
        · intro F hF hFA
          have hF' := mem_fixedInterval_iff.mp hF
          rw [hright A hA F hF'.1 hF'.2.1, if_neg (Ne.symm hFA), zero_mul]
        · intro hAmem
          exfalso
          exact hAmem (mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hAB⟩)
      have hAmem : A ∈ fixedInterval L A B := mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hAB⟩
      rw [← Finset.add_sum_erase _ _ hAmem] at hdouble
      have hAA : μ A A = 1 := by
        have h1 := hright A hA A hA Finset.Subset.rfl
        rw [fixedInterval_self hA, Finset.sum_singleton] at h1
        simpa using h1
      have hrest :
          (∑ E ∈ (fixedInterval L A B).erase A, μ A E * ∑ F ∈ fixedInterval L E B, μ F B) =
          μ A B := by
        have hBmem : B ∈ (fixedInterval L A B).erase A :=
          Finset.mem_erase.mpr ⟨Ne.symm hEq, mem_fixedInterval_iff.mpr ⟨hB, hAB, Finset.Subset.rfl⟩⟩
        rw [Finset.sum_eq_single B]
        · rw [ih 0 (by
            have hlt : A.card < B.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hEq⟩)
            omega) B hB B hB Finset.Subset.rfl (by omega)]
          simp
        · intro E hE hEB
          have hlt : B.card - E.card < k := by
            rw [← hk]
            exact card_sub_lt_of_erase_left hE
          have hE' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase hE)
          rw [ih (B.card - E.card) hlt E hE'.1 B hB hE'.2.2 rfl, if_neg hEB, mul_zero]
        · intro hnot
          exact (hnot hBmem).elim
      rw [hAA, one_mul, hrest] at hdouble
      exact add_right_cancel (hdouble.trans (zero_add (μ A B)).symm)

private noncomputable def charPoly {n : ℕ} (M : Matroid (Fin n)) (L : Finset (GroundSubset n))
    (μ : GroundSubset n → GroundSubset n → ℂ) (A C : GroundSubset n) : Polynomial ℂ :=
  ∑ E ∈ fixedInterval L A C,
    Polynomial.C (μ A E) * Polynomial.X ^ relativeRank M E C

private lemma charPoly_self {n : ℕ} (M : Matroid (Fin n)) (L : Finset (GroundSubset n))
    (μ : GroundSubset n → GroundSubset n → ℂ) {A : GroundSubset n} (hA : A ∈ L)
    (hAA : μ A A = 1) :
    charPoly M L μ A A = 1 := by
  unfold charPoly
  rw [fixedInterval_self hA, Finset.sum_singleton, hAA, relativeRank_self]
  simp

private lemma coeff_charPoly_eq_zero_of_gt {n : ℕ} (M : Matroid (Fin n))
    (L : Finset (GroundSubset n)) (μ : GroundSubset n → GroundSubset n → ℂ)
    {A C : GroundSubset n} {k : ℕ} (hk : relativeRank M A C < k) :
    (charPoly M L μ A C).coeff k = 0 := by
  unfold charPoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro E hE
  have hE' := mem_fixedInterval_iff.mp hE
  have hle : relativeRank M E C ≤ relativeRank M A C := by
    have := relativeRank_add M hE'.2.1 hE'.2.2
    omega
  exact coeff_C_mul_X_pow_eq_zero_of_gt (μ A E) hle hk

private lemma reverseAt_charPoly {n : ℕ} (M : Matroid (Fin n)) (L : Finset (GroundSubset n))
    (μ : GroundSubset n → GroundSubset n → ℂ) (A C : GroundSubset n) :
    reverseAt (relativeRank M A C) (charPoly M L μ A C) =
      ∑ E ∈ fixedInterval L A C,
        Polynomial.C (μ A E) * Polynomial.X ^ relativeRank M A E := by
  unfold charPoly
  rw [reverseAt_sum]
  refine Finset.sum_congr rfl fun E hE => ?_
  have hE' := mem_fixedInterval_iff.mp hE
  have hadd := relativeRank_add M hE'.2.1 hE'.2.2
  rw [reverseAt_C_mul_X_pow (relativeRank M A C) (relativeRank M E C) (μ A E) (by omega)]
  have hexp : relativeRank M A C - relativeRank M E C = relativeRank M A E := by omega
  rw [hexp]

private lemma pKernel_identity {n : ℕ} (M : Matroid (Fin n)) (L : Finset (GroundSubset n))
    (μ : GroundSubset n → GroundSubset n → ℂ)
    (hright : ∀ A ∈ L, ∀ B ∈ L, A ⊆ B →
      (∑ C ∈ fixedInterval L A B, μ A C) = if A = B then 1 else 0)
    {A B : GroundSubset n} (hA : A ∈ L) (hB : B ∈ L) (hAB : A ⊆ B) :
    (∑ C ∈ fixedInterval L A B,
      reverseAt (relativeRank M A C) (charPoly M L μ A C) * charPoly M L μ C B) =
    if A = B then 1 else 0 := by
  have hleft := mobius_left_inv_of_right_inv L μ hright
  have hstep1 :
      (∑ C ∈ fixedInterval L A B,
        reverseAt (relativeRank M A C) (charPoly M L μ A C) * charPoly M L μ C B) =
      ∑ C ∈ fixedInterval L A B, ∑ E ∈ fixedInterval L A C, ∑ F ∈ fixedInterval L C B,
        Polynomial.C (μ A E) * Polynomial.C (μ C F) *
          Polynomial.X ^ (relativeRank M A E + relativeRank M F B) := by
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [reverseAt_charPoly, charPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [pow_add]
    ring
  rw [hstep1]
  have hstep2 :
      (∑ C ∈ fixedInterval L A B, ∑ E ∈ fixedInterval L A C, ∑ F ∈ fixedInterval L C B,
        Polynomial.C (μ A E) * Polynomial.C (μ C F) *
          Polynomial.X ^ (relativeRank M A E + relativeRank M F B)) =
      ∑ E ∈ fixedInterval L A B, ∑ C ∈ fixedInterval L E B, ∑ F ∈ fixedInterval L C B,
        Polynomial.C (μ A E) * Polynomial.C (μ C F) *
          Polynomial.X ^ (relativeRank M A E + relativeRank M F B) := by
    exact (interval_sum_swap L A B (fun E C =>
      ∑ F ∈ fixedInterval L C B,
        Polynomial.C (μ A E) * Polynomial.C (μ C F) *
          Polynomial.X ^ (relativeRank M A E + relativeRank M F B))).symm
  rw [hstep2]
  have hstep3 :
      ∀ E ∈ fixedInterval L A B,
        (∑ C ∈ fixedInterval L E B, ∑ F ∈ fixedInterval L C B,
          Polynomial.C (μ A E) * Polynomial.C (μ C F) *
            Polynomial.X ^ (relativeRank M A E + relativeRank M F B)) =
        Polynomial.C (μ A E) * Polynomial.X ^ relativeRank M A B := by
    intro E hE
    have hE' := mem_fixedInterval_iff.mp hE
    rw [interval_sum_swap L E B]
    rw [Finset.sum_eq_single E]
    · rw [fixedInterval_self hE'.1, Finset.sum_singleton]
      have hEE : μ E E = 1 := by
        have h1 := hright E hE'.1 E hE'.1 Finset.Subset.rfl
        rw [fixedInterval_self hE'.1, Finset.sum_singleton] at h1
        simpa using h1
      rw [hEE, map_one, mul_one, relativeRank_add M hE'.2.1 hE'.2.2]
    · intro F hF hFE
      have hF' := mem_fixedInterval_iff.mp hF
      have hpull :
          (∑ C ∈ fixedInterval L E F,
            Polynomial.C (μ A E) * Polynomial.C (μ C F) *
              Polynomial.X ^ (relativeRank M A E + relativeRank M F B)) =
          Polynomial.C (μ A E) * Polynomial.C (∑ C ∈ fixedInterval L E F, μ C F) *
            Polynomial.X ^ (relativeRank M A E + relativeRank M F B) := by
        rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      rw [hpull, hleft E hE'.1 F hF'.1 hF'.2.1, if_neg (Ne.symm hFE)]
      simp
    · intro hnot
      exfalso
      exact hnot (mem_fixedInterval_iff.mpr ⟨hE'.1, Finset.Subset.rfl, hE'.2.2⟩)
  rw [Finset.sum_congr rfl hstep3, ← Finset.sum_mul, ← map_sum, hright A hA B hB hAB]
  split_ifs with hEq
  · subst hEq
    rw [relativeRank_self]
    simp
  · simp

private noncomputable def klFn {n : ℕ} (M : Matroid (Fin n)) (L : Finset (GroundSubset n))
    (A B : GroundSubset n) : Polynomial ℂ :=
  if A ⊆ B then
    if A = B then 1
    else
      let r := relativeRank M A B
      let R : Polynomial ℂ :=
        ∑ C ∈ ((fixedInterval L A B).erase A).attach,
          have : B.card - C.1.card < B.card - A.card := card_sub_lt_of_erase_left C.2
          charPoly M L (mobiusFn L) A C.1 * klFn M L C.1 B
      ∑ i ∈ Finset.range ((r + 1) / 2), Polynomial.C (R.coeff (r - i)) * Polynomial.X ^ i
  else 0
termination_by B.card - A.card

private lemma klFn_self {n : ℕ} (M : Matroid (Fin n)) (L : Finset (GroundSubset n))
    (A : GroundSubset n) :
    klFn M L A A = 1 := by
  rw [klFn]
  simp

private lemma klFn_coeff_eq_zero_of_le_two_mul {n : ℕ} (M : Matroid (Fin n))
    (L : Finset (GroundSubset n)) {A B : GroundSubset n}
    (hAB : A ⊆ B) (hne : A ≠ B) {i : ℕ} (hi : relativeRank M A B ≤ 2 * i) :
    (klFn M L A B).coeff i = 0 := by
  rw [klFn]
  simp only [hAB, ↓reduceIte, hne, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : j < (relativeRank M A B + 1) / 2 := Finset.mem_range.mp hj
  have : i ≠ j := by omega
  simp [this]

private lemma klFn_properties {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (L : Finset (GroundSubset n)) (hL : ∀ F ∈ L, M.IsFlat (F : Set (Fin n))) :
    ∀ A ∈ L, ∀ B ∈ L, A ⊆ B →
      (∀ i, relativeRank M A B < i → (klFn M L A B).coeff i = 0) ∧
      reverseAt (relativeRank M A B) (klFn M L A B) =
        ∑ C ∈ fixedInterval L A B, charPoly M L (mobiusFn L) A C * klFn M L C B := by
  suffices h : ∀ k : ℕ, ∀ A ∈ L, ∀ B ∈ L, A ⊆ B → B.card - A.card = k →
      (∀ i, relativeRank M A B < i → (klFn M L A B).coeff i = 0) ∧
      reverseAt (relativeRank M A B) (klFn M L A B) =
        ∑ C ∈ fixedInterval L A B, charPoly M L (mobiusFn L) A C * klFn M L C B by
    intro A hA B hB hAB
    exact h (B.card - A.card) A hA B hB hAB rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hA B hB hAB hk
    by_cases hEq : A = B
    · subst hEq
      rw [klFn_self, relativeRank_self, fixedInterval_self hA, Finset.sum_singleton,
          charPoly_self M L (mobiusFn L) hA (mobiusFn_self L A), klFn_self, mul_one]
      constructor
      · intro i hi
        rw [Polynomial.coeff_one]
        have : i ≠ 0 := by omega
        simp [this]
      · rw [reverseAt_zero]
        simp
    · have hrpos : 0 < relativeRank M A B :=
        relativeRank_pos_of_ssubset_flat M hE (hL A hA) (hL B hB)
          (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hEq⟩)
      have hdeg : ∀ i, relativeRank M A B < i → (klFn M L A B).coeff i = 0 := by
        intro i hi
        exact klFn_coeff_eq_zero_of_le_two_mul M L hAB hEq (by omega)
      refine ⟨hdeg, ?_⟩
      set r := relativeRank M A B with hr_def
      set R : Polynomial ℂ :=
        ∑ C ∈ (fixedInterval L A B).erase A,
          charPoly M L (mobiusFn L) A C * klFn M L C B with hR_def
      have hP_eq : klFn M L A B =
          ∑ i ∈ Finset.range ((r + 1) / 2), Polynomial.C (R.coeff (r - i)) * Polynomial.X ^ i := by
        conv_lhs => rw [klFn]
        simp only [hAB, ↓reduceIte, hEq, hr_def, hR_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_attach (s := (fixedInterval L A B).erase A)
          (f := fun C => charPoly M L (mobiusFn L) A C * klFn M L C B)]
      have hR_deg : ∀ i, r < i → R.coeff i = 0 := by
        intro i hi
        rw [hR_def, Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro C hC
        have hC' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase hC)
        have hlt : B.card - C.card < k := by
          rw [← hk]
          exact card_sub_lt_of_erase_left hC
        have hCdeg := (ih (B.card - C.card) hlt C hC'.1 B hB hC'.2.2 rfl).1
        have hadd := relativeRank_add M hC'.2.1 hC'.2.2
        exact coeff_mul_eq_zero_of_gt
          (fun j hj => coeff_charPoly_eq_zero_of_gt M L (mobiusFn L) hj)
          hCdeg (by omega)
      have hR_anti : reverseAt r R = -R := by
        rw [hR_def, reverseAt_sum]
        have hterm :
            ∀ C ∈ (fixedInterval L A B).erase A,
              reverseAt r (charPoly M L (mobiusFn L) A C * klFn M L C B) =
              reverseAt (relativeRank M A C) (charPoly M L (mobiusFn L) A C) *
                ∑ D ∈ fixedInterval L C B, charPoly M L (mobiusFn L) C D * klFn M L D B := by
          intro C hC
          have hC' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase hC)
          have hlt : B.card - C.card < k := by
            rw [← hk]
            exact card_sub_lt_of_erase_left hC
          have hCih := ih (B.card - C.card) hlt C hC'.1 B hB hC'.2.2 rfl
          have hadd : relativeRank M A C + relativeRank M C B = r :=
            relativeRank_add M hC'.2.1 hC'.2.2
          rw [← hadd, reverseAt_mul
            (fun j hj => coeff_charPoly_eq_zero_of_gt M L (mobiusFn L) hj) hCih.1, hCih.2]
        rw [Finset.sum_congr rfl hterm]
        simp_rw [Finset.mul_sum]
        have hswap :
            (∑ C ∈ (fixedInterval L A B).erase A, ∑ D ∈ fixedInterval L C B,
              reverseAt (relativeRank M A C) (charPoly M L (mobiusFn L) A C) *
                (charPoly M L (mobiusFn L) C D * klFn M L D B)) =
            ∑ D ∈ (fixedInterval L A B).erase A,
              (∑ C ∈ (fixedInterval L A D).erase A,
                reverseAt (relativeRank M A C) (charPoly M L (mobiusFn L) A C) *
                  charPoly M L (mobiusFn L) C D) * klFn M L D B := by
          have hAmem : A ∈ fixedInterval L A B := mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hAB⟩
          have hfull := interval_sum_swap L A B (fun C D =>
            if C = A then (0 : Polynomial ℂ)
            else reverseAt (relativeRank M A C) (charPoly M L (mobiusFn L) A C) *
              (charPoly M L (mobiusFn L) C D * klFn M L D B))
          have hlhs :
              (∑ C ∈ fixedInterval L A B, ∑ D ∈ fixedInterval L C B,
                if C = A then (0 : Polynomial ℂ)
                else reverseAt (relativeRank M A C) (charPoly M L (mobiusFn L) A C) *
                  (charPoly M L (mobiusFn L) C D * klFn M L D B)) =
              ∑ C ∈ (fixedInterval L A B).erase A, ∑ D ∈ fixedInterval L C B,
                reverseAt (relativeRank M A C) (charPoly M L (mobiusFn L) A C) *
                  (charPoly M L (mobiusFn L) C D * klFn M L D B) := by
            rw [← Finset.add_sum_erase _ _ hAmem]
            simp only [↓reduceIte, Finset.sum_const_zero, zero_add]
            refine Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun D _ => ?_
            rw [if_neg (Finset.ne_of_mem_erase hC)]
          have hrhs :
              (∑ D ∈ fixedInterval L A B, ∑ C ∈ fixedInterval L A D,
                if C = A then (0 : Polynomial ℂ)
                else reverseAt (relativeRank M A C) (charPoly M L (mobiusFn L) A C) *
                  (charPoly M L (mobiusFn L) C D * klFn M L D B)) =
              ∑ D ∈ (fixedInterval L A B).erase A,
                (∑ C ∈ (fixedInterval L A D).erase A,
                  reverseAt (relativeRank M A C) (charPoly M L (mobiusFn L) A C) *
                    charPoly M L (mobiusFn L) C D) * klFn M L D B := by
            rw [← Finset.add_sum_erase _ _ hAmem]
            rw [fixedInterval_self hA, Finset.sum_singleton]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun D hD => ?_
            have hD' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase hD)
            have hAmemD : A ∈ fixedInterval L A D :=
              mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hD'.2.1⟩
            rw [← Finset.add_sum_erase _ _ hAmemD]
            simp only [↓reduceIte, zero_add, Finset.sum_mul]
            refine Finset.sum_congr rfl fun C hC => ?_
            rw [if_neg (Finset.ne_of_mem_erase hC), mul_assoc]
          rw [← hlhs, hfull, hrhs]
        rw [hswap, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun D hD => ?_
        have hDne : D ≠ A := Finset.ne_of_mem_erase hD
        have hD' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase hD)
        have hpk := pKernel_identity M L (mobiusFn L)
          (fun X hX Y hY hXY => mobiusFn_right_inv L hX hY hXY) hA hD'.1 hD'.2.1
        rw [if_neg (Ne.symm hDne)] at hpk
        have hAmemD : A ∈ fixedInterval L A D :=
          mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hD'.2.1⟩
        rw [← Finset.add_sum_erase _ _ hAmemD] at hpk
        rw [relativeRank_self, charPoly_self M L (mobiusFn L) hA (mobiusFn_self L A),
            reverseAt_zero] at hpk
        simp only [Polynomial.coeff_one_zero, map_one, one_mul] at hpk
        have hneg :
            (∑ C ∈ (fixedInterval L A D).erase A,
              reverseAt (relativeRank M A C) (charPoly M L (mobiusFn L) A C) *
                charPoly M L (mobiusFn L) C D) =
            -charPoly M L (mobiusFn L) A D := eq_neg_of_add_eq_zero_right hpk
        rw [hneg, neg_mul]
      have hAmem : A ∈ fixedInterval L A B := mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hAB⟩
      rw [← Finset.add_sum_erase _ _ hAmem,
          charPoly_self M L (mobiusFn L) hA (mobiusFn_self L A), one_mul]
      change reverseAt r (klFn M L A B) = klFn M L A B + R
      have hPcoeff : ∀ j : ℕ, (klFn M L A B).coeff j =
          if 2 * j < r then R.coeff (r - j) else 0 := by
        intro j
        rw [hP_eq, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        split_ifs with hj
        · rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hne
            simp [Ne.symm hne]
          · intro hmem
            exfalso
            exact hmem (Finset.mem_range.mpr (by omega))
        · apply Finset.sum_eq_zero
          intro i hi
          have hi' : i < (r + 1) / 2 := Finset.mem_range.mp hi
          have : j ≠ i := by omega
          simp [this]
      ext j
      rw [coeff_reverseAt, Polynomial.coeff_add, hPcoeff j]
      by_cases hjr : j ≤ r
      · rw [if_pos hjr, hPcoeff (r - j)]
        have hanti_j : R.coeff (r - j) = -R.coeff j := by
          have := congrArg (fun p : Polynomial ℂ => p.coeff j) hR_anti
          rw [coeff_reverseAt, if_pos hjr, Polynomial.coeff_neg] at this
          exact this
        by_cases h1 : 2 * j < r
        · have h2 : ¬ 2 * (r - j) < r := by omega
          rw [if_pos h1, if_neg h2, hanti_j]
          ring
        · by_cases h2 : 2 * (r - j) < r
          · rw [if_neg h1, if_pos h2]
            have hsub : r - (r - j) = j := by omega
            rw [hsub, zero_add]
          · have hmid : r - j = j := by omega
            rw [if_neg h1, if_neg h2, zero_add]
            rw [hmid] at hanti_j
            have hzero : R.coeff j + R.coeff j = 0 := by
              calc R.coeff j + R.coeff j = R.coeff j + (-R.coeff j) := by rw [← hanti_j]
                _ = 0 := add_neg_cancel _
            have : (2 : ℂ) * R.coeff j = 0 := by linear_combination hzero
            exact ((mul_eq_zero.mp this).resolve_left (by norm_num)).symm
      · rw [if_neg hjr]
        have h1 : ¬ 2 * j < r := by omega
        rw [if_neg h1, hR_deg j (by omega), add_zero]

private noncomputable def signedInvKLFn {n : ℕ} (M : Matroid (Fin n))
    (L : Finset (GroundSubset n)) (A B : GroundSubset n) : Polynomial ℂ :=
  if A ⊆ B then
    if A = B then 1
    else - ∑ C ∈ ((fixedInterval L A B).erase A).attach,
      have : B.card - C.1.card < B.card - A.card := card_sub_lt_of_erase_left C.2
      klFn M L A C.1 * signedInvKLFn M L C.1 B
  else 0
termination_by B.card - A.card

private lemma signedInvKLFn_self {n : ℕ} (M : Matroid (Fin n)) (L : Finset (GroundSubset n))
    (A : GroundSubset n) :
    signedInvKLFn M L A A = 1 := by
  rw [signedInvKLFn]
  simp

private lemma signedInvKLFn_right_inv {n : ℕ} (M : Matroid (Fin n))
    (L : Finset (GroundSubset n)) {A B : GroundSubset n}
    (hA : A ∈ L) (hB : B ∈ L) (hAB : A ⊆ B) :
    (∑ C ∈ fixedInterval L A B, klFn M L A C * signedInvKLFn M L C B) =
    if A = B then 1 else 0 := by
  by_cases hEq : A = B
  · subst hEq
    rw [fixedInterval_self hA, Finset.sum_singleton, klFn_self, signedInvKLFn_self, mul_one]
    simp
  · rw [if_neg hEq]
    have hAmem : A ∈ fixedInterval L A B := mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hAB⟩
    rw [← Finset.add_sum_erase _ _ hAmem, klFn_self, one_mul]
    conv_lhs => arg 1; rw [signedInvKLFn]
    simp only [hAB, ↓reduceIte, hEq]
    rw [Finset.sum_attach (s := (fixedInterval L A B).erase A)
      (f := fun C => klFn M L A C * signedInvKLFn M L C B)]
    ring

private lemma exists_validIntervalData {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (L : Finset (GroundSubset n)) (hL : ∀ F ∈ L, M.IsFlat (F : Set (Fin n))) :
    ∃ D : IntervalData n, ValidIntervalData M L D := by
  refine ⟨⟨mobiusFn L, klFn M L, signedInvKLFn M L⟩, ?_⟩
  intro A hA B hB hAB
  refine ⟨mobiusFn_right_inv L hA hB hAB, ?_, ?_, ?_, signedInvKLFn_right_inv M L hA hB hAB⟩
  · rintro rfl
    exact klFn_self M L A
  · intro hne i hi
    exact klFn_coeff_eq_zero_of_le_two_mul M L hAB hne hi
  · exact (klFn_properties M hE L hL A hA B hB hAB).2

end ValidIntervalDataConstruction

section PalindromicityAndConstantTerm

private lemma valid_mobius_self {n : ℕ} {M : Matroid (Fin n)} {L : Finset (GroundSubset n)}
    {D : IntervalData n} (hD : ValidIntervalData M L D) {A : GroundSubset n} (hA : A ∈ L) :
    D.mobius A A = 1 := by
  have h := (hD A hA A hA Finset.Subset.rfl).1
  rw [fixedInterval_self hA, Finset.sum_singleton] at h
  simpa using h

private lemma valid_signedInvKL_self {n : ℕ} {M : Matroid (Fin n)}
    {L : Finset (GroundSubset n)} {D : IntervalData n} (hD : ValidIntervalData M L D)
    {A : GroundSubset n} (hA : A ∈ L) :
    D.signedInverseKL A A = 1 := by
  have h := (hD A hA A hA Finset.Subset.rfl).2.2.2.2
  have hkl := (hD A hA A hA Finset.Subset.rfl).2.1 rfl
  rw [fixedInterval_self hA, Finset.sum_singleton, hkl, one_mul] at h
  simpa using h

private lemma valid_kl_coeff_gt_zero {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ)
    {L : Finset (GroundSubset n)} (hL : ∀ F ∈ L, M.IsFlat (F : Set (Fin n)))
    {D : IntervalData n} (hD : ValidIntervalData M L D)
    {A B : GroundSubset n} (hA : A ∈ L) (hB : B ∈ L) (hAB : A ⊆ B)
    {i : ℕ} (hi : relativeRank M A B < i) :
    (D.kl A B).coeff i = 0 := by
  by_cases hEq : A = B
  · subst hEq
    rw [(hD A hA A hA Finset.Subset.rfl).2.1 rfl, Polynomial.coeff_one]
    rw [relativeRank_self] at hi
    have : i ≠ 0 := by omega
    simp [this]
  · exact (hD A hA B hB hAB).2.2.1 hEq i (by omega)

private lemma valid_signedInvKL_coeff_gt_zero {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) {L : Finset (GroundSubset n)}
    (hL : ∀ F ∈ L, M.IsFlat (F : Set (Fin n)))
    {D : IntervalData n} (hD : ValidIntervalData M L D) :
    ∀ A ∈ L, ∀ B ∈ L, A ⊆ B →
      ∀ i, relativeRank M A B < i → (D.signedInverseKL A B).coeff i = 0 := by
  suffices h : ∀ k : ℕ, ∀ A ∈ L, ∀ B ∈ L, A ⊆ B → B.card - A.card = k →
      ∀ i, relativeRank M A B < i → (D.signedInverseKL A B).coeff i = 0 by
    intro A hA B hB hAB
    exact h (B.card - A.card) A hA B hB hAB rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hA B hB hAB hk i hi
    by_cases hEq : A = B
    · subst hEq
      rw [valid_signedInvKL_self hD hA, Polynomial.coeff_one]
      rw [relativeRank_self] at hi
      have : i ≠ 0 := by omega
      simp [this]
    · have hsum := (hD A hA B hB hAB).2.2.2.2
      rw [if_neg hEq] at hsum
      have hAmem : A ∈ fixedInterval L A B := mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hAB⟩
      rw [← Finset.add_sum_erase _ _ hAmem, (hD A hA A hA Finset.Subset.rfl).2.1 rfl, one_mul] at hsum
      have hQeq : D.signedInverseKL A B =
          -∑ C ∈ (fixedInterval L A B).erase A, D.kl A C * D.signedInverseKL C B :=
        eq_neg_of_add_eq_zero_left hsum
      rw [hQeq, Polynomial.coeff_neg, Polynomial.finsetSum_coeff, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro C hC
      have hC' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase hC)
      have hlt : B.card - C.card < k := by
        rw [← hk]
        exact card_sub_lt_of_erase_left hC
      have hadd := relativeRank_add M hC'.2.1 hC'.2.2
      exact coeff_mul_eq_zero_of_gt
        (fun j hj => valid_kl_coeff_gt_zero hE hL hD hA hC'.1 hC'.2.1 hj)
        (fun j hj => ih (B.card - C.card) hlt C hC'.1 B hB hC'.2.2 rfl j hj)
        (by omega)

private lemma valid_signedInvKL_left_inv {n : ℕ} {M : Matroid (Fin n)}
    {L : Finset (GroundSubset n)} {D : IntervalData n} (hD : ValidIntervalData M L D) :
    ∀ A ∈ L, ∀ B ∈ L, A ⊆ B →
      (∑ C ∈ fixedInterval L A B, D.signedInverseKL A C * D.kl C B) =
      if A = B then 1 else 0 := by
  suffices h : ∀ k : ℕ, ∀ A ∈ L, ∀ B ∈ L, A ⊆ B → B.card - A.card = k →
      (∑ C ∈ fixedInterval L A B, D.signedInverseKL A C * D.kl C B) =
      if A = B then 1 else 0 by
    intro A hA B hB hAB
    exact h (B.card - A.card) A hA B hB hAB rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hA B hB hAB hk
    by_cases hEq : A = B
    · subst hEq
      rw [fixedInterval_self hA, Finset.sum_singleton, valid_signedInvKL_self hD hA,
          (hD A hA A hA Finset.Subset.rfl).2.1 rfl, mul_one, if_pos rfl]
    · rw [if_neg hEq]
      have hdouble :
          (∑ E ∈ fixedInterval L A B,
            (∑ C ∈ fixedInterval L A E, D.signedInverseKL A C * D.kl C E) *
              D.signedInverseKL E B) = D.signedInverseKL A B := by
        simp_rw [Finset.sum_mul]
        rw [← interval_sum_swap]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_eq_single B]
        · rw [(hD B hB B hB Finset.Subset.rfl).2.2.2.2, if_pos rfl, mul_one]
        · intro C hC hCB
          have hC' := mem_fixedInterval_iff.mp hC
          rw [(hD C hC'.1 B hB hC'.2.2).2.2.2.2, if_neg hCB, mul_zero]
        · intro hnot
          exfalso
          exact hnot (mem_fixedInterval_iff.mpr ⟨hB, hAB, Finset.Subset.rfl⟩)
      have hBmem : B ∈ fixedInterval L A B := mem_fixedInterval_iff.mpr ⟨hB, hAB, Finset.Subset.rfl⟩
      rw [← Finset.add_sum_erase _ _ hBmem, valid_signedInvKL_self hD hB, mul_one] at hdouble
      have hrest :
          (∑ E ∈ (fixedInterval L A B).erase B,
            (∑ C ∈ fixedInterval L A E, D.signedInverseKL A C * D.kl C E) *
              D.signedInverseKL E B) = D.signedInverseKL A B := by
        have hAmem : A ∈ (fixedInterval L A B).erase B :=
          Finset.mem_erase.mpr ⟨hEq, mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hAB⟩⟩
        rw [Finset.sum_eq_single A]
        · rw [fixedInterval_self hA, Finset.sum_singleton, valid_signedInvKL_self hD hA,
              (hD A hA A hA Finset.Subset.rfl).2.1 rfl, mul_one, one_mul]
        · intro E hE hEA
          have hlt : E.card - A.card < k := by
            rw [← hk]
            exact card_sub_lt_of_erase_right hE
          have hE' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase hE)
          rw [ih (E.card - A.card) hlt A hA E hE'.1 hE'.2.1 rfl, if_neg (Ne.symm hEA), zero_mul]
        · intro hnot
          exact (hnot hAmem).elim
      rw [hrest] at hdouble
      exact add_right_cancel (hdouble.trans (zero_add (D.signedInverseKL A B)).symm)

private lemma valid_kl_coeff_zero {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ)
    {L : Finset (GroundSubset n)} (hL : ∀ F ∈ L, M.IsFlat (F : Set (Fin n)))
    {D : IntervalData n} (hD : ValidIntervalData M L D)
    {A B : GroundSubset n} (hA : A ∈ L) (hB : B ∈ L) (hAB : A ⊆ B) :
    (D.kl A B).coeff 0 = 1 := by
  by_cases hEq : A = B
  · subst hEq
    rw [(hD A hA A hA Finset.Subset.rfl).2.1 rfl]
    simp
  · have hrev := (hD A hA B hB hAB).2.2.2.1
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (relativeRank M A B)) hrev
    rw [coeff_reverseAt, if_pos le_rfl, Nat.sub_self, Polynomial.finsetSum_coeff] at hcoeff
    rw [hcoeff]
    have hBmem : B ∈ fixedInterval L A B := mem_fixedInterval_iff.mpr ⟨hB, hAB, Finset.Subset.rfl⟩
    rw [Finset.sum_eq_single B]
    · rw [(hD B hB B hB Finset.Subset.rfl).2.1 rfl, mul_one, Polynomial.finsetSum_coeff]
      have hAmem : A ∈ fixedInterval L A B := mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hAB⟩
      rw [Finset.sum_eq_single A]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, valid_mobius_self hD hA]
      · intro E hEmem hEA
        have hE' := mem_fixedInterval_iff.mp hEmem
        have hpos := relativeRank_pos_of_ssubset_flat M hE (hL A hA) (hL E hE'.1)
          (Finset.ssubset_iff_subset_ne.mpr ⟨hE'.2.1, hEA.symm⟩)
        have hadd := relativeRank_add M hE'.2.1 hE'.2.2
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · intro hnot
        exact (hnot hAmem).elim
    · intro C hC hCB
      have hC' := mem_fixedInterval_iff.mp hC
      have hpos := relativeRank_pos_of_ssubset_flat M hE (hL C hC'.1) (hL B hB)
        (Finset.ssubset_iff_subset_ne.mpr ⟨hC'.2.2, hCB⟩)
      have hadd := relativeRank_add M hC'.2.1 hC'.2.2
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases h1 : relativeRank M A C < x.1
      · change (charPoly M L D.mobius A C).coeff x.1 * (D.kl C B).coeff x.2 = 0
        rw [coeff_charPoly_eq_zero_of_gt M L D.mobius h1, zero_mul]
      · have h2 : relativeRank M C B ≤ 2 * x.2 := by omega
        rw [(hD C hC'.1 B hB hC'.2.2).2.2.1 hCB x.2 h2, mul_zero]
    · intro hnot
      exact (hnot hBmem).elim

private lemma valid_signedInvKL_coeff_zero {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ)
    {L : Finset (GroundSubset n)} (hL : ∀ F ∈ L, M.IsFlat (F : Set (Fin n)))
    {D : IntervalData n} (hD : ValidIntervalData M L D) :
    ∀ A ∈ L, ∀ B ∈ L, A ⊆ B → (D.signedInverseKL A B).coeff 0 = D.mobius A B := by
  have hleft := mobius_left_inv_of_right_inv L D.mobius (fun A hA B hB hAB => (hD A hA B hB hAB).1)
  suffices h : ∀ k : ℕ, ∀ A ∈ L, ∀ B ∈ L, A ⊆ B → B.card - A.card = k →
      (D.signedInverseKL A B).coeff 0 = D.mobius A B by
    intro A hA B hB hAB
    exact h (B.card - A.card) A hA B hB hAB rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hA B hB hAB hk
    by_cases hEq : A = B
    · subst hEq
      rw [valid_signedInvKL_self hD hA, valid_mobius_self hD hA]
      simp
    · have hsum := congrArg (fun p : Polynomial ℂ => p.coeff 0) (hD A hA B hB hAB).2.2.2.2
      rw [if_neg hEq, Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hsum
      have hterm : ∀ C ∈ fixedInterval L A B,
          (D.kl A C * D.signedInverseKL C B).coeff 0 = (D.signedInverseKL C B).coeff 0 := by
        intro C hC
        have hC' := mem_fixedInterval_iff.mp hC
        rw [Polynomial.mul_coeff_zero, valid_kl_coeff_zero hE hL hD hA hC'.1 hC'.2.1, one_mul]
      rw [Finset.sum_congr rfl hterm] at hsum
      have hAmem : A ∈ fixedInterval L A B := mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hAB⟩
      rw [← Finset.add_sum_erase _ _ hAmem] at hsum
      have hrest :
          (∑ C ∈ (fixedInterval L A B).erase A, (D.signedInverseKL C B).coeff 0) =
          ∑ C ∈ (fixedInterval L A B).erase A, D.mobius C B := by
        refine Finset.sum_congr rfl fun C hC => ?_
        have hC' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase hC)
        have hlt : B.card - C.card < k := by
          rw [← hk]
          exact card_sub_lt_of_erase_left hC
        exact ih (B.card - C.card) hlt C hC'.1 B hB hC'.2.2 rfl
      rw [hrest] at hsum
      have hmob := hleft A hA B hB hAB
      rw [if_neg hEq, ← Finset.add_sum_erase _ _ hAmem] at hmob
      linear_combination hsum - hmob

private lemma valid_reverseAt_signedInvKL {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ)
    {L : Finset (GroundSubset n)} (hL : ∀ F ∈ L, M.IsFlat (F : Set (Fin n)))
    {D : IntervalData n} (hD : ValidIntervalData M L D)
    {A B : GroundSubset n} (hA : A ∈ L) (hB : B ∈ L) (hAB : A ⊆ B) :
    reverseAt (relativeRank M A B) (D.signedInverseKL A B) =
      ∑ E ∈ fixedInterval L A B,
        D.signedInverseKL A E * reverseAt (relativeRank M E B) (charPoly M L D.mobius E B) := by
  have haux : ∀ X ∈ L, ∀ Y ∈ L, X ⊆ Y →
      (∑ C ∈ fixedInterval L X Y,
        D.kl X C * reverseAt (relativeRank M C Y) (D.signedInverseKL C Y)) =
      reverseAt (relativeRank M X Y) (charPoly M L D.mobius X Y) := by
    intro X hX Y hY hXY
    have hstep1 :
        reverseAt (relativeRank M X Y) (charPoly M L D.mobius X Y) =
        ∑ E ∈ fixedInterval L X Y,
          reverseAt (relativeRank M X E) (charPoly M L D.mobius X E) *
            reverseAt (relativeRank M E Y)
              (∑ C ∈ fixedInterval L E Y, D.kl E C * D.signedInverseKL C Y) := by
      rw [Finset.sum_eq_single Y]
      · rw [(hD Y hY Y hY Finset.Subset.rfl).2.2.2.2, if_pos rfl, relativeRank_self, reverseAt_zero]
        simp
      · intro E hE hEY
        have hE' := mem_fixedInterval_iff.mp hE
        rw [(hD E hE'.1 Y hY hE'.2.2).2.2.2.2, if_neg hEY]
        have hzero : reverseAt (relativeRank M E Y) 0 = 0 := by
          ext k
          simp [coeff_reverseAt]
        rw [hzero, mul_zero]
      · intro hnot
        exfalso
        exact hnot (mem_fixedInterval_iff.mpr ⟨hY, hXY, Finset.Subset.rfl⟩)
    rw [hstep1]
    have hstep2 :
        ∀ E ∈ fixedInterval L X Y,
          reverseAt (relativeRank M X E) (charPoly M L D.mobius X E) *
            reverseAt (relativeRank M E Y)
              (∑ C ∈ fixedInterval L E Y, D.kl E C * D.signedInverseKL C Y) =
          ∑ C ∈ fixedInterval L E Y, ∑ F ∈ fixedInterval L E C,
            (reverseAt (relativeRank M X E) (charPoly M L D.mobius X E) *
              charPoly M L D.mobius E F) *
              (D.kl F C * reverseAt (relativeRank M C Y) (D.signedInverseKL C Y)) := by
      intro E hEmem
      have hE' := mem_fixedInterval_iff.mp hEmem
      rw [reverseAt_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC => ?_
      have hC' := mem_fixedInterval_iff.mp hC
      have hadd := relativeRank_add M hC'.2.1 hC'.2.2
      rw [← hadd, reverseAt_mul
        (fun i hi => valid_kl_coeff_gt_zero hE hL hD hE'.1 hC'.1 hC'.2.1 hi)
        (fun j hj => valid_signedInvKL_coeff_gt_zero hE hL hD C hC'.1 Y hY hC'.2.2 j hj)]
      have hklrev := (hD E hE'.1 C hC'.1 hC'.2.1).2.2.2.1
      change reverseAt (relativeRank M X E) (charPoly M L D.mobius X E) *
          (reverseAt (relativeRank M E C) (D.kl E C) *
            reverseAt (relativeRank M C Y) (D.signedInverseKL C Y)) = _
      rw [hklrev, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun F _ => ?_
      change reverseAt (relativeRank M X E) (charPoly M L D.mobius X E) *
          ((charPoly M L D.mobius E F * D.kl F C) *
            reverseAt (relativeRank M C Y) (D.signedInverseKL C Y)) =
        (reverseAt (relativeRank M X E) (charPoly M L D.mobius X E) *
          charPoly M L D.mobius E F) *
          (D.kl F C * reverseAt (relativeRank M C Y) (D.signedInverseKL C Y))
      ring
    rw [Finset.sum_congr rfl hstep2]
    rw [interval_sum_swap L X Y (fun E C =>
      ∑ F ∈ fixedInterval L E C,
        (reverseAt (relativeRank M X E) (charPoly M L D.mobius X E) *
          charPoly M L D.mobius E F) *
          (D.kl F C * reverseAt (relativeRank M C Y) (D.signedInverseKL C Y)))]
    symm
    refine Finset.sum_congr rfl fun C hC => ?_
    have hC' := mem_fixedInterval_iff.mp hC
    rw [interval_sum_swap L X C (fun E F =>
      (reverseAt (relativeRank M X E) (charPoly M L D.mobius X E) *
        charPoly M L D.mobius E F) *
        (D.kl F C * reverseAt (relativeRank M C Y) (D.signedInverseKL C Y)))]
    rw [Finset.sum_eq_single X]
    · rw [fixedInterval_self hX, Finset.sum_singleton, relativeRank_self,
          charPoly_self M L D.mobius hX (valid_mobius_self hD hX), reverseAt_zero]
      simp
    · intro F hF hFX
      have hF' := mem_fixedInterval_iff.mp hF
      rw [← Finset.sum_mul, pKernel_identity M L D.mobius
        (fun U hU V hV hUV => (hD U hU V hV hUV).1) hX hF'.1 hF'.2.1,
        if_neg (Ne.symm hFX), zero_mul]
    · intro hnot
      exfalso
      exact hnot (mem_fixedInterval_iff.mpr ⟨hX, Finset.Subset.rfl, hC'.2.1⟩)
  symm
  calc
    (∑ E ∈ fixedInterval L A B,
        D.signedInverseKL A E * reverseAt (relativeRank M E B) (charPoly M L D.mobius E B))
      = ∑ E ∈ fixedInterval L A B,
          D.signedInverseKL A E * ∑ C ∈ fixedInterval L E B,
            D.kl E C * reverseAt (relativeRank M C B) (D.signedInverseKL C B) := by
          refine Finset.sum_congr rfl fun E hE => ?_
          have hE' := mem_fixedInterval_iff.mp hE
          rw [haux E hE'.1 B hB hE'.2.2]
    _ = ∑ C ∈ fixedInterval L A B,
          (∑ E ∈ fixedInterval L A C, D.signedInverseKL A E * D.kl E C) *
            reverseAt (relativeRank M C B) (D.signedInverseKL C B) := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [interval_sum_swap]
          simp_rw [Finset.sum_mul]
    _ = reverseAt (relativeRank M A B) (D.signedInverseKL A B) := by
          rw [Finset.sum_eq_single A]
          · rw [valid_signedInvKL_left_inv hD A hA A hA Finset.Subset.rfl, if_pos rfl, one_mul]
          · intro C hC hCA
            have hC' := mem_fixedInterval_iff.mp hC
            rw [valid_signedInvKL_left_inv hD A hA C hC'.1 hC'.2.1, if_neg (Ne.symm hCA), zero_mul]
          · intro hnot
            exfalso
            exact hnot (mem_fixedInterval_iff.mpr ⟨hA, Finset.Subset.rfl, hAB⟩)

private lemma inverseZValue_coeff_gt_zero {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    (D : IntervalData n) (hD : ValidIntervalData M (fixedFlats M π) D)
    {k : ℕ} (hk : M.eRank.toNat < k) :
    (inverseZValue M (fixedFlats M π) D).coeff k = 0 := by
  classical
  have hL : ∀ F ∈ fixedFlats M π, M.IsFlat (F : Set (Fin n)) := fun F hF =>
    fixedFlats_isFlat M π hF
  have hA0 : botFlat M ∈ fixedFlats M π := botFlat_mem_fixedFlats M hE π hπ
  have hB0 : (Finset.univ : GroundSubset n) ∈ fixedFlats M π := topFlat_mem_fixedFlats M hE π
  unfold inverseZValue
  change (((-1 : Polynomial ℂ) ^ relativeRank M (botFlat M) Finset.univ) *
    ∑ C ∈ fixedInterval (fixedFlats M π) (botFlat M) Finset.univ,
      D.signedInverseKL (botFlat M) C * Polynomial.X ^ relativeRank M C Finset.univ *
        Polynomial.C (D.mobius C Finset.univ)).coeff k = 0
  have hsign : (-1 : Polynomial ℂ) ^ relativeRank M (botFlat M) Finset.univ =
      Polynomial.C ((-1 : ℂ) ^ M.eRank.toNat) := by
    rw [relativeRank_bot_top M hE, map_pow, map_neg, map_one]
  rw [hsign, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  have hzero : (∑ C ∈ fixedInterval (fixedFlats M π) (botFlat M) Finset.univ,
      (D.signedInverseKL (botFlat M) C * Polynomial.X ^ relativeRank M C Finset.univ *
        Polynomial.C (D.mobius C Finset.univ)).coeff k) = 0 := by
    apply Finset.sum_eq_zero
    intro C hC
    have hC' := mem_fixedInterval_iff.mp hC
    have hadd : relativeRank M (botFlat M) C + relativeRank M C Finset.univ = M.eRank.toNat := by
      rw [relativeRank_add M hC'.2.1 hC'.2.2, relativeRank_bot_top M hE]
    have hmul : D.signedInverseKL (botFlat M) C * Polynomial.X ^ relativeRank M C Finset.univ *
        Polynomial.C (D.mobius C Finset.univ) =
        D.signedInverseKL (botFlat M) C *
          (Polynomial.C (D.mobius C Finset.univ) * Polynomial.X ^ relativeRank M C Finset.univ) := by
      ring
    rw [hmul]
    exact coeff_mul_eq_zero_of_gt
      (fun i hi => valid_signedInvKL_coeff_gt_zero hE hL hD (botFlat M) hA0 C hC'.1 hC'.2.1 i hi)
      (fun j hj => coeff_C_mul_X_pow_eq_zero_of_gt (D.mobius C Finset.univ) le_rfl hj)
      (by omega)
  rw [hzero, mul_zero]

private lemma inverseZValue_palindromic {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    (D : IntervalData n) (hD : ValidIntervalData M (fixedFlats M π) D) :
    reverseAt M.eRank.toNat (inverseZValue M (fixedFlats M π) D) =
      inverseZValue M (fixedFlats M π) D := by
  classical
  set L := fixedFlats M π
  have hL : ∀ F ∈ L, M.IsFlat (F : Set (Fin n)) := fun F hF => fixedFlats_isFlat M π hF
  have hA0 : botFlat M ∈ L := botFlat_mem_fixedFlats M hE π hπ
  have hB0 : (Finset.univ : GroundSubset n) ∈ L := topFlat_mem_fixedFlats M hE π
  have hleft := mobius_left_inv_of_right_inv L D.mobius (fun A hA B hB hAB => (hD A hA B hB hAB).1)
  unfold inverseZValue
  change reverseAt M.eRank.toNat
      ((-1 : Polynomial ℂ) ^ relativeRank M (botFlat M) Finset.univ *
        ∑ C ∈ fixedInterval L (botFlat M) Finset.univ,
          D.signedInverseKL (botFlat M) C * Polynomial.X ^ relativeRank M C Finset.univ *
            Polynomial.C (D.mobius C Finset.univ)) =
      (-1 : Polynomial ℂ) ^ relativeRank M (botFlat M) Finset.univ *
        ∑ C ∈ fixedInterval L (botFlat M) Finset.univ,
          D.signedInverseKL (botFlat M) C * Polynomial.X ^ relativeRank M C Finset.univ *
            Polynomial.C (D.mobius C Finset.univ)
  have hsign : (-1 : Polynomial ℂ) ^ relativeRank M (botFlat M) Finset.univ =
      Polynomial.C ((-1 : ℂ) ^ M.eRank.toNat) := by
    rw [relativeRank_bot_top M hE, map_pow, map_neg, map_one]
  rw [hsign, reverseAt_C_mul]
  congr 1
  rw [reverseAt_sum]
  have hstep1 :
      (∑ C ∈ fixedInterval L (botFlat M) Finset.univ,
        reverseAt M.eRank.toNat
          (D.signedInverseKL (botFlat M) C * Polynomial.X ^ relativeRank M C Finset.univ *
            Polynomial.C (D.mobius C Finset.univ))) =
      ∑ C ∈ fixedInterval L (botFlat M) Finset.univ,
        reverseAt (relativeRank M (botFlat M) C) (D.signedInverseKL (botFlat M) C) *
          Polynomial.C (D.mobius C Finset.univ) := by
    refine Finset.sum_congr rfl fun C hC => ?_
    have hC' := mem_fixedInterval_iff.mp hC
    have hadd : relativeRank M (botFlat M) C + relativeRank M C Finset.univ = M.eRank.toNat := by
      rw [relativeRank_add M hC'.2.1 hC'.2.2, relativeRank_bot_top M hE]
    rw [mul_assoc, ← hadd, reverseAt_mul
      (fun i hi => valid_signedInvKL_coeff_gt_zero hE hL hD (botFlat M) hA0 C hC'.1 hC'.2.1 i hi)
      (fun j hj => by
        rw [mul_comm]
        exact coeff_C_mul_X_pow_eq_zero_of_gt (D.mobius C Finset.univ) le_rfl hj),
      reverseAt_X_pow_mul_C]
  rw [hstep1]
  have hstep2 :
      (∑ C ∈ fixedInterval L (botFlat M) Finset.univ,
        reverseAt (relativeRank M (botFlat M) C) (D.signedInverseKL (botFlat M) C) *
          Polynomial.C (D.mobius C Finset.univ)) =
      ∑ C ∈ fixedInterval L (botFlat M) Finset.univ,
        ∑ E ∈ fixedInterval L (botFlat M) C,
          ∑ F ∈ fixedInterval L E C,
            D.signedInverseKL (botFlat M) E *
              (Polynomial.C (D.mobius E F) * Polynomial.X ^ relativeRank M E F) *
              Polynomial.C (D.mobius C Finset.univ) := by
    refine Finset.sum_congr rfl fun C hC => ?_
    have hC' := mem_fixedInterval_iff.mp hC
    rw [valid_reverseAt_signedInvKL hE hL hD hA0 hC'.1 hC'.2.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [reverseAt_charPoly, Finset.mul_sum, Finset.sum_mul]
  rw [hstep2]
  rw [← interval_sum_swap L (botFlat M) Finset.univ (fun E C =>
    ∑ F ∈ fixedInterval L E C,
      D.signedInverseKL (botFlat M) E *
        (Polynomial.C (D.mobius E F) * Polynomial.X ^ relativeRank M E F) *
        Polynomial.C (D.mobius C Finset.univ))]
  refine Finset.sum_congr rfl fun E hE' => ?_
  have hE'' := mem_fixedInterval_iff.mp hE'
  rw [← interval_sum_swap L E Finset.univ (fun F C =>
    D.signedInverseKL (botFlat M) E *
      (Polynomial.C (D.mobius E F) * Polynomial.X ^ relativeRank M E F) *
      Polynomial.C (D.mobius C Finset.univ))]
  rw [Finset.sum_eq_single Finset.univ]
  · rw [fixedInterval_self hB0, Finset.sum_singleton, valid_mobius_self hD hB0, map_one, mul_one]
    ring
  · intro F hF hFB
    have hF' := mem_fixedInterval_iff.mp hF
    rw [← Finset.mul_sum, ← map_sum, hleft F hF'.1 Finset.univ hB0 hF'.2.2, if_neg hFB]
    simp
  · intro hnot
    exfalso
    exact hnot (mem_fixedInterval_iff.mpr ⟨hB0, Finset.subset_univ _, Finset.Subset.rfl⟩)

private lemma inverseZValue_coeff_symm {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    (D : IntervalData n) (hD : ValidIntervalData M (fixedFlats M π) D)
    {i : ℕ} (hi : i ≤ M.eRank.toNat) :
    (inverseZValue M (fixedFlats M π) D).coeff (M.eRank.toNat - i) =
      (inverseZValue M (fixedFlats M π) D).coeff i := by
  have hpal := congrArg (fun p : Polynomial ℂ => p.coeff i)
    (inverseZValue_palindromic M hE π hπ D hD)
  rw [coeff_reverseAt, if_pos hi] at hpal
  exact hpal

private lemma inverseZValue_coeff_zero {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    (D : IntervalData n) (hD : ValidIntervalData M (fixedFlats M π) D) :
    (inverseZValue M (fixedFlats M π) D).coeff 0 =
      (-1 : ℂ) ^ M.eRank.toNat * D.mobius (botFlat M) Finset.univ := by
  classical
  set L := fixedFlats M π
  have hL : ∀ F ∈ L, M.IsFlat (F : Set (Fin n)) := fun F hF => fixedFlats_isFlat M π hF
  have hA0 : botFlat M ∈ L := botFlat_mem_fixedFlats M hE π hπ
  have hB0 : (Finset.univ : GroundSubset n) ∈ L := topFlat_mem_fixedFlats M hE π
  unfold inverseZValue
  change (((-1 : Polynomial ℂ) ^ relativeRank M (botFlat M) Finset.univ) *
    ∑ C ∈ fixedInterval L (botFlat M) Finset.univ,
      D.signedInverseKL (botFlat M) C * Polynomial.X ^ relativeRank M C Finset.univ *
        Polynomial.C (D.mobius C Finset.univ)).coeff 0 = _
  have hsign : (-1 : Polynomial ℂ) ^ relativeRank M (botFlat M) Finset.univ =
      Polynomial.C ((-1 : ℂ) ^ M.eRank.toNat) := by
    rw [relativeRank_bot_top M hE, map_pow, map_neg, map_one]
  rw [hsign, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  congr 1
  rw [Finset.sum_eq_single Finset.univ]
  · rw [relativeRank_self, pow_zero, mul_one, valid_mobius_self hD hB0, map_one, mul_one]
    exact valid_signedInvKL_coeff_zero hE hL hD (botFlat M) hA0 Finset.univ hB0 (Finset.subset_univ _)
  · intro C hC hCB
    have hC' := mem_fixedInterval_iff.mp hC
    have hpos : 0 < relativeRank M C Finset.univ :=
      relativeRank_pos_of_ssubset_flat M hE (hL C hC'.1) (hL Finset.univ hB0)
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hCB⟩)
    rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow,
        if_neg (by omega)]
    ring
  · intro hnot
    exfalso
    exact hnot (mem_fixedInterval_iff.mpr ⟨hB0, Finset.subset_univ _, Finset.Subset.rfl⟩)

end PalindromicityAndConstantTerm

section HonestCharacterAlgebra

private lemma isHonestCharacter_zero {W : Type} [Group W] :
    IsHonestCharacter (fun _ : W => (0 : ℂ)) := by
  refine ⟨0, 1, fun w => ?_⟩
  simp [Matrix.trace]

private lemma isHonestCharacter_one {W : Type} [Group W] :
    IsHonestCharacter (fun _ : W => (1 : ℂ)) := by
  refine ⟨1, 1, fun w => ?_⟩
  simp [Matrix.trace]

private lemma isHonestCharacter_add {W : Type} [Group W] {χ₁ χ₂ : W → ℂ}
    (h₁ : IsHonestCharacter χ₁) (h₂ : IsHonestCharacter χ₂) :
    IsHonestCharacter (fun w => χ₁ w + χ₂ w) := by
  rcases h₁ with ⟨d₁, ρ₁, hρ₁⟩
  rcases h₂ with ⟨d₂, ρ₂, hρ₂⟩
  let e : Fin d₁ ⊕ Fin d₂ ≃ Fin (d₁ + d₂) := finSumFinEquiv
  let blockMat : W → Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℂ := fun w =>
    Matrix.reindex e e (Matrix.fromBlocks (ρ₁ w).val 0 0 (ρ₂ w).val)
  have h1 : blockMat 1 = 1 := by
    simp [blockMat, Matrix.fromBlocks_one, Matrix.reindex_apply]
  have hmul : ∀ u v : W, blockMat (u * v) = blockMat u * blockMat v := by
    intro u v
    ext i j
    simp only [blockMat, map_mul, Units.val_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.mul_apply]
    rw [← Equiv.sum_comp e]
    have hprod := congrFun (congrFun
      (Matrix.fromBlocks_multiply (ρ₁ u).val (0 : Matrix (Fin d₁) (Fin d₂) ℂ) 0 (ρ₂ u).val
        (ρ₁ v).val 0 0 (ρ₂ v).val) (e.symm i)) (e.symm j)
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hprod
    rw [← hprod]
    simp only [Matrix.mul_apply, Equiv.symm_apply_apply]
  let ρ : W →* Matrix.GeneralLinearGroup (Fin (d₁ + d₂)) ℂ :=
    { toFun := fun w =>
        { val := blockMat w
          inv := blockMat w⁻¹
          val_inv := by rw [← hmul, mul_inv_cancel, h1]
          inv_val := by rw [← hmul, inv_mul_cancel, h1] }
      map_one' := by
        ext i j
        exact congrFun (congrFun h1 i) j
      map_mul' := fun u v => by
        ext i j
        exact congrFun (congrFun (hmul u v) i) j }
  refine ⟨d₁ + d₂, ρ, fun w => ?_⟩
  change Matrix.trace (blockMat w) = χ₁ w + χ₂ w
  simp only [blockMat, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun x => Matrix.fromBlocks (ρ₁ w).val 0 0 (ρ₂ w).val x x)]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  exact congrArg₂ (· + ·) (hρ₁ w) (hρ₂ w)

private lemma isHonestCharacter_mul {W : Type} [Group W] {χ₁ χ₂ : W → ℂ}
    (h₁ : IsHonestCharacter χ₁) (h₂ : IsHonestCharacter χ₂) :
    IsHonestCharacter (fun w => χ₁ w * χ₂ w) := by
  rcases h₁ with ⟨d₁, ρ₁, hρ₁⟩
  rcases h₂ with ⟨d₂, ρ₂, hρ₂⟩
  let e : Fin d₁ × Fin d₂ ≃ Fin (d₁ * d₂) := finProdFinEquiv
  let kronMat : W → Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ := fun w =>
    Matrix.reindex e e (Matrix.kroneckerMap (· * ·) (ρ₁ w).val (ρ₂ w).val)
  have h1 : kronMat 1 = 1 := by
    simp [kronMat, Matrix.kroneckerMap_one_one, Matrix.reindex_apply]
  have hmul : ∀ u v : W, kronMat (u * v) = kronMat u * kronMat v := by
    intro u v
    ext i j
    simp only [kronMat, map_mul, Units.val_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.mul_apply]
    rw [← Equiv.sum_comp e]
    have hprod := congrFun (congrFun
      (Matrix.mul_kronecker_mul (ρ₁ u).val (ρ₁ v).val (ρ₂ u).val (ρ₂ v).val) (e.symm i)) (e.symm j)
    rw [hprod]
    simp only [Matrix.mul_apply, Equiv.symm_apply_apply]
  let ρ : W →* Matrix.GeneralLinearGroup (Fin (d₁ * d₂)) ℂ :=
    { toFun := fun w =>
        { val := kronMat w
          inv := kronMat w⁻¹
          val_inv := by rw [← hmul, mul_inv_cancel, h1]
          inv_val := by rw [← hmul, inv_mul_cancel, h1] }
      map_one' := by
        ext i j
        exact congrFun (congrFun h1 i) j
      map_mul' := fun u v => by
        ext i j
        exact congrFun (congrFun (hmul u v) i) j }
  refine ⟨d₁ * d₂, ρ, fun w => ?_⟩
  change Matrix.trace (kronMat w) = χ₁ w * χ₂ w
  simp only [kronMat, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun x => Matrix.kroneckerMap (· * ·) (ρ₁ w).val (ρ₂ w).val x x)]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  exact congrArg₂ (· * ·) (hρ₁ w) (hρ₂ w)

private lemma isHonestCharacter_perm {W : Type} [Group W] {t : ℕ}
    (act : W →* Equiv.Perm (Fin t)) :
    IsHonestCharacter (fun w => ((Finset.univ.filter fun j : Fin t => act w j = j).card : ℂ)) := by
  let permMat : Equiv.Perm (Fin t) → Matrix (Fin t) (Fin t) ℂ := fun π =>
    Matrix.of fun r c => if π c = r then 1 else 0
  have h1 : permMat 1 = 1 := by
    ext r c
    simp only [permMat, Matrix.of_apply, Equiv.Perm.one_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, Ne.symm hrc]
  have hmul : ∀ π₁ π₂ : Equiv.Perm (Fin t), permMat (π₁ * π₂) = permMat π₁ * permMat π₂ := by
    intro π₁ π₂
    ext r c
    simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
    rw [Finset.sum_eq_single (π₂ c)]
    · by_cases h : π₁ (π₂ c) = r <;> simp [h]
    · intro s _ hs
      simp [Ne.symm hs]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  let ρ : W →* Matrix.GeneralLinearGroup (Fin t) ℂ :=
    { toFun := fun w =>
        { val := permMat (act w)
          inv := permMat (act w⁻¹)
          val_inv := by rw [← hmul, ← map_mul, mul_inv_cancel, map_one, h1]
          inv_val := by rw [← hmul, ← map_mul, inv_mul_cancel, map_one, h1] }
      map_one' := by
        ext r c
        simpa using congrFun (congrFun h1 r) c
      map_mul' := fun u v => by
        ext r c
        simpa [map_mul] using congrFun (congrFun (hmul (act u) (act v)) r) c }
  refine ⟨t, ρ, fun w => ?_⟩
  change Matrix.trace (permMat (act w)) = _
  simp [Matrix.trace, permMat, Finset.sum_boole]

private lemma isHonestCharacter_perm_sub_one {W : Type} [Group W] {k : ℕ}
    (act : W →* Equiv.Perm (Fin (k + 1))) :
    IsHonestCharacter (fun w =>
      ((Finset.univ.filter fun j : Fin (k + 1) => act w j = j).card : ℂ) - 1) := by
  let redMat : Equiv.Perm (Fin (k + 1)) → Matrix (Fin k) (Fin k) ℂ := fun π =>
    Matrix.of fun r c =>
      (if π c.castSucc = r.castSucc then 1 else 0) -
        (if π (Fin.last k) = r.castSucc then 1 else 0)
  have h1 : redMat 1 = 1 := by
    ext r c
    dsimp [redMat]
    simp only [Matrix.one_apply]
    have hlast : Fin.last k ≠ r.castSucc := (Fin.castSucc_lt_last r).ne'
    by_cases hrc : r = c
    · subst hrc
      simp [hlast]
    · have hcast : c.castSucc ≠ r.castSucc := fun h => hrc (Fin.castSucc_injective k h).symm
      simp [hlast, hrc, hcast]
  have hmul : ∀ π₁ π₂ : Equiv.Perm (Fin (k + 1)),
      redMat (π₁ * π₂) = redMat π₁ * redMat π₂ := by
    intro π₁ π₂
    ext r c
    simp only [redMat, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
    let f : Fin (k + 1) → ℂ := fun j =>
      (if π₁ j = r.castSucc then 1 else 0) - (if π₁ (Fin.last k) = r.castSucc then 1 else 0)
    have hflast : f (Fin.last k) = 0 := sub_self _
    have hsum :
        (∑ s : Fin k, f s.castSucc *
          ((if π₂ c.castSucc = s.castSucc then 1 else 0) -
            (if π₂ (Fin.last k) = s.castSucc then 1 else 0))) =
        ∑ j : Fin (k + 1), f j *
          ((if π₂ c.castSucc = j then 1 else 0) - (if π₂ (Fin.last k) = j then 1 else 0)) := by
      rw [Fin.sum_univ_castSucc, hflast, zero_mul, add_zero]
    change _ = ∑ s : Fin k, f s.castSucc *
      ((if π₂ c.castSucc = s.castSucc then 1 else 0) -
        (if π₂ (Fin.last k) = s.castSucc then 1 else 0))
    rw [hsum]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    have hpick : ∀ x : Fin (k + 1),
        (∑ j : Fin (k + 1), f j * (if x = j then (1 : ℂ) else 0)) = f x := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hpick (π₂ c.castSucc), hpick (π₂ (Fin.last k))]
    dsimp [f]
    by_cases h1c : π₁ (π₂ c.castSucc) = r.castSucc <;>
      by_cases h2c : π₁ (π₂ (Fin.last k)) = r.castSucc <;>
      simp only [h1c, h2c, ↓reduceIte] <;> ring
  let ρ : W →* Matrix.GeneralLinearGroup (Fin k) ℂ :=
    { toFun := fun w =>
        { val := redMat (act w)
          inv := redMat (act w⁻¹)
          val_inv := by rw [← hmul, ← map_mul, mul_inv_cancel, map_one, h1]
          inv_val := by rw [← hmul, ← map_mul, inv_mul_cancel, map_one, h1] }
      map_one' := by
        ext r c
        simpa using congrFun (congrFun h1 r) c
      map_mul' := fun u v => by
        ext r c
        simpa [map_mul] using congrFun (congrFun (hmul (act u) (act v)) r) c }
  refine ⟨k, ρ, fun w => ?_⟩
  change Matrix.trace (redMat (act w)) = _
  simp only [Matrix.trace, Matrix.diag, redMat, Matrix.of_apply, Finset.sum_sub_distrib]
  have hsum_all :
      (∑ j : Fin (k + 1), (if act w j = j then (1 : ℂ) else 0)) =
      ((Finset.univ.filter fun j : Fin (k + 1) => act w j = j).card : ℂ) := by
    simp [Finset.sum_boole]
  have hsplit :
      (∑ j : Fin (k + 1), (if act w j = j then (1 : ℂ) else 0)) =
      (∑ r : Fin k, (if act w r.castSucc = r.castSucc then (1 : ℂ) else 0)) +
        (if act w (Fin.last k) = Fin.last k then (1 : ℂ) else 0) :=
    Fin.sum_univ_castSucc _
  have hlast_sum :
      (∑ r : Fin k, (if act w (Fin.last k) = r.castSucc then (1 : ℂ) else 0)) +
        (if act w (Fin.last k) = Fin.last k then (1 : ℂ) else 0) = 1 := by
    have h1 : (∑ j : Fin (k + 1), (if act w (Fin.last k) = j then (1 : ℂ) else 0)) = 1 := by
      rw [Finset.sum_eq_single (act w (Fin.last k))]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [Fin.sum_univ_castSucc] at h1
    exact h1
  linear_combination hsplit.symm + hsum_all - hlast_sum

end HonestCharacterAlgebra

section LowRankCases

private lemma rank_one_inverseZValue {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    (hr : M.eRank.toNat = 1) (D : IntervalData n)
    (hD : ValidIntervalData M (fixedFlats M π) D) :
    inverseZValue M (fixedFlats M π) D = Polynomial.X + 1 := by
  classical
  set L := fixedFlats M π
  have hL : ∀ F ∈ L, M.IsFlat (F : Set (Fin n)) := fun F hF => fixedFlats_isFlat M π hF
  have hA0 : botFlat M ∈ L := botFlat_mem_fixedFlats M hE π hπ
  have hB0 : (Finset.univ : GroundSubset n) ∈ L := topFlat_mem_fixedFlats M hE π
  have hne : botFlat M ≠ Finset.univ := by
    intro h
    have := relativeRank_bot_top M hE
    rw [h, relativeRank_self, hr] at this
    omega
  have hint : fixedInterval L (botFlat M) Finset.univ = {botFlat M, Finset.univ} := by
    ext C
    simp only [mem_fixedInterval_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hCL, hAC, hCB⟩
      by_cases h1 : C = botFlat M
      · exact Or.inl h1
      · by_cases h2 : C = Finset.univ
        · exact Or.inr h2
        · exfalso
          have hp1 := relativeRank_pos_of_ssubset_flat M hE (hL _ hA0) (hL C hCL)
            (Finset.ssubset_iff_subset_ne.mpr ⟨hAC, Ne.symm h1⟩)
          have hp2 := relativeRank_pos_of_ssubset_flat M hE (hL C hCL) (hL _ hB0)
            (Finset.ssubset_iff_subset_ne.mpr ⟨hCB, h2⟩)
          have hadd := relativeRank_add M hAC hCB
          rw [relativeRank_bot_top M hE, hr] at hadd
          omega
    · rintro (rfl | rfl)
      · exact ⟨hA0, Finset.Subset.rfl, Finset.subset_univ _⟩
      · exact ⟨hB0, Finset.subset_univ _, Finset.Subset.rfl⟩
  have hmob : D.mobius (botFlat M) Finset.univ = -1 := by
    have h1 := (hD (botFlat M) hA0 Finset.univ hB0 (Finset.subset_univ _)).1
    rw [hint, Finset.sum_pair hne, valid_mobius_self hD hA0, if_neg hne] at h1
    linear_combination h1
  have hkl : D.kl (botFlat M) Finset.univ = 1 := by
    ext k
    by_cases hk : k = 0
    · subst hk
      rw [valid_kl_coeff_zero hE hL hD hA0 hB0 (Finset.subset_univ _)]
      simp
    · rw [Polynomial.coeff_one, if_neg hk]
      have hrel : relativeRank M (botFlat M) Finset.univ = 1 := by
        rw [relativeRank_bot_top M hE, hr]
      exact (hD (botFlat M) hA0 Finset.univ hB0 (Finset.subset_univ _)).2.2.1 hne k (by omega)
  have hQ : D.signedInverseKL (botFlat M) Finset.univ = -1 := by
    have h1 := (hD (botFlat M) hA0 Finset.univ hB0 (Finset.subset_univ _)).2.2.2.2
    rw [hint, Finset.sum_pair hne, (hD _ hA0 _ hA0 Finset.Subset.rfl).2.1 rfl,
        hkl, valid_signedInvKL_self hD hB0, if_neg hne] at h1
    linear_combination h1
  unfold inverseZValue
  change (-1 : Polynomial ℂ) ^ relativeRank M (botFlat M) Finset.univ *
    ∑ C ∈ fixedInterval L (botFlat M) Finset.univ,
      D.signedInverseKL (botFlat M) C * Polynomial.X ^ relativeRank M C Finset.univ *
        Polynomial.C (D.mobius C Finset.univ) = Polynomial.X + 1
  rw [hint, Finset.sum_pair hne, valid_signedInvKL_self hD hA0, hQ, hmob,
      valid_mobius_self hD hB0, relativeRank_bot_top M hE, relativeRank_self, hr]
  simp
  ring

private lemma rank_two_inverseZValue {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    (hr : M.eRank.toNat = 2) (D : IntervalData n)
    (hD : ValidIntervalData M (fixedFlats M π) D) :
    let S := ((fixedInterval (fixedFlats M π) (botFlat M) Finset.univ).erase (botFlat M)).erase
      Finset.univ
    let f : ℂ := (S.card : ℂ)
    inverseZValue M (fixedFlats M π) D =
      Polynomial.C (f - 1) * Polynomial.X ^ 2 + Polynomial.C f * Polynomial.X +
        Polynomial.C (f - 1) := by
  classical
  set L := fixedFlats M π
  set S := ((fixedInterval L (botFlat M) Finset.univ).erase (botFlat M)).erase Finset.univ
  set f : ℂ := (S.card : ℂ)
  have hL : ∀ F ∈ L, M.IsFlat (F : Set (Fin n)) := fun F hF => fixedFlats_isFlat M π hF
  have hA0 : botFlat M ∈ L := botFlat_mem_fixedFlats M hE π hπ
  have hB0 : (Finset.univ : GroundSubset n) ∈ L := topFlat_mem_fixedFlats M hE π
  have hne : botFlat M ≠ Finset.univ := by
    intro h
    have := relativeRank_bot_top M hE
    rw [h, relativeRank_self, hr] at this
    omega
  have hS_rk : ∀ F ∈ S, relativeRank M (botFlat M) F = 1 ∧ relativeRank M F Finset.univ = 1 := by
    intro F hF
    have hFB : F ≠ Finset.univ := Finset.ne_of_mem_erase hF
    have hFA : F ≠ botFlat M := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hF)
    have hF' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF))
    have hp1 := relativeRank_pos_of_ssubset_flat M hE (hL _ hA0) (hL F hF'.1)
      (Finset.ssubset_iff_subset_ne.mpr ⟨hF'.2.1, hFA.symm⟩)
    have hp2 := relativeRank_pos_of_ssubset_flat M hE (hL F hF'.1) (hL _ hB0)
      (Finset.ssubset_iff_subset_ne.mpr ⟨hF'.2.2, hFB⟩)
    have hadd := relativeRank_add M hF'.2.1 hF'.2.2
    rw [relativeRank_bot_top M hE, hr] at hadd
    omega
  have hS_int_left : ∀ F ∈ S, fixedInterval L (botFlat M) F = {botFlat M, F} := by
    intro F hF
    have hFA : F ≠ botFlat M := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hF)
    have hF' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF))
    have hrk := (hS_rk F hF).1
    ext C
    simp only [mem_fixedInterval_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hCL, hAC, hCF⟩
      by_cases h1 : C = botFlat M
      · exact Or.inl h1
      · by_cases h2 : C = F
        · exact Or.inr h2
        · exfalso
          have hp1 := relativeRank_pos_of_ssubset_flat M hE (hL _ hA0) (hL C hCL)
            (Finset.ssubset_iff_subset_ne.mpr ⟨hAC, Ne.symm h1⟩)
          have hp2 := relativeRank_pos_of_ssubset_flat M hE (hL C hCL) (hL F hF'.1)
            (Finset.ssubset_iff_subset_ne.mpr ⟨hCF, h2⟩)
          have hadd := relativeRank_add M hAC hCF
          omega
    · rintro (rfl | rfl)
      · exact ⟨hA0, Finset.Subset.rfl, hF'.2.1⟩
      · exact ⟨hF'.1, hF'.2.1, Finset.Subset.rfl⟩
  have hS_int_right : ∀ F ∈ S, fixedInterval L F Finset.univ = {F, Finset.univ} := by
    intro F hF
    have hFB : F ≠ Finset.univ := Finset.ne_of_mem_erase hF
    have hF' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF))
    have hrk := (hS_rk F hF).2
    ext C
    simp only [mem_fixedInterval_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hCL, hFC, hCB⟩
      by_cases h1 : C = F
      · exact Or.inl h1
      · by_cases h2 : C = Finset.univ
        · exact Or.inr h2
        · exfalso
          have hp1 := relativeRank_pos_of_ssubset_flat M hE (hL F hF'.1) (hL C hCL)
            (Finset.ssubset_iff_subset_ne.mpr ⟨hFC, Ne.symm h1⟩)
          have hp2 := relativeRank_pos_of_ssubset_flat M hE (hL C hCL) (hL _ hB0)
            (Finset.ssubset_iff_subset_ne.mpr ⟨hCB, h2⟩)
          have hadd := relativeRank_add M hFC hCB
          omega
    · rintro (rfl | rfl)
      · exact ⟨hF'.1, Finset.Subset.rfl, Finset.subset_univ _⟩
      · exact ⟨hB0, Finset.subset_univ _, Finset.Subset.rfl⟩
  have hS_mob_left : ∀ F ∈ S, D.mobius (botFlat M) F = -1 := by
    intro F hF
    have hFA : F ≠ botFlat M := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hF)
    have hF' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF))
    have h1 := (hD (botFlat M) hA0 F hF'.1 hF'.2.1).1
    rw [hS_int_left F hF, Finset.sum_pair hFA.symm, valid_mobius_self hD hA0,
        if_neg hFA.symm] at h1
    linear_combination h1
  have hS_mob_right : ∀ F ∈ S, D.mobius F Finset.univ = -1 := by
    intro F hF
    have hFB : F ≠ Finset.univ := Finset.ne_of_mem_erase hF
    have hF' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF))
    have h1 := (hD F hF'.1 Finset.univ hB0 (Finset.subset_univ _)).1
    rw [hS_int_right F hF, Finset.sum_pair hFB, valid_mobius_self hD hF'.1, if_neg hFB] at h1
    linear_combination h1
  have hS_kl_left : ∀ F ∈ S, D.kl (botFlat M) F = 1 := by
    intro F hF
    have hFA : F ≠ botFlat M := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hF)
    have hF' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF))
    have hrk := (hS_rk F hF).1
    ext k
    by_cases hk : k = 0
    · subst hk
      rw [valid_kl_coeff_zero hE hL hD hA0 hF'.1 hF'.2.1]
      simp
    · rw [Polynomial.coeff_one, if_neg hk]
      exact (hD (botFlat M) hA0 F hF'.1 hF'.2.1).2.2.1 hFA.symm k (by omega)
  have hS_Q_left : ∀ F ∈ S, D.signedInverseKL (botFlat M) F = -1 := by
    intro F hF
    have hFA : F ≠ botFlat M := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hF)
    have hF' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF))
    have h1 := (hD (botFlat M) hA0 F hF'.1 hF'.2.1).2.2.2.2
    rw [hS_int_left F hF, Finset.sum_pair hFA.symm, (hD _ hA0 _ hA0 Finset.Subset.rfl).2.1 rfl,
        hS_kl_left F hF, valid_signedInvKL_self hD hF'.1, if_neg hFA.symm] at h1
    linear_combination h1
  have hsum_split : ∀ {β : Type} [AddCommMonoid β] (g : GroundSubset n → β),
      (∑ C ∈ fixedInterval L (botFlat M) Finset.univ, g C) =
        g (botFlat M) + g Finset.univ + ∑ F ∈ S, g F := by
    intro β _ g
    have hAmem : botFlat M ∈ fixedInterval L (botFlat M) Finset.univ :=
      mem_fixedInterval_iff.mpr ⟨hA0, Finset.Subset.rfl, Finset.subset_univ _⟩
    have hBmem : Finset.univ ∈ (fixedInterval L (botFlat M) Finset.univ).erase (botFlat M) :=
      Finset.mem_erase.mpr ⟨hne.symm, mem_fixedInterval_iff.mpr ⟨hB0, Finset.subset_univ _, Finset.Subset.rfl⟩⟩
    rw [← Finset.add_sum_erase _ _ hAmem, ← Finset.add_sum_erase _ _ hBmem]
    simp only [S, add_assoc]
  have hmob_top : D.mobius (botFlat M) Finset.univ = f - 1 := by
    have h1 := (hD (botFlat M) hA0 Finset.univ hB0 (Finset.subset_univ _)).1
    rw [if_neg hne, hsum_split (fun C => D.mobius (botFlat M) C), valid_mobius_self hD hA0] at h1
    have hSsum : (∑ F ∈ S, D.mobius (botFlat M) F) = -f := by
      rw [Finset.sum_congr rfl hS_mob_left, Finset.sum_const, nsmul_eq_mul]
      simp [f]
    rw [hSsum] at h1
    linear_combination h1
  have hQ_top : D.signedInverseKL (botFlat M) Finset.univ = Polynomial.C (f - 1) := by
    have hdegQ : ∀ i, 1 ≤ i → (D.signedInverseKL (botFlat M) Finset.univ).coeff i = 0 := by
      have h1 := (hD (botFlat M) hA0 Finset.univ hB0 (Finset.subset_univ _)).2.2.2.2
      rw [if_neg hne, hsum_split (fun C => D.kl (botFlat M) C * D.signedInverseKL C Finset.univ),
          (hD _ hA0 _ hA0 (Finset.Subset.rfl)).2.1 rfl, one_mul,
          valid_signedInvKL_self hD hB0, mul_one] at h1
      have hkl_top : D.kl (botFlat M) Finset.univ = 1 := by
        ext k
        by_cases hk : k = 0
        · subst hk
          rw [valid_kl_coeff_zero hE hL hD hA0 hB0 (Finset.subset_univ _)]
          simp
        · rw [Polynomial.coeff_one, if_neg hk]
          have hrel : relativeRank M (botFlat M) Finset.univ = 2 := by
            rw [relativeRank_bot_top M hE, hr]
          exact (hD (botFlat M) hA0 Finset.univ hB0 (Finset.subset_univ _)).2.2.1 hne k (by omega)
      have hS_Q_right : ∀ F ∈ S, D.signedInverseKL F Finset.univ = -1 := by
        intro F hF
        have hFB : F ≠ Finset.univ := Finset.ne_of_mem_erase hF
        have hF' := mem_fixedInterval_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF))
        have hrk := (hS_rk F hF).2
        have hklF : D.kl F Finset.univ = 1 := by
          ext k
          by_cases hk : k = 0
          · subst hk
            rw [valid_kl_coeff_zero hE hL hD hF'.1 hB0 (Finset.subset_univ _)]
            simp
          · rw [Polynomial.coeff_one, if_neg hk]
            exact (hD F hF'.1 Finset.univ hB0 (Finset.subset_univ _)).2.2.1 hFB k (by omega)
        have h2 := (hD F hF'.1 Finset.univ hB0 (Finset.subset_univ _)).2.2.2.2
        rw [hS_int_right F hF, Finset.sum_pair hFB, (hD F hF'.1 F hF'.1 Finset.Subset.rfl).2.1 rfl,
            hklF, valid_signedInvKL_self hD hB0, if_neg hFB] at h2
        linear_combination h2
      have hSsum : (∑ F ∈ S, D.kl (botFlat M) F * D.signedInverseKL F Finset.univ) =
          Polynomial.C (-f) := by
        have hterm : ∀ F ∈ S, D.kl (botFlat M) F * D.signedInverseKL F Finset.univ = -1 := by
          intro F hF
          rw [hS_kl_left F hF, hS_Q_right F hF, one_mul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        simp [f]
      rw [hkl_top, hSsum] at h1
      have hQeq : D.signedInverseKL (botFlat M) Finset.univ = Polynomial.C (f - 1) := by
        rw [map_sub, map_one]
        rw [map_neg] at h1
        linear_combination h1
      intro i hi
      rw [hQeq, Polynomial.coeff_C, if_neg (by omega)]
    ext k
    by_cases hk : k = 0
    · subst hk
      rw [valid_signedInvKL_coeff_zero hE hL hD (botFlat M) hA0 Finset.univ hB0 (Finset.subset_univ _),
          hmob_top]
      simp
    · rw [hdegQ k (by omega), Polynomial.coeff_C, if_neg hk]
  unfold inverseZValue
  change (-1 : Polynomial ℂ) ^ relativeRank M (botFlat M) Finset.univ *
    ∑ C ∈ fixedInterval L (botFlat M) Finset.univ,
      D.signedInverseKL (botFlat M) C * Polynomial.X ^ relativeRank M C Finset.univ *
        Polynomial.C (D.mobius C Finset.univ) = _
  rw [hsum_split (fun C => D.signedInverseKL (botFlat M) C *
        Polynomial.X ^ relativeRank M C Finset.univ * Polynomial.C (D.mobius C Finset.univ)),
      valid_signedInvKL_self hD hA0, hQ_top, hmob_top,
      valid_mobius_self hD hB0, relativeRank_bot_top M hE, relativeRank_self, hr]
  have hSsum :
      (∑ F ∈ S, D.signedInverseKL (botFlat M) F * Polynomial.X ^ relativeRank M F Finset.univ *
        Polynomial.C (D.mobius F Finset.univ)) = Polynomial.C f * Polynomial.X := by
    have hterm : ∀ F ∈ S,
        D.signedInverseKL (botFlat M) F * Polynomial.X ^ relativeRank M F Finset.univ *
          Polynomial.C (D.mobius F Finset.univ) = Polynomial.X := by
      intro F hF
      rw [hS_Q_left F hF, (hS_rk F hF).2, hS_mob_right F hF]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    simp [f]
  rw [hSsum]
  simp [f]
  ring

private lemma rank_two_exists_atom {n : ℕ} (M : Matroid (Fin n))
    (hr : M.eRank.toNat = 2) :
    ∃ F : GroundSubset n,
      M.IsFlat (F : Set (Fin n)) ∧ (M.eRk (F : Set (Fin n))).toNat = 1 := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  have heRank_ne : M.eRank ≠ ⊤ := by
    rw [← M.eRk_ground]
    exact eRk_ne_top M M.E
  have hBcard : B.encard = 2 := by
    rw [hB.encard_eq_eRank, ← ENat.natCast_toNat heRank_ne, hr]
    rfl
  have hBne : B.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.encard_empty] at hBcard
    norm_num at hBcard
  obtain ⟨x, hx⟩ := hBne
  let F : GroundSubset n := Finset.univ.filter fun y => y ∈ M.closure {x}
  have hFcoe : (F : Set (Fin n)) = M.closure {x} := by
    ext y
    simp [F]
  refine ⟨F, ?_, ?_⟩
  · rw [hFcoe]
    exact M.isFlat_closure {x}
  · rw [hFcoe, M.eRk_closure_eq]
    have hind : M.Indep ({x} : Set (Fin n)) := hB.indep.subset (Set.singleton_subset_iff.mpr hx)
    rw [hind.eRk_eq_encard, Set.encard_singleton]
    rfl

private lemma rank_two_fixed_atoms_card {W : Type} [Group W] [Fintype W] {n : ℕ}
    (M : Matroid (Fin n)) (hE : M.E = Set.univ) (hr : M.eRank.toNat = 2)
    (σ : W →* Equiv.Perm (Fin n))
    (hσ : ∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) :
    ∃ (k : ℕ) (act : W →* Equiv.Perm (Fin (k + 1))),
      ∀ w : W,
        (((fixedInterval (fixedFlats M (σ w)) (botFlat M) Finset.univ).erase (botFlat M)).erase
          Finset.univ).card =
        (Finset.univ.filter fun j : Fin (k + 1) => act w j = j).card := by
  classical
  let Atoms : Finset (GroundSubset n) := Finset.univ.powerset.filter fun F =>
    M.IsFlat (F : Set (Fin n)) ∧ (M.eRk (F : Set (Fin n))).toNat = 1
  have hAne : Atoms.Nonempty := by
    obtain ⟨F, hF1, hF2⟩ := rank_two_exists_atom M hr
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hF1, hF2⟩⟩
  have hcardpos : 0 < Atoms.card := Finset.Nonempty.card_pos hAne
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hcardpos.ne'
  let e : {F // F ∈ Atoms} ≃ Fin (k + 1) :=
    (Fintype.equivFinOfCardEq (by simp [hk]))
  have hact_mem : ∀ (w : W) (F : GroundSubset n), F ∈ Atoms → F.image (σ w) ∈ Atoms := by
    intro w F hF
    rw [Finset.mem_filter] at hF ⊢
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
    · rw [Finset.coe_image]
      exact (isFlat_perm_image_iff M hE (σ w) (hσ w) (F : Set (Fin n))).mpr hF.2.1
    · rw [Finset.coe_image, eRk_perm_image M hE (σ w) (hσ w) (F : Set (Fin n))]
      exact hF.2.2
  let permAtoms : W → Equiv.Perm {F // F ∈ Atoms} := fun w =>
    { toFun := fun F => ⟨F.1.image (σ w), hact_mem w F.1 F.2⟩
      invFun := fun F => ⟨F.1.image (σ w⁻¹), hact_mem w⁻¹ F.1 F.2⟩
      left_inv := fun F => by
        apply Subtype.ext
        dsimp only
        rw [Finset.image_image]
        have : (σ w⁻¹ ∘ σ w) = id := by
          funext x
          change (σ w⁻¹ * σ w) x = x
          rw [← map_mul, inv_mul_cancel, map_one]
          rfl
        rw [this, Finset.image_id]
      right_inv := fun F => by
        apply Subtype.ext
        dsimp only
        rw [Finset.image_image]
        have : (σ w ∘ σ w⁻¹) = id := by
          funext x
          change (σ w * σ w⁻¹) x = x
          rw [← map_mul, mul_inv_cancel, map_one]
          rfl
        rw [this, Finset.image_id] }
  let act : W →* Equiv.Perm (Fin (k + 1)) :=
    { toFun := fun w => e.symm.trans ((permAtoms w).trans e)
      map_one' := by
        apply Equiv.ext
        intro j
        simp only [Equiv.trans_apply, Equiv.Perm.coe_one, id_eq]
        have h1 : permAtoms 1 (e.symm j) = e.symm j := by
          apply Subtype.ext
          simp [permAtoms]
        rw [h1, Equiv.apply_symm_apply]
      map_mul' := fun u v => by
        apply Equiv.ext
        intro j
        simp only [Equiv.trans_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
        apply congrArg e
        apply Subtype.ext
        simp only [permAtoms, Equiv.coe_fn_mk, Finset.image_image, map_mul]
        rfl }
  refine ⟨k, act, fun w => ?_⟩
  have hS_eq :
      ((fixedInterval (fixedFlats M (σ w)) (botFlat M) Finset.univ).erase (botFlat M)).erase
        Finset.univ =
      Atoms.filter fun F => F.image (σ w) = F := by
    ext F
    simp only [Finset.mem_erase, mem_fixedInterval_iff, Finset.mem_filter, fixedFlats,
      Finset.mem_powerset, Atoms]
    constructor
    · rintro ⟨hFB, hFA, ⟨⟨hFsub, hFflat, hFimg⟩, hAF, hFBsub⟩⟩
      refine ⟨⟨hFsub, hFflat, ?_⟩, hFimg⟩
      have hA0flat : M.IsFlat (botFlat M : Set (Fin n)) := by
        rw [coe_botFlat]
        exact M.isFlat_closure ∅
      have hB0flat : M.IsFlat ((Finset.univ : GroundSubset n) : Set (Fin n)) := by
        rw [Finset.coe_univ, ← hE]
        exact M.ground_isFlat
      have hp1 := relativeRank_pos_of_ssubset_flat M hE hA0flat hFflat
        (Finset.ssubset_iff_subset_ne.mpr ⟨hAF, hFA.symm⟩)
      have hp2 := relativeRank_pos_of_ssubset_flat M hE hFflat hB0flat
        (Finset.ssubset_iff_subset_ne.mpr ⟨hFBsub, hFB⟩)
      have hadd := relativeRank_add M hAF hFBsub
      rw [relativeRank_bot_top M hE, hr] at hadd
      have hrel1 : relativeRank M (botFlat M) F = (M.eRk (F : Set (Fin n))).toNat := by
        unfold relativeRank
        rw [eRk_botFlat]
        omega
      omega
    · rintro ⟨⟨hFsub, hFflat, hFrk⟩, hFimg⟩
      have hFB : F ≠ Finset.univ := by
        intro h
        rw [h, eRk_topFlat M hE, hr] at hFrk
        omega
      have hFA : F ≠ botFlat M := by
        intro h
        rw [h, eRk_botFlat] at hFrk
        omega
      exact ⟨hFB, hFA, ⟨⟨hFsub, hFflat, hFimg⟩, botFlat_subset_of_isFlat M hFflat, hFsub⟩⟩
  rw [hS_eq]
  refine Finset.card_bij (fun F hF => e ⟨F, (Finset.mem_filter.mp hF).1⟩) ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_filter] at hF ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [act, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply, Equiv.symm_apply_apply]
    congr 1
    apply Subtype.ext
    exact hF.2
  · intro F₁ hF₁ F₂ hF₂ heq
    have := e.injective heq
    exact congrArg Subtype.val this
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨(e.symm j).1, Finset.mem_filter.mpr ⟨(e.symm j).2, ?_⟩, by simp⟩
    have hfix := hj.2
    simp only [act, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply] at hfix
    have hfix' : permAtoms w (e.symm j) = e.symm j := by
      apply e.injective
      simpa using hfix
    exact congrArg Subtype.val hfix'

private lemma low_rank_main {W : Type} [Group W] [Fintype W] {n : ℕ}
    (M : Matroid (Fin n)) (hE : M.E = Set.univ) (hr : M.eRank.toNat ≤ 2)
    (σ : W →* Equiv.Perm (Fin n))
    (hσ : ∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I))
    (D : W → IntervalData n)
    (hD : ∀ w : W, ValidIntervalData M (fixedFlats M (σ w)) (D w)) :
    let C := fun (i : ℕ) (w : W) => (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i
    (∃ m : ℕ, m ≤ M.eRank.toNat ∧
      (∀ i : ℕ, i < m → IsHonestCharacter (fun w => C (i + 1) w - C i w)) ∧
      ∀ i : ℕ, m ≤ i → i < M.eRank.toNat →
        IsHonestCharacter (fun w => C i w - C (i + 1) w)) ∧
    ∀ (i j k : ℕ), 1 ≤ k → k ≤ i → i ≤ j → j < M.eRank.toNat →
      IsHonestCharacter (fun w => C i w * C j w - C (i - k) w * C (j + k) w) := by
  dsimp only
  interval_cases hrk : M.eRank.toNat
  · refine ⟨⟨0, le_rfl, fun i hi => (Nat.not_lt_zero i hi).elim,
      fun i _ hi => (Nat.not_lt_zero i hi).elim⟩,
      fun i j k _ _ _ hj => (Nat.not_lt_zero j hj).elim⟩
  · have hC : ∀ i w, (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i =
        (Polynomial.X + (1 : Polynomial ℂ)).coeff i := by
      intro i w
      rw [rank_one_inverseZValue M hE (σ w) (hσ w) hrk (D w) (hD w)]
    refine ⟨⟨0, Nat.zero_le 1, fun i hi => (Nat.not_lt_zero i hi).elim, ?_⟩, ?_⟩
    · intro i _ hi
      have hi0 : i = 0 := by omega
      subst hi0
      have hfun : (fun w =>
          (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 0 -
            (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 1) = fun _ => (0 : ℂ) := by
        ext w
        rw [hC 0 w, hC 1 w]
        simp [Polynomial.coeff_one]
      rw [hfun]
      exact isHonestCharacter_zero
    · intro i j k hk hki hij hj
      omega
  · obtain ⟨k₀, act, hcard⟩ := rank_two_fixed_atoms_card M hE hrk σ hσ
    let f : W → ℂ := fun w => ((Finset.univ.filter fun j : Fin (k₀ + 1) => act w j = j).card : ℂ)
    have hpoly : ∀ w : W,
        inverseZValue M (fixedFlats M (σ w)) (D w) =
        Polynomial.C (f w - 1) * Polynomial.X ^ 2 + Polynomial.C (f w) * Polynomial.X +
          Polynomial.C (f w - 1) := by
      intro w
      have h := rank_two_inverseZValue M hE (σ w) (hσ w) hrk (D w) (hD w)
      dsimp only at h
      rw [hcard w] at h
      exact h
    have hC0 : ∀ w : W, (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 0 = f w - 1 := by
      intro w
      rw [hpoly w, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    have hC1 : ∀ w : W, (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 1 = f w := by
      intro w
      rw [hpoly w, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    have hC2 : ∀ w : W, (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 2 = f w - 1 := by
      intro w
      rw [hpoly w, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    refine ⟨⟨1, by omega, ?_, ?_⟩, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have hfun : (fun w =>
          (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 1 -
            (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 0) = fun _ => (1 : ℂ) := by
        ext w
        rw [hC1 w, hC0 w]
        ring
      rw [hfun]
      exact isHonestCharacter_one
    · intro i hi1 hi2
      have hi : i = 1 := by omega
      subst hi
      have hfun : (fun w =>
          (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 1 -
            (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 2) = fun _ => (1 : ℂ) := by
        ext w
        rw [hC1 w, hC2 w]
        ring
      rw [hfun]
      exact isHonestCharacter_one
    · intro i j k hk hki hij hj
      have hk1 : k = 1 := by omega
      have hi1 : i = 1 := by omega
      have hj1 : j = 1 := by omega
      subst hk1 hi1 hj1
      have hfun : (fun w =>
          (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 1 *
            (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 1 -
          (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 0 *
            (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 2) =
          fun w => f w + (f w - 1) := by
        ext w
        rw [hC0 w, hC1 w, hC2 w]
        ring
      rw [hfun]
      exact isHonestCharacter_add (isHonestCharacter_perm act) (isHonestCharacter_perm_sub_one act)

end LowRankCases

def H1 : Prop :=
  ∀ (W : Type) [Group W] [Fintype W] (n : ℕ) (M : Matroid (Fin n)),
    M.E = Set.univ → 3 ≤ M.eRank.toNat →
    ∀ σ : W →* Equiv.Perm (Fin n),
    (∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) →
    ∀ μ : W → GroundSubset n → GroundSubset n → ℂ,
    (∀ w A B, A ∈ fixedFlats M (σ w) → B ∈ fixedFlats M (σ w) → A ⊆ B →
      (∑ C ∈ fixedInterval (fixedFlats M (σ w)) A B, μ w A C) = if A = B then 1 else 0) →
    ∀ A : GroundSubset n, (A : Set (Fin n)) = M.closure ∅ →
      IsHonestCharacter (fun w => (-1 : ℂ) ^ M.eRank.toNat * μ w A Finset.univ)

def H2 : Prop :=
  ∀ (W : Type) [Group W] [Fintype W] (n : ℕ) (M : Matroid (Fin n)),
    M.E = Set.univ → 3 ≤ M.eRank.toNat →
    ∀ σ : W →* Equiv.Perm (Fin n),
    (∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) →
    ∀ D : W → IntervalData n,
    (∀ w : W, ValidIntervalData M (fixedFlats M (σ w)) (D w)) →
    let C := fun (i : ℕ) (w : W) => (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i
    ∀ i : ℕ, i < M.eRank.toNat / 2 →
      IsHonestCharacter (fun w => C (i + 1) w - C i w)

def H3 : Prop :=
  ∀ (W : Type) [Group W] [Fintype W] (n : ℕ) (M : Matroid (Fin n)),
    M.E = Set.univ → 3 ≤ M.eRank.toNat →
    ∀ σ : W →* Equiv.Perm (Fin n),
    (∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) →
    ∀ D : W → IntervalData n,
    (∀ w : W, ValidIntervalData M (fixedFlats M (σ w)) (D w)) →
    let C := fun (i : ℕ) (w : W) => (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i
    ∀ (i j k : ℕ), 1 ≤ k → k ≤ i → i ≤ j →
      j + k ≤ M.eRank.toNat → i + j ≤ M.eRank.toNat →
      IsHonestCharacter (fun w => C i w * C j w - C (i - k) w * C (j + k) w)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2601_17314_c2.main := by
  intro hH1 hH2 hH3 W _ _ n M hE σ hσ
  have hex : ∀ w : W, ∃ D : IntervalData n, ValidIntervalData M (fixedFlats M (σ w)) D := by
    intro w
    exact exists_validIntervalData M hE (fixedFlats M (σ w))
      (fun F hF => fixedFlats_isFlat M (σ w) hF)
  choose D hD using hex
  refine ⟨D, hD, ?_⟩
  by_cases hlow : M.eRank.toNat ≤ 2
  · exact low_rank_main M hE hlow σ hσ D hD
  · have hge3 : 3 ≤ M.eRank.toNat := by omega
    set r := M.eRank.toNat with hr_def
    set C : ℕ → W → ℂ := fun i w => (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i
    have hsymm : ∀ i w, i ≤ r → C (r - i) w = C i w := fun i w hi =>
      inverseZValue_coeff_symm M hE (σ w) (hσ w) (D w) (hD w) hi
    have hgt : ∀ k w, r < k → C k w = 0 := fun k w hk =>
      inverseZValue_coeff_gt_zero M hE (σ w) (hσ w) (D w) (hD w) hk
    have hinc : ∀ i : ℕ, i < r / 2 → IsHonestCharacter (fun w => C (i + 1) w - C i w) :=
      hH2 W n M hE hge3 σ hσ D hD
    have hC0 : IsHonestCharacter (C 0) := by
      have h1 := hH1 W n M hE hge3 σ hσ (fun w => (D w).mobius)
        (fun w A B hA hB hAB => (hD w A hA B hB hAB).1)
        (botFlat M) (coe_botFlat M)
      have hfun : C 0 = fun w =>
          (-1 : ℂ) ^ r * (D w).mobius (botFlat M) Finset.univ := by
        ext w
        exact inverseZValue_coeff_zero M hE (σ w) (hσ w) (D w) (hD w)
      rw [hfun]
      exact h1
    have hChonest_half : ∀ i : ℕ, i ≤ r / 2 → IsHonestCharacter (C i) := by
      intro i
      induction i with
      | zero =>
        intro _
        exact hC0
      | succ i ih =>
        intro hi
        have hprev : IsHonestCharacter (C i) := ih (by omega)
        have hdiff : IsHonestCharacter (fun w => C (i + 1) w - C i w) := hinc i (by omega)
        have hsum := isHonestCharacter_add hprev hdiff
        have hfun : (fun w => C i w + (C (i + 1) w - C i w)) = C (i + 1) := by
          ext w
          ring
        rw [hfun] at hsum
        exact hsum
    have hChonest : ∀ i : ℕ, i ≤ r → IsHonestCharacter (C i) := by
      intro i hi
      by_cases hle : i ≤ r / 2
      · exact hChonest_half i hle
      · have hsym := hChonest_half (r - i) (by omega)
        have hfun : C (r - i) = C i := by
          ext w
          exact hsymm i w hi
        rw [hfun] at hsym
        exact hsym
    constructor
    · refine ⟨r / 2, Nat.div_le_self r 2, hinc, ?_⟩
      intro i hi1 hi2
      by_cases hmid : r - 1 - i = i
      · have hfun : (fun w => C i w - C (i + 1) w) = fun _ => (0 : ℂ) := by
          ext w
          have heq : r - i = i + 1 := by omega
          have := hsymm i w (by omega)
          rw [heq] at this
          linear_combination -this
        rw [hfun]
        exact isHonestCharacter_zero
      · set j := r - 1 - i
        have hj : j < r / 2 := by omega
        have hfun : (fun w => C i w - C (i + 1) w) = fun w => C (j + 1) w - C j w := by
          ext w
          have h1 := hsymm (j + 1) w (by omega)
          have h2 := hsymm j w (by omega)
          have heq1 : r - (j + 1) = i := by omega
          have heq2 : r - j = i + 1 := by omega
          rw [heq1] at h1
          rw [heq2] at h2
          rw [h1, h2]
        rw [hfun]
        exact hinc j hj
    · intro i j k hk hki hij hj
      by_cases hjk : r < j + k
      · have hfun : (fun w => C i w * C j w - C (i - k) w * C (j + k) w) =
            fun w => C i w * C j w := by
          ext w
          rw [hgt (j + k) w hjk, mul_zero, sub_zero]
        rw [hfun]
        exact isHonestCharacter_mul (hChonest i (by omega)) (hChonest j (by omega))
      · by_cases hijr : i + j ≤ r
        · exact hH3 W n M hE hge3 σ hσ D hD i j k hk hki hij (by omega) hijr
        · set i' := r - j
          set j' := r - i
          have h3 := hH3 W n M hE hge3 σ hσ D hD i' j' k hk (by omega) (by omega)
            (by omega) (by omega)
          have hfun : (fun w => C i' w * C j' w - C (i' - k) w * C (j' + k) w) =
              fun w => C i w * C j w - C (i - k) w * C (j + k) w := by
            ext w
            have ha := hsymm j w (by omega)
            have hb := hsymm i w (by omega)
            have hc := hsymm (j + k) w (by omega)
            have hd := hsymm (i - k) w (by omega)
            have hsub1 : i' - k = r - (j + k) := by omega
            have hsub2 : j' + k = r - (i - k) := by omega
            rw [hsub1, hsub2, ha, hb, hc, hd]
            ring
          rw [hfun] at h3
          exact h3

end OMA.R_arxiv_2601_17314_c2_R1
