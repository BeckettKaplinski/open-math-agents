import OMAStatements.S_mo_208147_c2

open OMA.S_mo_208147_c2

namespace OMA.P_mo_208147_c2

open scoped BigOperators
open Matrix Equiv

/-! ### Part 0: Helper Lemmas for `minorGcd` (isolating `DecidableEq`) -/

private lemma minorGcd_dvd_det {k m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) :
    minorGcd k A ∣ (A.submatrix r c).det.natAbs := by
  have h : minorGcd k A ∣
      (letI : DecidableEq (Fin k) := Classical.decEq (Fin k); (A.submatrix r c).det.natAbs) := by
    unfold minorGcd
    rcases Finset.gcd_dvd (s := (Finset.univ : Finset ((Fin k ↪o Fin m) × (Fin k ↪o Fin n))))
        (f := fun p => letI := Classical.propDecidable; (A.submatrix p.1 p.2).det.natAbs)
        (Finset.mem_univ (r, c)) with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    simpa [Subsingleton.elim (α := DecidableEq (Fin k)) _ _] using hq
  have heq : (letI : DecidableEq (Fin k) := Classical.decEq (Fin k); (A.submatrix r c).det) =
      (A.submatrix r c).det := by
    exact congrArg (fun d => @Matrix.det (Fin k) d _ ℤ _ (A.submatrix r c)) (Subsingleton.elim _ _)
  rwa [heq] at h

private lemma dvd_minorGcd {k m n : ℕ} (g : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (h : ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n), g ∣ (A.submatrix r c).det.natAbs) :
    g ∣ minorGcd k A := by
  unfold minorGcd
  refine Finset.dvd_gcd fun p _ => ?_
  rcases h p.1 p.2 with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [← hq]
  exact congrArg (fun d => (@Matrix.det (Fin k) d _ ℤ _ (A.submatrix p.1 p.2)).natAbs)
    (Subsingleton.elim _ _)

/-! ### Part 1: Elementary Unimodular Matrices and Invariance of `minorGcd` -/

private def elemSwap {k : ℕ} (i j : Fin k) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun r c => if Equiv.swap i j r = c then 1 else 0

private def elemNeg {k : ℕ} (i : Fin k) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.diagonal fun r => if r = i then -1 else 1

private def elemAdd {k : ℕ} (i j : Fin k) (q : ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.transvection i j q

private inductive IsElemMat {k : ℕ} : Matrix (Fin k) (Fin k) ℤ → Prop
  | one : IsElemMat 1
  | swap (i j : Fin k) : IsElemMat (elemSwap i j)
  | neg (i : Fin k) : IsElemMat (elemNeg i)
  | add (i j : Fin k) (hij : i ≠ j) (q : ℤ) : IsElemMat (elemAdd i j q)
  | mul {M₁ M₂ : Matrix (Fin k) (Fin k) ℤ} : IsElemMat M₁ → IsElemMat M₂ → IsElemMat (M₁ * M₂)

private lemma elemSwap_mul_apply {k m : ℕ} (i j : Fin k) (A : Matrix (Fin k) (Fin m) ℤ)
    (r : Fin k) (c : Fin m) :
    (elemSwap i j * A) r c = A (Equiv.swap i j r) c := by
  simp [elemSwap, Matrix.mul_apply]

private lemma elemNeg_mul_apply {k m : ℕ} (i : Fin k) (A : Matrix (Fin k) (Fin m) ℤ)
    (r : Fin k) (c : Fin m) :
    (elemNeg i * A) r c = if r = i then -A r c else A r c := by
  simp [elemNeg, Matrix.diagonal_mul]

private lemma elemAdd_mul_apply {k m : ℕ} (i j : Fin k) (hij : i ≠ j) (q : ℤ)
    (A : Matrix (Fin k) (Fin m) ℤ) (r : Fin k) (c : Fin m) :
    (elemAdd i j q * A) r c = if r = i then A i c + q * A j c else A r c := by
  simp only [elemAdd, Matrix.transvection, Matrix.mul_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ x : Fin k, (if r = x then (1 : ℤ) else 0) * A x c = A r c := by simp
  rw [h1]
  split_ifs with h
  · subst h
    have h2 : ∑ x : Fin k, (if r = r ∧ j = x then q else 0) * A x c = q * A j c := by simp
    rw [h2]
  · have hne : i ≠ r := Ne.symm h
    have h2 : ∑ x : Fin k, (if i = r ∧ j = x then q else 0) * A x c = 0 := by simp [hne]
    rw [h2, add_zero]

private lemma elemSwap_self_inv {k : ℕ} (i j : Fin k) :
    elemSwap i j * elemSwap i j = 1 := by
  ext r c
  rw [elemSwap_mul_apply]
  simp [elemSwap, Matrix.one_apply]

private lemma elemNeg_self_inv {k : ℕ} (i : Fin k) :
    elemNeg i * elemNeg i = 1 := by
  ext r c
  rw [elemNeg_mul_apply]
  simp [elemNeg, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma elemAdd_mul_neg {k : ℕ} (i j : Fin k) (hij : i ≠ j) (q : ℤ) :
    elemAdd i j q * elemAdd i j (-q) = 1 := by
  ext r c
  rw [elemAdd_mul_apply i j hij q]
  have h1 := elemAdd_mul_apply i j hij (-q) (1 : Matrix (Fin k) (Fin k) ℤ)
  simp only [Matrix.mul_one] at h1
  rw [h1 i c, h1 j c, h1 r c]
  by_cases h : r = i
  · subst h; simp [hij.symm]
  · simp [h]

private lemma elemSwap_transpose {k : ℕ} (i j : Fin k) :
    (elemSwap i j)ᵀ = elemSwap i j := by
  ext r c
  simp only [Matrix.transpose_apply, elemSwap, Matrix.of_apply]
  by_cases h : Equiv.swap i j r = c
  · have h' : Equiv.swap i j c = r := by rw [← h, Equiv.swap_apply_self]
    simp [h, h']
  · have h' : Equiv.swap i j c ≠ r := fun hc => h (by rw [← hc, Equiv.swap_apply_self])
    simp [h, h']

private lemma isElemMat_transpose {k : ℕ} {M : Matrix (Fin k) (Fin k) ℤ} (hM : IsElemMat M) :
    IsElemMat Mᵀ := by
  induction hM with
  | one => simpa using IsElemMat.one
  | swap i j => rw [elemSwap_transpose]; exact IsElemMat.swap i j
  | neg i =>
    have : (elemNeg i)ᵀ = elemNeg i := Matrix.diagonal_transpose _
    rw [this]; exact IsElemMat.neg i
  | add i j hij q =>
    have : (elemAdd i j q)ᵀ = elemAdd j i q := by
      ext r c
      simp [elemAdd, Matrix.transvection, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.single_apply, and_comm, eq_comm]
    rw [this]; exact IsElemMat.add j i hij.symm q
  | mul _ _ ih1 ih2 =>
    rw [Matrix.transpose_mul]; exact IsElemMat.mul ih2 ih1

private lemma isElemMat_unimodular {k : ℕ} {M : Matrix (Fin k) (Fin k) ℤ} (hM : IsElemMat M) :
    (M.det = 1 ∨ M.det = -1) ∧ ∃ Minv, IsElemMat Minv ∧ M * Minv = 1 ∧ Minv * M = 1 := by
  induction hM with
  | one => exact ⟨Or.inl Matrix.det_one, 1, IsElemMat.one, mul_one _, mul_one _⟩
  | swap i j =>
    refine ⟨?_, elemSwap i j, IsElemMat.swap i j, elemSwap_self_inv i j, elemSwap_self_inv i j⟩
    have heq : elemSwap i j = (1 : Matrix (Fin k) (Fin k) ℤ).submatrix (Equiv.swap i j) id := by
      ext r c; simp [elemSwap, Matrix.one_apply]
    rw [heq, Matrix.det_permute (Equiv.swap i j) 1, Matrix.det_one, mul_one]
    by_cases h : i = j
    · subst h; left; simp
    · right; simp [Equiv.Perm.sign_swap h]
  | neg i =>
    refine ⟨Or.inr ?_, elemNeg i, IsElemMat.neg i, elemNeg_self_inv i, elemNeg_self_inv i⟩
    simp [elemNeg, Matrix.det_diagonal]
  | add i j hij q =>
    refine ⟨Or.inl (Matrix.det_transvection_of_ne i j hij q), elemAdd i j (-q),
      IsElemMat.add i j hij (-q), elemAdd_mul_neg i j hij q, ?_⟩
    simpa using elemAdd_mul_neg i j hij (-q)
  | @mul M₁ M₂ _ _ ih1 ih2 =>
    rcases ih1 with ⟨hd1, M1i, hM1i, h1r, h1l⟩
    rcases ih2 with ⟨hd2, M2i, hM2i, h2r, h2l⟩
    refine ⟨?_, M2i * M1i, IsElemMat.mul hM2i hM1i, ?_, ?_⟩
    · rw [Matrix.det_mul]
      rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> simp [h1, h2]
    · calc (M₁ * M₂) * (M2i * M1i) = M₁ * (M₂ * M2i) * M1i := by simp only [Matrix.mul_assoc]
        _ = M₁ * M1i := by rw [h2r, Matrix.mul_one]
        _ = 1 := h1r
    · calc (M2i * M1i) * (M₁ * M₂) = M2i * (M1i * M₁) * M₂ := by simp only [Matrix.mul_assoc]
        _ = M2i * M₂ := by rw [h1l, Matrix.mul_one]
        _ = 1 := h2l

private lemma isElemMat_inv_of {k : ℕ} {M : Matrix (Fin k) (Fin k) ℤ} (hM : IsElemMat M) :
    ∃ Minv, IsElemMat Minv ∧ Minv * M = 1 := by
  rcases (isElemMat_unimodular hM).2 with ⟨Minv, h1, _, h3⟩
  exact ⟨Minv, h1, h3⟩

private lemma exists_orderEmb_of_injective {k m : ℕ} (f : Fin k → Fin m)
    (hf : Function.Injective f) :
    ∃ (r : Fin k ↪o Fin m) (σ : Equiv.Perm (Fin k)), ∀ t, f t = r (σ t) := by
  let S : Finset (Fin m) := Finset.univ.image f
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let r : Fin k ↪o Fin m := S.orderEmbOfFin hcard
  have hmem : ∀ t : Fin k, f t ∈ Set.range r := fun t => by
    have : f t ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ t)
    simpa [r, Finset.range_orderEmbOfFin] using this
  let g : Fin k → Fin k := fun t => Classical.choose (hmem t)
  have hg : ∀ t, r (g t) = f t := fun t => Classical.choose_spec (hmem t)
  have hginj : Function.Injective g := fun a b hab => hf (by rw [← hg a, ← hg b, hab])
  have hgbij : Function.Bijective g := Finite.injective_iff_bijective.mp hginj
  refine ⟨r, Equiv.ofBijective g hgbij, fun t => (hg t).symm⟩

private lemma minorGcd_dvd_det_of_inj {k m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (f : Fin k → Fin m) (hf : Function.Injective f) (c : Fin k ↪o Fin n) :
    minorGcd k A ∣ (A.submatrix f c).det.natAbs := by
  rcases exists_orderEmb_of_injective f hf with ⟨r, σ, hσ⟩
  have heq : A.submatrix f c = (A.submatrix r c).submatrix σ id := by
    ext t s; simp [hσ t]
  rw [heq, Matrix.det_permute σ (A.submatrix r c)]
  have hsig : ((Equiv.Perm.sign σ : ℤˣ) * (A.submatrix r c).det).natAbs =
      (A.submatrix r c).det.natAbs := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simpa [h] using minorGcd_dvd_det A r c

private lemma minorGcd_dvd_elemSwap_mul {k m n : ℕ} (i j : Fin m)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    minorGcd k A ∣ minorGcd k (elemSwap i j * A) := by
  refine dvd_minorGcd _ _ fun r c => ?_
  have heq : (elemSwap i j * A).submatrix r c =
      A.submatrix (Equiv.swap i j ∘ r) c := by
    ext t s; simp [elemSwap_mul_apply]
  rw [heq]
  exact minorGcd_dvd_det_of_inj A (Equiv.swap i j ∘ r)
    ((Equiv.swap i j).injective.comp r.injective) c

private lemma minorGcd_dvd_elemNeg_mul {k m n : ℕ} (i : Fin m)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    minorGcd k A ∣ minorGcd k (elemNeg i * A) := by
  refine dvd_minorGcd _ _ fun r c => ?_
  by_cases hi : i ∈ Set.range r
  · rcases hi with ⟨t₀, ht₀⟩
    have heq : (elemNeg i * A).submatrix r c =
        (A.submatrix r c).updateRow t₀ ((-1 : ℤ) • (fun s => A (r t₀) (c s))) := by
      ext t s
      simp only [Matrix.submatrix_apply, elemNeg_mul_apply, Matrix.updateRow_apply,
        Pi.smul_apply, smul_eq_mul, neg_one_mul]
      by_cases ht : t = t₀
      · subst ht; simp [ht₀]
      · have hne : r t ≠ i := fun h => ht (r.injective (h.trans ht₀.symm))
        simp [ht, hne]
    rw [heq, Matrix.det_updateRow_smul]
    have hupd : (A.submatrix r c).updateRow t₀ (fun s => A (r t₀) (c s)) = A.submatrix r c := by
      ext t s; simp only [Matrix.updateRow_apply, Matrix.submatrix_apply]; split_ifs with ht <;> [subst ht; rfl]; rfl
    rw [hupd]
    simp only [neg_one_mul, Int.natAbs_neg]
    exact minorGcd_dvd_det A r c
  · have heq : (elemNeg i * A).submatrix r c = A.submatrix r c := by
      ext t s
      simp only [Matrix.submatrix_apply, elemNeg_mul_apply]
      have hne : r t ≠ i := fun h => hi ⟨t, h⟩
      simp [hne]
    rw [heq]
    exact minorGcd_dvd_det A r c

private lemma minorGcd_dvd_elemAdd_mul {k m n : ℕ} (i j : Fin m) (hij : i ≠ j) (q : ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    minorGcd k A ∣ minorGcd k (elemAdd i j q * A) := by
  refine dvd_minorGcd _ _ fun r c => ?_
  by_cases hi : i ∈ Set.range r
  · rcases hi with ⟨t₀, ht₀⟩
    let row₀ : Fin k → ℤ := fun s => A (r t₀) (c s)
    let rowJ : Fin k → ℤ := fun s => A j (c s)
    have hupd : (elemAdd i j q * A).submatrix r c =
        (A.submatrix r c).updateRow t₀ (row₀ + q • rowJ) := by
      ext t s
      simp only [Matrix.submatrix_apply, elemAdd_mul_apply i j hij q, Matrix.updateRow_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, row₀, rowJ]
      by_cases ht : t = t₀
      · subst ht; simp [ht₀]
      · have hne : r t ≠ i := fun h => ht (r.injective (h.trans ht₀.symm))
        simp [ht, hne]
    rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    have hsame : (A.submatrix r c).updateRow t₀ row₀ = A.submatrix r c := by
      ext t s; simp only [Matrix.updateRow_apply, Matrix.submatrix_apply, row₀]
      split_ifs with ht <;> [subst ht; rfl]; rfl
    rw [hsame]
    have h1 : (minorGcd k A : ℤ) ∣ (A.submatrix r c).det :=
      Int.natCast_dvd.mpr (minorGcd_dvd_det A r c)
    have h2 : (minorGcd k A : ℤ) ∣ ((A.submatrix r c).updateRow t₀ rowJ).det := by
      by_cases hj : j ∈ Set.range r
      · rcases hj with ⟨t₁, ht₁⟩
        have hne : t₀ ≠ t₁ := fun h => hij (by rw [← ht₀, h, ht₁])
        have hzero : ((A.submatrix r c).updateRow t₀ rowJ).det = 0 := by
          refine Matrix.det_zero_of_row_eq hne ?_
          ext s; simp [Matrix.updateRow_apply, rowJ, hne.symm, ht₁]
        rw [hzero]; exact dvd_zero _
      · let f : Fin k → Fin m := Function.update r t₀ j
        have hfinj : Function.Injective f := by
          intro a b hab
          by_cases ha : a = t₀ <;> by_cases hb : b = t₀
          · exact ha.trans hb.symm
          · exfalso
            simp only [f, Function.update_of_ne hb, ha, Function.update_self] at hab
            exact hj ⟨b, hab.symm⟩
          · exfalso
            simp only [f, Function.update_of_ne ha, hb, Function.update_self] at hab
            exact hj ⟨a, hab⟩
          · simp only [f, Function.update_of_ne ha, Function.update_of_ne hb] at hab
            exact r.injective hab
        have hmat : (A.submatrix r c).updateRow t₀ rowJ = A.submatrix f c := by
          ext t s
          simp only [Matrix.updateRow_apply, Matrix.submatrix_apply, rowJ, f, Function.update_apply]
          split_ifs <;> rfl
        rw [hmat]
        exact Int.natCast_dvd.mpr (minorGcd_dvd_det_of_inj A f hfinj c)
    exact Int.natCast_dvd.mp
      (dvd_add h1 (by simpa [smul_eq_mul] using dvd_mul_of_dvd_right h2 q))
  · have heq : (elemAdd i j q * A).submatrix r c = A.submatrix r c := by
      ext t s
      simp only [Matrix.submatrix_apply, elemAdd_mul_apply i j hij q]
      have hne : r t ≠ i := fun h => hi ⟨t, h⟩
      simp [hne]
    rw [heq]
    exact minorGcd_dvd_det A r c

private lemma minorGcd_dvd_elem_mul {k m n : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    (hM : IsElemMat M) :
    ∀ A : Matrix (Fin m) (Fin n) ℤ, minorGcd k A ∣ minorGcd k (M * A) := by
  induction hM with
  | one => intro A; rw [Matrix.one_mul]
  | swap i j => intro A; exact minorGcd_dvd_elemSwap_mul i j A
  | neg i => intro A; exact minorGcd_dvd_elemNeg_mul i A
  | add i j hij q => intro A; exact minorGcd_dvd_elemAdd_mul i j hij q A
  | mul _ _ ih1 ih2 =>
    intro A; rw [Matrix.mul_assoc]; exact (ih2 A).trans (ih1 _)

private lemma minorGcd_elem_mul {k m n : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    (hM : IsElemMat M) (A : Matrix (Fin m) (Fin n) ℤ) :
    minorGcd k (M * A) = minorGcd k A := by
  rcases isElemMat_inv_of hM with ⟨Minv, hMinv, hinv⟩
  apply Nat.dvd_antisymm
  · have h := minorGcd_dvd_elem_mul (k := k) hMinv (M * A)
    rwa [← Matrix.mul_assoc, hinv, Matrix.one_mul] at h
  · exact minorGcd_dvd_elem_mul hM A

private lemma minorGcd_transpose {k m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    minorGcd k Aᵀ = minorGcd k A := by
  apply Nat.dvd_antisymm
  · refine dvd_minorGcd _ _ fun r c => ?_
    have : (A.submatrix r c).det = (Aᵀ.submatrix c r).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [this]; exact minorGcd_dvd_det Aᵀ c r
  · refine dvd_minorGcd _ _ fun r c => ?_
    have : (Aᵀ.submatrix r c).det = (A.submatrix c r).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [this]; exact minorGcd_dvd_det A c r

private lemma minorGcd_mul_elem {k m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {T : Matrix (Fin n) (Fin n) ℤ} (hT : IsElemMat T) :
    minorGcd k (A * T) = minorGcd k A := by
  rw [← minorGcd_transpose (A * T), Matrix.transpose_mul,
    minorGcd_elem_mul (isElemMat_transpose hT), minorGcd_transpose]

/-! ### Part 2: Lifting Elementary Matrices and `augment` Compatibility -/

private def liftRowMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

private def liftColMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if j.val < n then 0 else 1

private lemma liftRowMat_one {m : ℕ} : liftRowMat (1 : Matrix (Fin m) (Fin m) ℤ) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [liftRowMat, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private lemma liftRowMat_mul {m : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin m) ℤ) :
    liftRowMat (M₁ * M₂) = liftRowMat M₁ * liftRowMat M₂ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [liftRowMat, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma isElemMat_liftRowMat {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} (hM : IsElemMat M) :
    IsElemMat (liftRowMat M) := by
  induction hM with
  | one => rw [liftRowMat_one]; exact IsElemMat.one
  | swap i j =>
    have : liftRowMat (elemSwap i j) = elemSwap i.succ j.succ := by
      ext r c
      cases r using Fin.cases with
      | zero =>
        cases c using Fin.cases with
        | zero =>
          simp [liftRowMat, elemSwap,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
        | succ c' =>
          simp [liftRowMat, elemSwap,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm,
            (Fin.succ_ne_zero _).symm]
      | succ r' =>
        cases c using Fin.cases with
        | zero =>
          simp only [liftRowMat, elemSwap, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
          have hne : Equiv.swap i.succ j.succ r'.succ ≠ 0 := by
            by_cases h1 : r' = i
            · subst h1; simp [Equiv.swap_apply_left, Fin.succ_ne_zero]
            · by_cases h2 : r' = j
              · subst h2; simp [Equiv.swap_apply_right, Fin.succ_ne_zero]
              · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_inj.not.mpr h1) (Fin.succ_inj.not.mpr h2)]
                exact Fin.succ_ne_zero _
          simp [hne]
        | succ c' =>
          simp only [liftRowMat, elemSwap, Matrix.of_apply, Fin.cases_succ]
          by_cases h1 : r' = i
          · subst h1; simp [Equiv.swap_apply_left]
          · by_cases h2 : r' = j
            · subst h2; simp [Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne (Fin.succ_inj.not.mpr h1) (Fin.succ_inj.not.mpr h2)]
              simp
    rw [this]; exact IsElemMat.swap i.succ j.succ
  | neg i =>
    have : liftRowMat (elemNeg i) = elemNeg i.succ := by
      ext r c
      cases r using Fin.cases <;> cases c using Fin.cases <;>
        simp [liftRowMat, elemNeg, Matrix.diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    rw [this]; exact IsElemMat.neg i.succ
  | add i j hij q =>
    have : liftRowMat (elemAdd i j q) = elemAdd i.succ j.succ q := by
      ext r c
      cases r using Fin.cases <;> cases c using Fin.cases <;>
        simp [liftRowMat, elemAdd, Matrix.transvection, Matrix.one_apply, Matrix.single_apply,
          Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    rw [this]; exact IsElemMat.add i.succ j.succ (Fin.succ_inj.not.mpr hij) q
  | mul _ _ ih1 ih2 => rw [liftRowMat_mul]; exact IsElemMat.mul ih1 ih2

private lemma liftColMat_one {n : ℕ} : liftColMat (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  ext i j
  simp only [liftColMat, Matrix.one_apply]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp [hi, hj, Fin.ext_iff]
  · have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp [hi, hj, hne]
  · have heq : i = j := Fin.ext (by omega)
    simp [hj, heq]

private lemma liftColMat_mul {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℤ) :
    liftColMat (M₁ * M₂) = liftColMat M₁ * liftColMat M₂ := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [liftColMat, Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false,
    dite_false]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [hi, hj, dite_true, ↓reduceIte, mul_zero, add_zero, Matrix.mul_apply]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

private lemma isElemMat_liftColMat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsElemMat M) :
    IsElemMat (liftColMat M) := by
  induction hM with
  | one => rw [liftColMat_one]; exact IsElemMat.one
  | swap i j =>
    have : liftColMat (elemSwap i j) = elemSwap i.castSucc j.castSucc := by
      ext r c
      cases r using Fin.lastCases with
      | last =>
        cases c using Fin.lastCases with
        | last =>
          simp only [liftColMat, elemSwap, Matrix.of_apply, Fin.val_last, lt_self_iff_false,
            dite_false]
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm]
          simp
        | cast c' =>
          simp only [liftColMat, elemSwap, Matrix.of_apply, Fin.val_last, Fin.val_castSucc,
            lt_self_iff_false, dite_false, Fin.is_lt, ↓reduceIte]
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm]
          simp [(Fin.castSucc_ne_last c').symm]
      | cast r' =>
        cases c using Fin.lastCases with
        | last =>
          simp only [liftColMat, elemSwap, Matrix.of_apply, Fin.val_castSucc, Fin.val_last,
            Fin.is_lt, dite_true, lt_self_iff_false, dite_false]
          have hne : Equiv.swap i.castSucc j.castSucc r'.castSucc ≠ Fin.last n := by
            by_cases h1 : r' = i
            · subst h1; simp [Equiv.swap_apply_left, Fin.castSucc_ne_last]
            · by_cases h2 : r' = j
              · subst h2; simp [Equiv.swap_apply_right, Fin.castSucc_ne_last]
              · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.not.mpr h1)
                  (Fin.castSucc_inj.not.mpr h2)]
                exact Fin.castSucc_ne_last r'
          simp [hne]
        | cast c' =>
          simp only [liftColMat, elemSwap, Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, dite_true]
          by_cases h1 : r' = i
          · subst h1; simp [Equiv.swap_apply_left]
          · by_cases h2 : r' = j
            · subst h2; simp [Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.not.mpr h1)
                  (Fin.castSucc_inj.not.mpr h2)]
              simp
    rw [this]; exact IsElemMat.swap i.castSucc j.castSucc
  | neg i =>
    have : liftColMat (elemNeg i) = elemNeg i.castSucc := by
      ext r c
      cases r using Fin.lastCases <;> cases c using Fin.lastCases <;>
        simp [liftColMat, elemNeg, Matrix.diagonal_apply, Fin.castSucc_ne_last,
          (Fin.castSucc_ne_last _).symm]
    rw [this]; exact IsElemMat.neg i.castSucc
  | add i j hij q =>
    have : liftColMat (elemAdd i j q) = elemAdd i.castSucc j.castSucc q := by
      ext r c
      cases r using Fin.lastCases <;> cases c using Fin.lastCases <;>
        simp [liftColMat, elemAdd, Matrix.transvection, Matrix.one_apply, Matrix.single_apply,
          Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
    rw [this]; exact IsElemMat.add i.castSucc j.castSucc (Fin.castSucc_inj.not.mpr hij) q
  | mul _ _ ih1 ih2 => rw [liftColMat_mul]; exact IsElemMat.mul ih1 ih2

private lemma augment_mul_left {m n : ℕ} (S : Matrix (Fin m) (Fin m) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    augment (S * A) (S.mulVec b) = S * augment A b := by
  ext i j
  simp only [augment, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  split_ifs <;> rfl

private lemma augment_mul_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (T : Matrix (Fin n) (Fin n) ℤ) (b : Fin m → ℤ) :
    augment (A * T) b = augment A b * liftColMat T := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [augment, liftColMat, Fin.val_castSucc, Fin.is_lt, dite_true,
    Fin.val_last, lt_self_iff_false, dite_false]
  by_cases hj : j.val < n
  · simp only [hj, dite_true, ↓reduceIte, mul_zero, add_zero, Matrix.mul_apply]
  · simp [hj]

/-! ### Part 3: Existence of Smith Normal Form via Elementary Matrices -/

private def IsSNF {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) (d : Fin (min m n) → ℕ) : Prop :=
  (∀ i j, i ≤ j → d i ∣ d j) ∧
  (∀ (i : Fin m) (j : Fin n),
    D i j = if h : i.val = j.val then (d ⟨i.val, by omega⟩ : ℤ) else 0)

private lemma exists_min_nonzero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hA : A ≠ 0) :
    ∃ (i₀ : Fin m) (j₀ : Fin n), A i₀ j₀ ≠ 0 := by
  by_contra h
  push Not at h
  apply hA; ext i j; exact h i j

private lemma clear_col_zero {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (hdiv : ∀ i : Fin (m + 1), i ≠ 0 → A 0 0 ∣ A i 0) :
    ∃ S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, IsElemMat S ∧
      (∀ c : Fin (n + 1), (S * A) 0 c = A 0 c) ∧
      (∀ i : Fin (m + 1), i ≠ 0 → (S * A) i 0 = 0) := by
  have hstep : ∀ k : ℕ, k ≤ m →
      ∃ S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, IsElemMat S ∧
        (∀ c, (S * A) 0 c = A 0 c) ∧
        (∀ i : Fin (m + 1), i.val > k → ∀ c, (S * A) i c = A i c) ∧
        (∀ i : Fin (m + 1), 0 < i.val → i.val ≤ k → (S * A) i 0 = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨1, IsElemMat.one, fun _ => by simp, fun _ _ _ => by simp, fun i h1 h2 => by omega⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨S, hS, h0, hgt, hle⟩
      let ik : Fin (m + 1) := ⟨k + 1, by omega⟩
      have hik0 : ik ≠ 0 := by intro h; have := congrArg Fin.val h; simp [ik] at this
      have hdvd : A 0 0 ∣ A ik 0 := hdiv ik hik0
      let q : ℤ := -(A ik 0 / A 0 0)
      let E := elemAdd ik 0 q
      refine ⟨E * S, IsElemMat.mul (IsElemMat.add ik 0 hik0 q) hS, ?_, ?_, ?_⟩
      · intro c; rw [Matrix.mul_assoc, elemAdd_mul_apply ik 0 hik0 q]; simp [hik0.symm, h0 c]
      · intro i hi c
        rw [Matrix.mul_assoc, elemAdd_mul_apply ik 0 hik0 q]
        have hne : i ≠ ik := by intro h; subst h; simp [ik] at hi
        simp [hne, hgt i (by omega) c]
      · intro i h1 h2
        rw [Matrix.mul_assoc, elemAdd_mul_apply ik 0 hik0 q]
        by_cases h : i = ik
        · subst h
          rw [if_pos rfl, hgt ik (by simp [ik]) 0, h0 0]
          rcases hdvd with ⟨t, ht⟩
          by_cases hA0 : A 0 0 = 0
          · simp [hA0, ht]
          · simp only [q, ht, Int.mul_ediv_cancel_left _ hA0]; ring
        · have hlt : i.val ≤ k := by
            have : i.val ≠ k + 1 := fun hv => h (Fin.ext hv)
            omega
          simp [h, hle i h1 hlt]
  rcases hstep m le_rfl with ⟨S, hS, h0, _, hle⟩
  exact ⟨S, hS, h0, fun i hi => hle i (Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))) (by omega)⟩

private lemma clear_row_zero {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (hdiv : ∀ j : Fin (n + 1), j ≠ 0 → A 0 0 ∣ A 0 j)
    (hcol : ∀ i : Fin (m + 1), i ≠ 0 → A i 0 = 0) :
    ∃ T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsElemMat T ∧
      (∀ i : Fin (m + 1), i ≠ 0 → (A * T) i 0 = 0) ∧
      (∀ j : Fin (n + 1), j ≠ 0 → (A * T) 0 j = 0) ∧
      (A * T) 0 0 = A 0 0 := by
  have hdivT : ∀ j : Fin (n + 1), j ≠ 0 → Aᵀ 0 0 ∣ Aᵀ j 0 := hdiv
  rcases clear_col_zero Aᵀ hdivT with ⟨S, hS, h0, hc⟩
  refine ⟨Sᵀ, isElemMat_transpose hS, ?_, ?_, ?_⟩
  · intro i hi
    have hmul : (A * Sᵀ) i 0 = (S * Aᵀ) 0 i := by
      have := congrFun (congrFun (Matrix.transpose_mul S Aᵀ) i) 0
      simpa using this.symm
    rw [hmul, h0 i]; exact hcol i hi
  · intro j hj
    have hmul : (A * Sᵀ) 0 j = (S * Aᵀ) j 0 := by
      have := congrFun (congrFun (Matrix.transpose_mul S Aᵀ) 0) j
      simpa using this.symm
    rw [hmul]; exact hc j hj
  · have hmul : (A * Sᵀ) 0 0 = (S * Aᵀ) 0 0 := by
      have := congrFun (congrFun (Matrix.transpose_mul S Aᵀ) 0) 0
      simpa using this.symm
    rw [hmul, h0 0]; rfl

private lemma reduce_pivot {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (hpos : 0 < A 0 0) :
    ∃ (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
      IsElemMat S ∧ IsElemMat T ∧
      0 < (S * A * T) 0 0 ∧
      (∀ i : Fin (m + 1), i ≠ 0 → (S * A * T) i 0 = 0) ∧
      (∀ j : Fin (n + 1), j ≠ 0 → (S * A * T) 0 j = 0) ∧
      (∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (S * A * T) 0 0 ∣ (S * A * T) i j) := by
  have hmain : ∀ k : ℕ, ∀ A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ,
      0 < A 0 0 → (A 0 0).natAbs = k →
      ∃ (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
        IsElemMat S ∧ IsElemMat T ∧
        0 < (S * A * T) 0 0 ∧
        (∀ i : Fin (m + 1), i ≠ 0 → (S * A * T) i 0 = 0) ∧
        (∀ j : Fin (n + 1), j ≠ 0 → (S * A * T) 0 j = 0) ∧
        (∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (S * A * T) 0 0 ∣ (S * A * T) i j) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hpos hk
      by_cases hc : ∃ i : Fin (m + 1), i ≠ 0 ∧ ¬ (A 0 0 ∣ A i 0)
      · rcases hc with ⟨i, hi, hnd⟩
        let q : ℤ := -(A i 0 / A 0 0)
        let E1 := elemAdd i 0 q
        let E2 := elemSwap 0 i
        let A' := E2 * E1 * A
        have hrem_eq : A' 0 0 = A i 0 % A 0 0 := by
          simp only [A', E2, Matrix.mul_assoc, elemSwap_mul_apply, Equiv.swap_apply_left,
            E1, elemAdd_mul_apply i 0 hi q, ↓reduceIte, q, Int.emod_def]
          ring
        have hrem_pos : 0 < A' 0 0 := by
          rw [hrem_eq]
          have hge := Int.emod_nonneg (A i 0) (ne_of_gt hpos)
          have hne : A i 0 % A 0 0 ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
          omega
        have hrem_lt : (A' 0 0).natAbs < k := by
          rw [← hk, hrem_eq]
          have hlt := Int.emod_lt_of_pos (A i 0) hpos
          have hge := Int.emod_nonneg (A i 0) (ne_of_gt hpos)
          omega
        have hE : IsElemMat (E2 * E1) :=
          IsElemMat.mul (IsElemMat.swap 0 i) (IsElemMat.add i 0 hi q)
        rcases ih _ hrem_lt A' hrem_pos rfl with ⟨S, T, hS, hT, hp, hc0, hr0, hdall⟩
        refine ⟨S * (E2 * E1), T, IsElemMat.mul hS hE, hT, ?_, ?_, ?_, ?_⟩
        · simpa [A', Matrix.mul_assoc] using hp
        · simpa [A', Matrix.mul_assoc] using hc0
        · simpa [A', Matrix.mul_assoc] using hr0
        · simpa [A', Matrix.mul_assoc] using hdall
      · push Not at hc
        by_cases hr : ∃ j : Fin (n + 1), j ≠ 0 ∧ ¬ (A 0 0 ∣ A 0 j)
        · rcases hr with ⟨j, hj, hnd⟩
          let q : ℤ := -(A 0 j / A 0 0)
          let F1 := (elemAdd j 0 q)ᵀ
          let F2 := (elemSwap 0 j)ᵀ
          let A' := A * (F1 * F2)
          have hF : IsElemMat (F1 * F2) :=
            IsElemMat.mul (isElemMat_transpose (IsElemMat.add j 0 hj q))
              (isElemMat_transpose (IsElemMat.swap 0 j))
          have hrem_eq : A' 0 0 = A 0 j % A 0 0 := by
            have ht := congrFun (congrFun (Matrix.transpose_mul A (F1 * F2)) 0) 0
            simp only [Matrix.transpose_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
              F1, F2, ← Matrix.mul_assoc] at ht
            have hA' : A' 0 0 = (A * (elemAdd j 0 q)ᵀ * (elemSwap 0 j)ᵀ) 0 0 := by
              simp only [A', F1, F2, Matrix.mul_assoc]
            rw [hA', ht, Matrix.mul_assoc, elemSwap_mul_apply, Equiv.swap_apply_left,
              elemAdd_mul_apply j 0 hj q, if_pos rfl]
            simp only [Matrix.transpose_apply, q, Int.emod_def]
            ring
          have hrem_pos : 0 < A' 0 0 := by
            rw [hrem_eq]
            have hge := Int.emod_nonneg (A 0 j) (ne_of_gt hpos)
            have hne : A 0 j % A 0 0 ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
            omega
          have hrem_lt : (A' 0 0).natAbs < k := by
            rw [← hk, hrem_eq]
            have hlt := Int.emod_lt_of_pos (A 0 j) hpos
            have hge := Int.emod_nonneg (A 0 j) (ne_of_gt hpos)
            omega
          rcases ih _ hrem_lt A' hrem_pos rfl with ⟨S, T, hS, hT, hp, hc0, hr0, hdall⟩
          refine ⟨S, (F1 * F2) * T, hS, IsElemMat.mul hF hT, ?_, ?_, ?_, ?_⟩
          · simpa [A', Matrix.mul_assoc] using hp
          · simpa [A', Matrix.mul_assoc] using hc0
          · simpa [A', Matrix.mul_assoc] using hr0
          · simpa [A', Matrix.mul_assoc] using hdall
        · push Not at hr
          rcases clear_col_zero A hc with ⟨S1, hS1, h01, hc1⟩
          have hdiv1 : ∀ j : Fin (n + 1), j ≠ 0 → (S1 * A) 0 0 ∣ (S1 * A) 0 j := by
            intro j hj; rw [h01 0, h01 j]; exact hr j hj
          rcases clear_row_zero (S1 * A) hdiv1 hc1 with ⟨T1, hT1, hc2, hr2, h00⟩
          let B := S1 * A * T1
          have hB00 : B 0 0 = A 0 0 := by rw [show B = S1 * A * T1 from rfl, h00, h01 0]
          by_cases hall : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), B 0 0 ∣ B i j
          · exact ⟨S1, T1, hS1, hT1, by change 0 < B 0 0; rw [hB00]; exact hpos, hc2, hr2, hall⟩
          · push Not at hall
            rcases hall with ⟨i, j, hnd⟩
            have hi : i ≠ 0 := by
              intro h; subst h
              by_cases hj : j = 0
              · subst hj; exact hnd (dvd_refl _)
              · exact hnd (by change B 0 0 ∣ (S1 * A * T1) 0 j; rw [hr2 j hj]; exact dvd_zero _)
            have hj : j ≠ 0 := by
              intro h; subst h
              exact hnd (by change B 0 0 ∣ (S1 * A * T1) i 0; rw [hc2 i hi]; exact dvd_zero _)
            let E := elemAdd 0 i 1
            let B' := E * B
            have hB'00 : B' 0 0 = B 0 0 := by
              change (elemAdd 0 i 1 * B) 0 0 = B 0 0
              rw [elemAdd_mul_apply 0 i hi.symm 1, if_pos rfl]
              have hci : B i 0 = 0 := hc2 i hi
              rw [hci, mul_zero, add_zero]
            have hB'0j : B' 0 j = B i j := by
              change (elemAdd 0 i 1 * B) 0 j = B i j
              rw [elemAdd_mul_apply 0 i hi.symm 1, if_pos rfl]
              have hrj : B 0 j = 0 := hr2 j hj
              rw [hrj, zero_add, one_mul]
            let q : ℤ := -(B' 0 j / B' 0 0)
            let F1 := (elemAdd j 0 q)ᵀ
            let F2 := (elemSwap 0 j)ᵀ
            let B'' := B' * (F1 * F2)
            have hB'pos : 0 < B' 0 0 := by rw [hB'00, hB00]; exact hpos
            have hrem_eq : B'' 0 0 = B' 0 j % B' 0 0 := by
              have ht := congrFun (congrFun (Matrix.transpose_mul B' (F1 * F2)) 0) 0
              simp only [Matrix.transpose_apply, Matrix.transpose_mul,
                Matrix.transpose_transpose, F1, F2, ← Matrix.mul_assoc] at ht
              have hB'' : B'' 0 0 = (B' * (elemAdd j 0 q)ᵀ * (elemSwap 0 j)ᵀ) 0 0 := by
                simp only [B'', F1, F2, Matrix.mul_assoc]
              rw [hB'', ht, Matrix.mul_assoc, elemSwap_mul_apply, Equiv.swap_apply_left,
                elemAdd_mul_apply j 0 hj q, if_pos rfl]
              simp only [Matrix.transpose_apply, q, Int.emod_def]
              ring
            have hrem_pos : 0 < B'' 0 0 := by
              rw [hrem_eq]
              have hge := Int.emod_nonneg (B' 0 j) (ne_of_gt hB'pos)
              have hne : B' 0 j % B' 0 0 ≠ 0 := fun h => by
                apply hnd; rw [← hB'00, ← hB'0j]; exact Int.dvd_of_emod_eq_zero h
              omega
            have hrem_lt : (B'' 0 0).natAbs < k := by
              rw [← hk, ← hB00, ← hB'00, hrem_eq]
              have hlt := Int.emod_lt_of_pos (B' 0 j) hB'pos
              have hge := Int.emod_nonneg (B' 0 j) (ne_of_gt hB'pos)
              omega
            have hF : IsElemMat (F1 * F2) :=
              IsElemMat.mul (isElemMat_transpose (IsElemMat.add j 0 hj q))
                (isElemMat_transpose (IsElemMat.swap 0 j))
            rcases ih _ hrem_lt B'' hrem_pos rfl with ⟨S2, T2, hS2, hT2, hp, hcf, hrf, hdf⟩
            refine ⟨S2 * E * S1, T1 * (F1 * F2) * T2,
              IsElemMat.mul (IsElemMat.mul hS2 (IsElemMat.add 0 i hi.symm 1)) hS1,
              IsElemMat.mul (IsElemMat.mul hT1 hF) hT2, ?_, ?_, ?_, ?_⟩
            · simpa [B'', B', B, Matrix.mul_assoc] using hp
            · simpa [B'', B', B, Matrix.mul_assoc] using hcf
            · simpa [B'', B', B, Matrix.mul_assoc] using hrf
            · simpa [B'', B', B, Matrix.mul_assoc] using hdf
  exact hmain (A 0 0).natAbs A hpos rfl

private lemma liftRowMat_mul_apply_zero_zero {m n : ℕ}
    (S : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (T : Matrix (Fin n) (Fin n) ℤ) :
    (liftRowMat S * B * liftRowMat T) 0 0 = B 0 0 := by
  simp [Matrix.mul_apply, liftRowMat, Fin.sum_univ_succ]

private lemma liftRowMat_mul_apply_zero_succ {m n : ℕ}
    (S : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (T : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    (liftRowMat S * B * liftRowMat T) 0 j.succ = ∑ t : Fin n, B 0 t.succ * T t j := by
  simp [Matrix.mul_apply, liftRowMat, Fin.sum_univ_succ]

private lemma liftRowMat_mul_apply_succ_zero {m n : ℕ}
    (S : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (T : Matrix (Fin n) (Fin n) ℤ) (i : Fin m) :
    (liftRowMat S * B * liftRowMat T) i.succ 0 = ∑ t : Fin m, S i t * B t.succ 0 := by
  simp [Matrix.mul_apply, liftRowMat, Fin.sum_univ_succ]

private lemma liftRowMat_mul_apply_succ_succ {m n : ℕ}
    (S : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (T : Matrix (Fin n) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    (liftRowMat S * B * liftRowMat T) i.succ j.succ =
      ∑ t : Fin n, (∑ s : Fin m, S i s * B s.succ t.succ) * T t j := by
  simp [Matrix.mul_apply, liftRowMat, Fin.sum_univ_succ]

private lemma exists_snf_elem : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
    ∃ (S : Matrix (Fin m) (Fin m) ℤ) (T : Matrix (Fin n) (Fin n) ℤ)
      (d : Fin (min m n) → ℕ),
      IsElemMat S ∧ IsElemMat T ∧ IsSNF (S * A * T) d := by
  intro m
  induction m with
  | zero =>
    intro n A
    refine ⟨1, 1, fun i => absurd i.isLt (by omega), IsElemMat.one, IsElemMat.one, ?_, ?_⟩
    · intro i; exact absurd i.isLt (by omega)
    · intro i; exact Fin.elim0 i
  | succ m ih =>
    intro n A
    cases n with
    | zero =>
      refine ⟨1, 1, fun i => absurd i.isLt (by omega), IsElemMat.one, IsElemMat.one, ?_, ?_⟩
      · intro i; exact absurd i.isLt (by omega)
      · intro _ j; exact Fin.elim0 j
    | succ n =>
      by_cases hA : A = 0
      · subst hA
        refine ⟨1, 1, fun _ => 0, IsElemMat.one, IsElemMat.one,
          fun _ _ _ => dvd_refl 0, fun i j => by simp⟩
      · rcases exists_min_nonzero A hA with ⟨i₀, j₀, hne⟩
        let E_r := elemSwap 0 i₀
        let E_c := elemSwap 0 j₀
        let A1 := E_r * A * E_c
        have hA1_00 : A1 0 0 = A i₀ j₀ := by
          have h0 : (A * elemSwap 0 j₀) i₀ 0 = (elemSwap 0 j₀ * Aᵀ) 0 i₀ := by
            have := congrFun (congrFun (Matrix.transpose_mul A (elemSwap 0 j₀)) 0) i₀
            simpa [elemSwap_transpose] using this
          calc A1 0 0 = (elemSwap 0 i₀ * (A * elemSwap 0 j₀)) 0 0 := by
                simp only [A1, E_r, E_c, Matrix.mul_assoc]
            _ = (A * elemSwap 0 j₀) i₀ 0 := by rw [elemSwap_mul_apply, Equiv.swap_apply_left]
            _ = (elemSwap 0 j₀ * Aᵀ) 0 i₀ := h0
            _ = Aᵀ j₀ i₀ := by rw [elemSwap_mul_apply, Equiv.swap_apply_left]
            _ = A i₀ j₀ := rfl
        let En : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := if A1 0 0 < 0 then elemNeg 0 else 1
        have hEn : IsElemMat En := by
          dsimp [En]; split_ifs
          · exact IsElemMat.neg 0
          · exact IsElemMat.one
        let A2 := En * A1
        have hA2_pos : 0 < A2 0 0 := by
          dsimp [A2, En]; split_ifs with hlt
          · rw [elemNeg_mul_apply, if_pos rfl]; omega
          · rw [Matrix.one_mul]; have : A1 0 0 ≠ 0 := hA1_00 ▸ hne; omega
        rcases reduce_pivot A2 hA2_pos with ⟨S1, T1, hS1, hT1, hp, hc0, hr0, hdall⟩
        let B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ := S1 * A2 * T1
        let d0 : ℕ := (B 0 0).natAbs
        have hd0_cast : (d0 : ℤ) = B 0 0 := Int.natAbs_of_nonneg (le_of_lt hp)
        let C : Matrix (Fin m) (Fin n) ℤ := fun i j => B i.succ j.succ / B 0 0
        have hC_mul : ∀ (i : Fin m) (j : Fin n), (d0 : ℤ) * C i j = B i.succ j.succ := by
          intro i j
          rw [hd0_cast]
          rcases hdall i.succ j.succ with ⟨t, ht⟩
          have ht' : B i.succ j.succ = B 0 0 * t := ht
          have hp' : B 0 0 ≠ 0 := ne_of_gt hp
          simp only [C, ht', Int.mul_ediv_cancel_left _ hp']
        rcases ih n C with ⟨S2, T2, d', hS2, hT2, hdiv', hdiag'⟩
        let S_all := liftRowMat S2 * S1 * En * E_r
        let T_all := E_c * T1 * liftRowMat T2
        have hS_all : IsElemMat S_all :=
          IsElemMat.mul (IsElemMat.mul (IsElemMat.mul (isElemMat_liftRowMat hS2) hS1) hEn)
            (IsElemMat.swap 0 i₀)
        have hT_all : IsElemMat T_all :=
          IsElemMat.mul (IsElemMat.mul (IsElemMat.swap 0 j₀) hT1) (isElemMat_liftRowMat hT2)
        have hprod : S_all * A * T_all = liftRowMat S2 * B * liftRowMat T2 := by
          simp only [S_all, T_all, B, A2, A1, Matrix.mul_assoc]
        let d : Fin (min (m + 1) (n + 1)) → ℕ := fun k =>
          if hk : k.val = 0 then d0 else d0 * d' ⟨k.val - 1, by omega⟩
        refine ⟨S_all, T_all, d, hS_all, hT_all, ?_, ?_⟩
        · intro i j hij
          have hij' : i.val ≤ j.val := hij
          dsimp [d]
          split_ifs with hi hj
          · exact dvd_refl _
          · exact dvd_mul_right _ _
          · exfalso; omega
          · exact mul_dvd_mul_left d0
              (hdiv' ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by show i.val - 1 ≤ j.val - 1; omega))
        · intro i j
          rw [hprod]
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero =>
              rw [liftRowMat_mul_apply_zero_zero]
              simp only [Fin.val_zero, d, ↓reduceDIte]
              exact hd0_cast.symm
            | succ j' =>
              rw [liftRowMat_mul_apply_zero_succ]
              simp only [Fin.val_zero, Fin.val_succ, Nat.zero_ne_add_one]
              refine Finset.sum_eq_zero fun t _ => ?_
              have h0 : B 0 t.succ = 0 := hr0 t.succ (Fin.succ_ne_zero t)
              rw [h0, zero_mul]
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              rw [liftRowMat_mul_apply_succ_zero]
              simp only [Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero]
              refine Finset.sum_eq_zero fun t _ => ?_
              have h0 : B t.succ 0 = 0 := hc0 t.succ (Fin.succ_ne_zero t)
              rw [h0, mul_zero]
            | succ j' =>
              rw [liftRowMat_mul_apply_succ_succ]
              have hval : (∑ t : Fin n, (∑ s : Fin m, S2 i' s * B s.succ t.succ) * T2 t j') =
                  (d0 : ℤ) * (S2 * C * T2) i' j' := by
                rw [Matrix.mul_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Matrix.mul_apply, ← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [← hC_mul s t]; ring
              rw [hval, hdiag' i' j']
              simp only [d, Fin.val_succ, add_eq_zero, one_ne_zero, and_false, dite_false,
                add_tsub_cancel_right]
              by_cases h : i'.val = j'.val
              · simp [h]
              · simp [h]

/-! ### Part 4: Minor-gcd Calculation for Diagonal SNF Matrices -/

private lemma diag_submatrix_det {k m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    {d : Fin (min m n) → ℕ} (hD : IsSNF D d)
    (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) :
    (D.submatrix r c).det =
      if h : ∀ t : Fin k, (r t).val = (c t).val then
        ∏ t : Fin k, (d ⟨(r t).val, by have := (r t).isLt; have := (c t).isLt; have := h t; omega⟩ : ℤ)
      else 0 := by
  split_ifs with h
  · rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.submatrix_apply]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [hD.2 (r t) (c t), dif_pos (h t)]
    · intro σ _ hσ
      have hne : ∃ t : Fin k, σ t ≠ t := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      rcases hne with ⟨t, ht⟩
      have hzero : D (r (σ t)) (c t) = 0 := by
        rw [hD.2, dif_neg]
        intro heq
        apply ht
        exact r.injective (Fin.ext (by rw [heq, ← h t]))
      rw [show (∏ i : Fin k, D.submatrix r c (σ i) i) = 0 from
        Finset.prod_eq_zero (Finset.mem_univ t) (by simpa using hzero)]
      simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hzero : ∃ t : Fin k, D (r (σ t)) (c t) = 0 := by
      by_contra hall; push Not at hall
      apply h
      have heq : ∀ t : Fin k, (r (σ t)).val = (c t).val := fun t => by
        by_contra hne; exact hall t (by rw [hD.2, dif_neg hne])
      have hS : (Finset.univ.image (fun t => (r t).val)) =
          (Finset.univ.image (fun t => (c t).val)) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨σ.symm t, by simpa using (heq (σ.symm t)).symm⟩
        · rintro ⟨t, rfl⟩; exact ⟨σ t, heq t⟩
      have hr_emb : StrictMono (fun t : Fin k => (r t).val) := r.strictMono
      have hc_emb : StrictMono (fun t : Fin k => (c t).val) := c.strictMono
      let S := Finset.univ.image fun t : Fin k => (r t).val
      have hScard : S.card = k := by
        rw [Finset.card_image_of_injective _ hr_emb.injective, Finset.card_fin]
      have hr_eq : ∀ t : Fin k, (r t).val = S.orderEmbOfFin hScard t := by
        have hfun : (fun t : Fin k => (r t).val) = S.orderEmbOfFin hScard :=
          Finset.orderEmbOfFin_unique hScard
            (fun t => Finset.mem_image_of_mem _ (Finset.mem_univ t)) hr_emb
        intro t; exact congrFun hfun t
      have hc_eq : ∀ t : Fin k, (c t).val = S.orderEmbOfFin hScard t := by
        have hfun : (fun t : Fin k => (c t).val) = S.orderEmbOfFin hScard :=
          Finset.orderEmbOfFin_unique hScard
            (fun t => by rw [show S = Finset.univ.image fun t : Fin k => (c t).val from hS]
                         exact Finset.mem_image_of_mem _ (Finset.mem_univ t)) hc_emb
        intro t; exact congrFun hfun t
      intro t; rw [hr_eq t, hc_eq t]
    rcases hzero with ⟨t, ht⟩
    rw [show (∏ i : Fin k, D.submatrix r c (σ i) i) = 0 from
      Finset.prod_eq_zero (Finset.mem_univ t) (by simpa using ht)]
    simp

private lemma orderEmb_val_ge {k m : ℕ} (r : Fin k ↪o Fin m) (t : Fin k) :
    t.val ≤ (r t).val := by
  have : ∀ j : ℕ, ∀ (hj : j < k), j ≤ (r ⟨j, hj⟩).val := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : (r ⟨j, by omega⟩).val < (r ⟨j + 1, hj⟩).val :=
        r.strictMono (show (⟨j, by omega⟩ : Fin k) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
      omega
  exact this t.val t.isLt

private lemma minorGcd_snf_eq {k m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    {d : Fin (min m n) → ℕ} (hD : IsSNF D d) (hkm : k ≤ m) :
    minorGcd k D =
      if hk : k ≤ min m n then
        ∏ t : Fin k, d ⟨t.val, by omega⟩
      else 0 := by
  split_ifs with hk
  · apply Nat.dvd_antisymm
    · let r0 : Fin k ↪o Fin m :=
        OrderEmbedding.ofStrictMono (fun t => ⟨t.val, by omega⟩) (fun _ _ h => h)
      let c0 : Fin k ↪o Fin n :=
        OrderEmbedding.ofStrictMono (fun t => ⟨t.val, by omega⟩) (fun _ _ h => h)
      have hdvd := minorGcd_dvd_det D r0 c0
      have hrc : ∀ t : Fin k, (r0 t).val = (c0 t).val := fun _ => rfl
      rw [diag_submatrix_det hD r0 c0, dif_pos hrc] at hdvd
      have hnat : (∏ t : Fin k, (d ⟨(r0 t).val, by have := t.isLt; simp [r0, OrderEmbedding.ofStrictMono]; omega⟩ : ℤ)).natAbs =
          ∏ t : Fin k, d ⟨t.val, by omega⟩ := by
        rw [← Nat.cast_prod, Int.natAbs_natCast]
        rfl
      rw [hnat] at hdvd
      exact hdvd
    · refine dvd_minorGcd _ _ fun r c => ?_
      rw [diag_submatrix_det hD r c]
      split_ifs with h
      · have hnat : (∏ t : Fin k, (d ⟨(r t).val, by have := (r t).isLt; have := (c t).isLt; have := h t; omega⟩ : ℤ)).natAbs =
            ∏ t : Fin k, d ⟨(r t).val, by have := (r t).isLt; have := (c t).isLt; have := h t; omega⟩ := by
          rw [← Nat.cast_prod, Int.natAbs_natCast]
        rw [hnat]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun t _ =>
          hD.1 ⟨t.val, by omega⟩ ⟨(r t).val, by have := (r t).isLt; have := (c t).isLt; have := h t; omega⟩
            (orderEmb_val_ge r t)
      · simp
  · apply Nat.eq_zero_of_zero_dvd
    refine dvd_minorGcd 0 D fun r c => ?_
    rw [diag_submatrix_det hD r c, dif_neg]
    · simp
    · intro h
      have hkpos : 0 < k := by omega
      let tlast : Fin k := ⟨k - 1, by omega⟩
      have hge := orderEmb_val_ge c tlast
      have hlt := (c tlast).isLt
      simp [tlast] at hge
      omega

private lemma minorGcd_dvd_augment {k m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    minorGcd k (augment A b) ∣ minorGcd k A := by
  refine dvd_minorGcd _ _ fun r c => ?_
  let col : Fin k ↪o Fin (n + 1) :=
    OrderEmbedding.ofStrictMono (fun t => (c t).castSucc) (fun _ _ h => c.strictMono h)
  have heq : (augment A b).submatrix r col = A.submatrix r c := by
    ext t s; simp [augment, col, OrderEmbedding.ofStrictMono]
  rw [← heq]
  exact minorGcd_dvd_det (augment A b) r col

private lemma snf_solvable_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {S Sinv : Matrix (Fin m) (Fin m) ℤ} {T Tinv : Matrix (Fin n) (Fin n) ℤ}
    {d : Fin (min m n) → ℕ}
    (_hSS : S * Sinv = 1) (hSS' : Sinv * S = 1)
    (hTT : T * Tinv = 1) (_hTT' : Tinv * T = 1)
    (hD : IsSNF (S * A * T) d) (b : Fin m → ℤ) :
    (∃ x : Fin n → ℤ, A.mulVec x = b) ↔
      ∀ i : Fin m, diagEntry d i ∣ (S.mulVec b) i := by
  have hmul : ∀ x : Fin n → ℤ, (S * A * T).mulVec (Tinv.mulVec x) = S.mulVec (A.mulVec x) := by
    intro x
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hTT, Matrix.mul_one]
  constructor
  · rintro ⟨x, hx⟩ i
    have hDx : (S * A * T).mulVec (Tinv.mulVec x) = S.mulVec b := by rw [hmul x, hx]
    rw [← hDx, Matrix.mulVec, dotProduct]
    by_cases hi : i.val < min m n
    · refine ⟨Tinv.mulVec x ⟨i.val, by omega⟩, ?_⟩
      rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · simp [hD.2 i ⟨i.val, by omega⟩, diagEntry, hi]
      · intro j _ hj
        have hne : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [hD.2 i j, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : ∑ j : Fin n, (S * A * T) i j * Tinv.mulVec x j = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [hD.2 i j, dif_neg (by omega), zero_mul]
      rw [hzero, diagEntry, dif_neg hi]
  · intro hdvd
    let y : Fin n → ℤ := fun j =>
      if hj : j.val < min m n then
        if d ⟨j.val, hj⟩ = 0 then 0
        else (S.mulVec b ⟨j.val, by omega⟩) / (d ⟨j.val, hj⟩ : ℤ)
      else 0
    refine ⟨T.mulVec y, ?_⟩
    have hDy : (S * A * T).mulVec y = S.mulVec b := by
      ext i
      rw [Matrix.mulVec, dotProduct]
      by_cases hi : i.val < min m n
      · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
        · rw [hD.2 i ⟨i.val, by omega⟩, dif_pos rfl]
          simp only [y, hi, dite_true]
          have hdi := hdvd i
          rw [diagEntry, dif_pos hi] at hdi
          split_ifs with hz
          · simp [hz] at hdi; simp [hz, hdi]
          · rcases hdi with ⟨t, ht⟩
            have hnz : (d ⟨i.val, hi⟩ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hz
            rw [ht, Int.mul_ediv_cancel_left _ hnz]
        · intro j _ hj
          have hne : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
          rw [hD.2 i j, dif_neg hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hzero : ∑ j : Fin n, (S * A * T) i j * y j = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [hD.2 i j, dif_neg (by omega), zero_mul]
        rw [hzero]
        have hdi := hdvd i
        rw [diagEntry, dif_neg hi, zero_dvd_iff] at hdi
        exact hdi.symm
    have hS : S.mulVec (A.mulVec (T.mulVec y)) = S.mulVec b := by
      simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hDy
    calc A.mulVec (T.mulVec y)
        = (Sinv * S).mulVec (A.mulVec (T.mulVec y)) := by rw [hSS', Matrix.one_mulVec]
      _ = Sinv.mulVec (S.mulVec (A.mulVec (T.mulVec y))) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Sinv.mulVec (S.mulVec b) := by rw [hS]
      _ = (Sinv * S).mulVec b := Matrix.mulVec_mulVec _ _ _
      _ = b := by rw [hSS', Matrix.one_mulVec]

private lemma minorGcd_augment_snf_of_dvd {k m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    {d : Fin (min m n) → ℕ} (hD : IsSNF D d) (c : Fin m → ℤ)
    (hc : ∀ i : Fin m, diagEntry d i ∣ c i) (hkm : k ≤ m) :
    minorGcd k D ∣ minorGcd k (augment D c) := by
  refine dvd_minorGcd _ _ fun r col => ?_
  by_cases hlast : ∀ t : Fin k, (col t).val < n
  · let col' : Fin k ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun t => ⟨(col t).val, hlast t⟩) (fun _ _ h => col.strictMono h)
    have heq : (augment D c).submatrix r col = D.submatrix r col' := by
      ext t s; simp [augment, col', OrderEmbedding.ofStrictMono, hlast s]
    rw [heq]; exact minorGcd_dvd_det D r col'
  · have hpos : 0 < k := by
      by_contra h; have hk0 : k = 0 := by omega
      subst hk0; exact hlast fun t => Fin.elim0 t
    let tlast : Fin k := ⟨k - 1, by omega⟩
    have hclast : (col tlast).val = n := by
      push Not at hlast
      rcases hlast with ⟨t, ht⟩
      have hle : t ≤ tlast := by show t.val ≤ k - 1; omega
      have hmono : (col t).val ≤ (col tlast).val := col.monotone hle
      have hlt := (col tlast).isLt
      omega
    have hclt : ∀ t : Fin k, t ≠ tlast → (col t).val < n := fun t ht => by
      have hlt : t < tlast := lt_of_le_of_ne (by show t.val ≤ k - 1; omega) ht
      have h : (col t).val < (col tlast).val := col.strictMono hlt
      omega
    suffices h : (minorGcd k D : ℤ) ∣ ((augment D c).submatrix r col).det from
      Int.natCast_dvd.mp h
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ => ?_
    have hterm : (minorGcd k D : ℤ) ∣
        ∏ t : Fin k, (augment D c) (r (σ t)) (col t) := by
      by_cases hzero : ∃ t : Fin k, t ≠ tlast ∧ (r (σ t)).val ≠ (col t).val
      · rcases hzero with ⟨t, ht, hne⟩
        have h0 : (augment D c) (r (σ t)) (col t) = 0 := by
          simp [augment, hclt t ht, hD.2, hne]
        rw [Finset.prod_eq_zero (Finset.mem_univ t) h0]; exact dvd_zero _
      · push Not at hzero
        have hdvd_prod : (∏ t : Fin k, diagEntry d (r (σ t))) ∣
            (∏ t : Fin k, (augment D c) (r (σ t)) (col t)) := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun t _ => ?_
          by_cases ht : t = tlast
          · subst ht; simp only [augment, hclast, lt_self_iff_false, dite_false]; exact hc _
          · simp only [augment, hclt t ht, dite_true, hD.2, dif_pos (hzero t ht)]
            have hlt : (r (σ t)).val < min m n := by
              have := (r (σ t)).isLt; have := hclt t ht; have := hzero t ht; omega
            simp [diagEntry, hlt]
        have hreindex : (∏ t : Fin k, diagEntry d (r (σ t))) =
            ∏ t : Fin k, diagEntry d (r t) :=
          Fintype.prod_equiv σ _ _ fun _ => rfl
        rw [hreindex] at hdvd_prod
        refine dvd_trans ?_ hdvd_prod
        rw [minorGcd_snf_eq hD hkm]
        by_cases hkn : k ≤ min m n
        · rw [dif_pos hkn, Nat.cast_prod]
          refine Finset.prod_dvd_prod_of_dvd _ _ fun t _ => ?_
          by_cases hlt : (r t).val < min m n
          · rw [diagEntry, dif_pos hlt]
            exact Int.natCast_dvd_natCast.mpr
              (hD.1 ⟨t.val, by omega⟩ ⟨(r t).val, hlt⟩ (orderEmb_val_ge r t))
          · rw [diagEntry, dif_neg hlt]; exact dvd_zero _
        · rw [dif_neg hkn, Nat.cast_zero]
          have hge : ¬ (r tlast).val < min m n := by
            have h1 : tlast.val ≤ (r tlast).val := orderEmb_val_ge r tlast
            have h2 : tlast.val = k - 1 := rfl
            omega
          have hprod0 : (∏ t : Fin k, diagEntry d (r t)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ tlast) (by simp [diagEntry, hge])
          rw [hprod0]
    exact dvd_mul_of_dvd_right (by simpa [Units.smul_def, zsmul_eq_mul] using hterm) _

private lemma minor_tri_det {k m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    {d : Fin (min m n) → ℕ} (hD : IsSNF D d) (c : Fin m → ℤ)
    (r : Fin k ↪o Fin m) (col : Fin k ↪o Fin (n + 1)) (hk : 0 < k)
    (hcol_lt : ∀ t : Fin k, t.val < k - 1 → (col t).val = (r t).val ∧ (col t).val < n)
    (hcol_last : (col ⟨k - 1, by omega⟩).val = n) :
    ((augment D c).submatrix r col).det =
      (∏ t : Fin k, if t.val < k - 1 then diagEntry d (r t) else c (r ⟨k - 1, by omega⟩)) := by
  rw [Matrix.det_apply]
  let tlast : Fin k := ⟨k - 1, by omega⟩
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.submatrix_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht : t.val < k - 1
    · rcases hcol_lt t ht with ⟨heq, hlt⟩
      simp only [ht, ↓reduceIte, augment, hlt, dite_true, hD.2, dif_pos heq.symm]
      have hmin : (r t).val < min m n := by have := (r t).isLt; omega
      simp [diagEntry, hmin]
    · have hteq : t = tlast := Fin.ext (by show t.val = k - 1; omega)
      subst hteq
      simp only [ht, ↓reduceIte, augment]
      have hcl : ¬ (col tlast).val < n := by change ¬ (col ⟨k - 1, by omega⟩).val < n; omega
      rw [dif_neg hcl]
  · intro σ _ hσ
    have hne : ∃ t : Fin k, t.val < k - 1 ∧ σ t ≠ t := by
      by_contra hall; push Not at hall
      apply hσ; ext t
      by_cases ht : t.val < k - 1
      · simp [hall t ht]
      · have hteq : t = tlast := Fin.ext (by show t.val = k - 1; omega)
        subst hteq
        change (σ tlast).val = tlast.val
        by_contra hlast_ne
        have hlt : (σ tlast).val < k - 1 := by
          have := (σ tlast).isLt
          change (σ tlast).val ≠ k - 1 at hlast_ne
          omega
        have := hall (σ tlast) hlt
        have heq := σ.injective this
        exact hlast_ne (congrArg Fin.val heq)
    rcases hne with ⟨t, ht, hst⟩
    rcases hcol_lt t ht with ⟨heq, hlt⟩
    have hzero : (augment D c) (r (σ t)) (col t) = 0 := by
      simp only [augment, hlt, dite_true, hD.2]
      rw [dif_neg]
      intro h
      exact hst (r.injective (Fin.ext (h.trans heq)))
    rw [show (∏ i : Fin k, (augment D c).submatrix r col (σ i) i) = 0 from
      Finset.prod_eq_zero (Finset.mem_univ t) (by simpa using hzero)]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dvd_of_minorGcd_augment_eq {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    {d : Fin (min m n) → ℕ} (hD : IsSNF D d) (c : Fin m → ℤ)
    (heq : ∀ k : ℕ, 1 ≤ k → k ≤ m → minorGcd k D = minorGcd k (augment D c)) :
    ∀ i : Fin m, diagEntry d i ∣ c i := by
  intro i
  by_cases hi : ∃ h : i.val < min m n, d ⟨i.val, h⟩ ≠ 0
  · rcases hi with ⟨himin, hdnz⟩
    have hmin_n : min m n ≤ n := min_le_right m n
    let r : Fin (i.val + 1) ↪o Fin m :=
      OrderEmbedding.ofStrictMono (fun t => ⟨t.val, by omega⟩) (fun _ _ h => h)
    let col : Fin (i.val + 1) ↪o Fin (n + 1) :=
      OrderEmbedding.ofStrictMono
        (fun t => if t.val < i.val then ⟨t.val, by omega⟩ else ⟨n, by omega⟩)
        (fun a b hab => by
          change a.val < b.val at hab
          change (if a.val < i.val then (⟨a.val, by omega⟩ : Fin (n + 1)) else ⟨n, by omega⟩).val <
            (if b.val < i.val then (⟨b.val, by omega⟩ : Fin (n + 1)) else ⟨n, by omega⟩).val
          split_ifs <;> dsimp <;> omega)
    have hdet := minor_tri_det hD c r col (by omega)
      (fun t ht => by
        have hlt : t.val < i.val := by omega
        simp [col, r, OrderEmbedding.ofStrictMono, hlt]; have := t.isLt; omega)
      (by simp [col, OrderEmbedding.ofStrictMono])
    have hdvd_aug := minorGcd_dvd_det (augment D c) r col
    rw [← heq (i.val + 1) (by omega) (by omega), minorGcd_snf_eq hD (by omega), dif_pos (by omega)] at hdvd_aug
    rw [hdet] at hdvd_aug
    let P : ℕ := ∏ t : Fin i.val, d ⟨t.val, by omega⟩
    have hP_pos : 0 < P := by
      refine Finset.prod_pos fun t _ => Nat.pos_of_ne_zero ?_
      intro hz
      exact hdnz (zero_dvd_iff.mp (hz ▸ hD.1 ⟨t.val, by omega⟩ ⟨i.val, himin⟩ (show t.val ≤ i.val by omega)))
    have hlhs : (∏ t : Fin (i.val + 1), d ⟨t.val, by omega⟩) = P * d ⟨i.val, himin⟩ := by
      rw [Fin.prod_univ_castSucc]; rfl
    have hrhs : (∏ t : Fin (i.val + 1), if t.val < (i.val + 1) - 1 then diagEntry d (r t) else c (r ⟨(i.val + 1) - 1, by omega⟩)).natAbs =
        P * (c i).natAbs := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, lt_self_iff_false, ↓reduceIte, r,
        OrderEmbedding.ofStrictMono]
      have h1 : (∏ t : Fin i.val, if t.val < i.val then diagEntry d ⟨t.val, by omega⟩ else c ⟨i.val, by omega⟩) =
          (P : ℤ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun t _ => by simp [t.isLt, diagEntry, show t.val < min m n by omega]
      change ((∏ t : Fin i.val, if t.val < i.val then diagEntry d ⟨t.val, by omega⟩ else c ⟨i.val, by omega⟩) * c i).natAbs = P * (c i).natAbs
      rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hlhs, hrhs] at hdvd_aug
    have hdi : d ⟨i.val, himin⟩ ∣ (c i).natAbs := Nat.dvd_of_mul_dvd_mul_left hP_pos hdvd_aug
    rw [diagEntry, dif_pos himin]
    exact Int.natCast_dvd.mpr hdi
  · have hdiag0 : diagEntry d i = 0 := by
      dsimp [diagEntry]; split_ifs with h
      · simp_all
      · rfl
    rw [hdiag0, zero_dvd_iff]
    let S_nz : Finset (Fin (min m n)) := Finset.univ.filter fun t => d t ≠ 0
    let r0 : ℕ := S_nz.card
    have hr0_min : r0 ≤ min m n := by simpa using Finset.card_le_univ S_nz
    have hmin_n : min m n ≤ n := min_le_right m n
    have hprefix : ∀ t : Fin (min m n), t.val < r0 ↔ d t ≠ 0 := by
      have hdown : ∀ a b : Fin (min m n), a ≤ b → d b ≠ 0 → d a ≠ 0 := fun a b hab hb ha =>
        hb (zero_dvd_iff.mp (ha ▸ hD.1 a b hab))
      have hcard_lt : ∀ t : Fin (min m n), d t ≠ 0 → t.val < r0 := fun t ht => by
        have hsub : Finset.Iic t ⊆ S_nz := fun s hs =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown s t (Finset.mem_Iic.mp hs) ht⟩
        have hc := Finset.card_le_card hsub
        rw [Fin.card_Iic] at hc; omega
      intro t; constructor
      · intro hlt
        by_contra hz
        have hsub : S_nz ⊆ Finset.Iio t := fun s hs =>
          Finset.mem_Iio.mpr (by
            by_contra hge; push Not at hge
            exact (Finset.mem_filter.mp hs).2 (zero_dvd_iff.mp (hz ▸ hD.1 t s hge)))
        have hc := Finset.card_le_card hsub
        rw [Fin.card_Iio] at hc; omega
      · exact hcard_lt t
    have hr0_le_i : r0 ≤ i.val := by
      by_contra hgt
      have hi_min : i.val < min m n := by omega
      have hlt_r0 : (⟨i.val, hi_min⟩ : Fin (min m n)).val < r0 := by change i.val < r0; omega
      exact hi ⟨hi_min, (hprefix ⟨i.val, hi_min⟩).mp hlt_r0⟩
    have hkm : r0 + 1 ≤ m := by have := i.isLt; omega
    let r : Fin (r0 + 1) ↪o Fin m :=
      OrderEmbedding.ofStrictMono
        (fun t => if t.val < r0 then ⟨t.val, by omega⟩ else i)
        (fun a b hab => by
          change a.val < b.val at hab
          change (if a.val < r0 then (⟨a.val, by omega⟩ : Fin m) else i).val <
            (if b.val < r0 then (⟨b.val, by omega⟩ : Fin m) else i).val
          by_cases ha : a.val < r0 <;> by_cases hb : b.val < r0
          · simp only [ha, hb, ↓reduceIte]; exact hab
          · simp only [ha, hb, ↓reduceIte]; omega
          · exfalso; omega
          · exfalso; have := a.isLt; have := b.isLt; omega)
    let col : Fin (r0 + 1) ↪o Fin (n + 1) :=
      OrderEmbedding.ofStrictMono
        (fun t => if t.val < r0 then ⟨t.val, by omega⟩ else ⟨n, by omega⟩)
        (fun a b hab => by
          change a.val < b.val at hab
          change (if a.val < r0 then (⟨a.val, by omega⟩ : Fin (n + 1)) else ⟨n, by omega⟩).val <
            (if b.val < r0 then (⟨b.val, by omega⟩ : Fin (n + 1)) else ⟨n, by omega⟩).val
          split_ifs <;> simp only [] <;> omega)
    have hdet := minor_tri_det hD c r col (by omega)
      (fun t ht => by
        have hlt : t.val < r0 := by omega
        simp [col, r, OrderEmbedding.ofStrictMono, hlt]; omega)
      (by simp [col, OrderEmbedding.ofStrictMono])
    have hdvd_aug := minorGcd_dvd_det (augment D c) r col
    have hgcd0 : minorGcd (r0 + 1) D = 0 := by
      rw [minorGcd_snf_eq hD hkm]
      split_ifs with hkn
      · refine Finset.prod_eq_zero (Finset.mem_univ (⟨r0, Nat.lt_succ_self r0⟩ : Fin (r0 + 1))) ?_
        by_contra hnz
        exact Nat.lt_irrefl r0 ((hprefix ⟨r0, by omega⟩).mpr hnz)
      · rfl
    rw [← heq (r0 + 1) (by omega) hkm, hgcd0, zero_dvd_iff, hdet] at hdvd_aug
    rw [Fin.prod_univ_castSucc] at hdvd_aug
    have hr_last : r ⟨r0, Nat.lt_succ_self r0⟩ = i := by simp [r, OrderEmbedding.ofStrictMono]
    have hr_cast : ∀ t : Fin r0, r t.castSucc = ⟨t.val, by omega⟩ := fun t => by
      simp [r, OrderEmbedding.ofStrictMono, t.isLt]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, lt_self_iff_false, ↓reduceIte,
      hr_last] at hdvd_aug
    have hP_pos : 0 < ∏ t : Fin r0, d ⟨t.val, by omega⟩ :=
      Finset.prod_pos fun t _ => Nat.pos_of_ne_zero ((hprefix ⟨t.val, by omega⟩).mp t.isLt)
    have h1 : (∏ t : Fin r0, if t.val < r0 then diagEntry d (r t.castSucc) else c i) =
        ((∏ t : Fin r0, d ⟨t.val, by omega⟩ : ℕ) : ℤ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun t _ => by
        rw [hr_cast t]; simp [t.isLt, diagEntry, show t.val < min m n by omega]
    rw [h1, Int.natAbs_mul, Int.natAbs_natCast, mul_eq_zero] at hdvd_aug
    rcases hdvd_aug with hp0 | hc0
    · omega
    · exact Int.natAbs_eq_zero.mp hc0

private lemma full_rank_minor_eq_implies_dvd {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    {d : Fin (min m n) → ℕ} (hD : IsSNF D d) (c : Fin m → ℤ)
    (hne : minorGcd m D ≠ 0) (heq : minorGcd m D = minorGcd m (augment D c)) :
    ∀ i : Fin m, diagEntry d i ∣ c i := by
  have hmn : m ≤ min m n := by
    by_contra h
    rw [minorGcd_snf_eq hD le_rfl, dif_neg h] at hne
    exact hne rfl
  have hle_n : m ≤ n := le_trans hmn (min_le_right m n)
  have hd_pos : ∀ t : Fin m, 0 < d ⟨t.val, by omega⟩ := fun t => by
    rw [minorGcd_snf_eq hD le_rfl, dif_pos hmn] at hne
    exact Nat.pos_of_ne_zero fun hz => hne (Finset.prod_eq_zero (Finset.mem_univ t) hz)
  intro i
  let r : Fin m ↪o Fin m := RelEmbedding.refl (· ≤ ·)
  let col : Fin m ↪o Fin (n + 1) :=
    OrderEmbedding.ofStrictMono
      (fun t =>
        if t.val < i.val then ⟨t.val, by omega⟩
        else if t.val + 1 < m then ⟨t.val + 1, by omega⟩
        else ⟨n, by omega⟩)
      (fun a b hab => by
        change a.val < b.val at hab
        change (if a.val < i.val then (⟨a.val, by omega⟩ : Fin (n + 1))
                else if a.val + 1 < m then ⟨a.val + 1, by omega⟩
                else ⟨n, by omega⟩).val <
               (if b.val < i.val then (⟨b.val, by omega⟩ : Fin (n + 1))
                else if b.val + 1 < m then ⟨b.val + 1, by omega⟩
                else ⟨n, by omega⟩).val
        split_ifs <;> dsimp <;> omega)
  let tlast : Fin m := ⟨m - 1, by have := i.isLt; omega⟩
  let σ₀ : Equiv.Perm (Fin m) :=
    { toFun := fun t =>
        if ht : t.val < i.val then ⟨t.val, by omega⟩
        else if h2 : t.val + 1 < m then ⟨t.val + 1, h2⟩
        else i
      invFun := fun s =>
        if hs : s.val < i.val then ⟨s.val, by omega⟩
        else if h2 : s.val > i.val then ⟨s.val - 1, by omega⟩
        else tlast
      left_inv := fun t => by
        apply Fin.ext
        by_cases h1 : t.val < i.val
        · simp [h1]
        · by_cases h2 : t.val + 1 < m
          · have hnotlt : ¬ t.val + 1 < i.val := by omega
            have hgt : i.val < t.val + 1 := by omega
            simp [h1, h2, hnotlt, hgt]
          · have hi_lt : i.val < m := i.isLt
            simp [h1, h2, tlast]; omega
      right_inv := fun s => by
        apply Fin.ext
        by_cases h1 : s.val < i.val
        · simp [h1]
        · by_cases h2 : s.val > i.val
          · have hge : ¬ s.val - 1 < i.val := by omega
            have hlt : s.val - 1 + 1 < m := by have := s.isLt; omega
            simp [h1, h2, hge, hlt]; omega
          · have hse : s.val = i.val := by omega
            have hlt1 : ¬ m - 1 < i.val := by have := i.isLt; omega
            have hlt2 : ¬ m - 1 + 1 < m := by have := i.isLt; omega
            simp [tlast, hlt1, hlt2, hse] }
  have hσlast : σ₀ tlast = i := by
    apply Fin.ext
    have h1 : ¬ m - 1 < i.val := by have := i.isLt; omega
    have h2 : ¬ m - 1 + 1 < m := by have := i.isLt; omega
    simp only [σ₀, Equiv.coe_fn_mk, tlast, h1, h2, ↓reduceDIte]
  have hclast : (col tlast).val = n := by
    have h1 : ¬ m - 1 < i.val := by have := i.isLt; omega
    have h2 : ¬ m - 1 + 1 < m := by have := i.isLt; omega
    change (if m - 1 < i.val then (⟨m - 1, by omega⟩ : Fin (n + 1))
            else if m - 1 + 1 < m then ⟨m - 1 + 1, by omega⟩ else ⟨n, by omega⟩).val = n
    simp only [h1, h2, ↓reduceIte]
  have hcol_match : ∀ t : Fin m, t.val < m - 1 → (col t).val = (σ₀ t).val ∧ (col t).val < n := by
    intro t ht
    have h2 : t.val + 1 < m := by omega
    by_cases h1 : t.val < i.val
    · change (if t.val < i.val then (⟨t.val, by omega⟩ : Fin (n + 1))
              else if t.val + 1 < m then ⟨t.val + 1, by omega⟩ else ⟨n, by omega⟩).val =
             (if ht' : t.val < i.val then (⟨t.val, by omega⟩ : Fin m)
              else if h2' : t.val + 1 < m then ⟨t.val + 1, h2'⟩ else i).val ∧
             (if t.val < i.val then (⟨t.val, by omega⟩ : Fin (n + 1))
              else if t.val + 1 < m then ⟨t.val + 1, by omega⟩ else ⟨n, by omega⟩).val < n
      simp only [h1, ↓reduceIte, ↓reduceDIte, true_and]; omega
    · change (if t.val < i.val then (⟨t.val, by omega⟩ : Fin (n + 1))
              else if t.val + 1 < m then ⟨t.val + 1, by omega⟩ else ⟨n, by omega⟩).val =
             (if ht' : t.val < i.val then (⟨t.val, by omega⟩ : Fin m)
              else if h2' : t.val + 1 < m then ⟨t.val + 1, h2'⟩ else i).val ∧
             (if t.val < i.val then (⟨t.val, by omega⟩ : Fin (n + 1))
              else if t.val + 1 < m then ⟨t.val + 1, by omega⟩ else ⟨n, by omega⟩).val < n
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte, true_and]; omega
  have hdet_abs : ((augment D c).submatrix r col).det.natAbs =
      (∏ t ∈ Finset.univ.erase i, d ⟨t.val, by omega⟩) * (c i).natAbs := by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single σ₀]
    · have hprod : (∏ t : Fin m, (augment D c).submatrix r col (σ₀ t) t) =
          (∏ t ∈ Finset.univ.erase i, (d ⟨t.val, by omega⟩ : ℤ)) * c i := by
        rw [← Finset.mul_prod_erase Finset.univ (fun t : Fin m => (augment D c).submatrix r col (σ₀ t) t) (Finset.mem_univ tlast)]
        have hlast_val : (augment D c).submatrix r col (σ₀ tlast) tlast = c i := by
          simp [Matrix.submatrix_apply, r, hσlast, augment, hclast]
        rw [hlast_val, mul_comm]
        congr 1
        refine Finset.prod_bij (fun t _ => σ₀ t) ?_ ?_ ?_ ?_
        · intro t ht
          have htn : t ≠ tlast := (Finset.mem_erase.mp ht).1
          exact Finset.mem_erase.mpr ⟨fun h => htn (σ₀.injective (h.trans hσlast.symm)), Finset.mem_univ _⟩
        · intro a _ b _ h; exact σ₀.injective h
        · intro s hs
          have hsi : s ≠ i := (Finset.mem_erase.mp hs).1
          refine ⟨σ₀.symm s, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, σ₀.apply_symm_apply s⟩
          intro h
          exact hsi (by rw [← σ₀.apply_symm_apply s, h, hσlast])
        · intro t ht
          have htn : t.val < m - 1 := by
            have := t.isLt
            have hne : t ≠ tlast := (Finset.mem_erase.mp ht).1
            have : t.val ≠ m - 1 := fun hv => hne (Fin.ext hv)
            omega
          rcases hcol_match t htn with ⟨hm, hln⟩
          simp only [Matrix.submatrix_apply, r, RelEmbedding.refl_apply, augment, hln,
            dite_true, hD.2, dif_pos hm.symm]
      rw [hprod]
      have hcast : (∏ t ∈ Finset.univ.erase i, (d ⟨t.val, by omega⟩ : ℤ)) =
          ((∏ t ∈ Finset.univ.erase i, d ⟨t.val, by omega⟩ : ℕ) : ℤ) :=
        (Nat.cast_prod (fun t : Fin m => d ⟨t.val, by omega⟩) _).symm
      rw [hcast]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> rw [h] <;>
        simp only [Units.smul_def, zsmul_eq_mul, Units.val_one, Units.val_neg,
          Int.cast_one, Int.cast_neg, Int.natAbs_neg, Int.natAbs_one,
          Int.natAbs_mul, Int.natAbs_natCast, one_mul]
    · intro σ _ hσ
      have hne : ∃ t : Fin m, t.val < m - 1 ∧ σ t ≠ σ₀ t := by
        by_contra hall; push Not at hall
        apply hσ; ext t
        by_cases ht : t.val < m - 1
        · exact congrArg Fin.val (hall t ht)
        · have htl : t = tlast := Fin.ext (by have := t.isLt; show t.val = m - 1; omega)
          subst htl
          change (σ tlast).val = (σ₀ tlast).val
          by_contra hlast_ne
          have hne' : σ tlast ≠ σ₀ tlast := fun h => hlast_ne (congrArg Fin.val h)
          let t' := σ₀.symm (σ tlast)
          have ht' : t'.val < m - 1 := by
            have := t'.isLt
            have hnt : t' ≠ tlast := fun h => hne' (by have := congrArg σ₀ h; rwa [σ₀.apply_symm_apply] at this)
            have : t'.val ≠ m - 1 := fun hv => hnt (Fin.ext hv)
            omega
          have h1 := hall t' ht'
          rw [σ₀.apply_symm_apply] at h1
          have := congrArg Fin.val (σ.injective h1)
          have : t'.val < m - 1 := ht'
          have : tlast.val = m - 1 := rfl
          omega
      rcases hne with ⟨t, ht, hst⟩
      rcases hcol_match t ht with ⟨hm, hln⟩
      have hzero : (augment D c) (r (σ t)) (col t) = 0 := by
        simp only [r, RelEmbedding.refl_apply, augment, hln, dite_true, hD.2]
        rw [dif_neg]
        intro h
        exact hst (Fin.ext (h.trans hm))
      rw [show (∏ j : Fin m, (augment D c).submatrix r col (σ j) j) = 0 from
        Finset.prod_eq_zero (Finset.mem_univ t) (by simpa using hzero)]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdvd_aug := minorGcd_dvd_det (augment D c) r col
  rw [← heq, minorGcd_snf_eq hD le_rfl, dif_pos hmn, hdet_abs] at hdvd_aug
  have hsplit : (∏ t : Fin m, d ⟨t.val, by omega⟩) =
      (∏ t ∈ Finset.univ.erase i, d ⟨t.val, by omega⟩) * d ⟨i.val, by omega⟩ := by
    rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun t : Fin m => d ⟨t.val, by omega⟩) (Finset.mem_univ i)]
  rw [hsplit] at hdvd_aug
  have hP_pos : 0 < ∏ t ∈ Finset.univ.erase i, d ⟨t.val, by omega⟩ :=
    Finset.prod_pos fun t _ => hd_pos t
  have hdi : d ⟨i.val, by omega⟩ ∣ (c i).natAbs := Nat.dvd_of_mul_dvd_mul_left hP_pos hdvd_aug
  have himin : i.val < min m n := lt_of_lt_of_le i.isLt hmn
  rw [diagEntry, dif_pos himin]
  exact Int.natCast_dvd.mpr hdi

end OMA.P_mo_208147_c2

open OMA.S_mo_208147_c2 OMA.P_mo_208147_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_208147_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n A
    rcases exists_snf_elem m n A with ⟨S, T, d, hS, hT, hSNF⟩
    rcases isElemMat_unimodular hS with ⟨hSdet, Sinv, _, hSS, hSS'⟩
    rcases isElemMat_unimodular hT with ⟨hTdet, Tinv, _, hTT, hTT'⟩
    exact ⟨S, Sinv, T, Tinv, d, hSdet, hTdet, hSS, hSS', hTT, hTT', hSNF.1, hSNF.2,
      fun b => snf_solvable_iff hSS hSS' hTT hTT' hSNF b⟩
  · intro m n A b
    rcases exists_snf_elem m n A with ⟨S, T, d, hS, hT, hSNF⟩
    rcases isElemMat_unimodular hS with ⟨_, Sinv, _, hSS, hSS'⟩
    rcases isElemMat_unimodular hT with ⟨_, Tinv, _, hTT, hTT'⟩
    rw [snf_solvable_iff hSS hSS' hTT hTT' hSNF b]
    have hgcd_eq : ∀ k : ℕ, minorGcd k A = minorGcd k (S * A * T) ∧
        minorGcd k (augment A b) = minorGcd k (augment (S * A * T) (S.mulVec b)) := fun k => by
      constructor
      · rw [minorGcd_mul_elem (S * A) hT, minorGcd_elem_mul hS A]
      · rw [augment_mul_right, minorGcd_mul_elem _ (isElemMat_liftColMat hT),
          augment_mul_left, minorGcd_elem_mul hS]
    constructor
    · intro hdvd k _ hkm
      rw [(hgcd_eq k).1, (hgcd_eq k).2]
      exact Nat.dvd_antisymm
        (minorGcd_augment_snf_of_dvd hSNF (S.mulVec b) hdvd hkm)
        (minorGcd_dvd_augment (S * A * T) (S.mulVec b))
    · intro heq
      exact dvd_of_minorGcd_augment_eq hSNF (S.mulVec b) fun k hk1 hkm => by
        rw [← (hgcd_eq k).1, ← (hgcd_eq k).2, heq k hk1 hkm]
  · intro m n A b hne
    rcases exists_snf_elem m n A with ⟨S, T, d, hS, hT, hSNF⟩
    rcases isElemMat_unimodular hS with ⟨_, Sinv, _, hSS, hSS'⟩
    rcases isElemMat_unimodular hT with ⟨_, Tinv, _, hTT, hTT'⟩
    rw [snf_solvable_iff hSS hSS' hTT hTT' hSNF b]
    have hgcdA : minorGcd m A = minorGcd m (S * A * T) := by
      rw [minorGcd_mul_elem (S * A) hT, minorGcd_elem_mul hS A]
    have hgcdAug : minorGcd m (augment A b) = minorGcd m (augment (S * A * T) (S.mulVec b)) := by
      rw [augment_mul_right, minorGcd_mul_elem _ (isElemMat_liftColMat hT),
        augment_mul_left, minorGcd_elem_mul hS]
    constructor
    · intro hdvd
      rw [hgcdA, hgcdAug]
      exact Nat.dvd_antisymm
        (minorGcd_augment_snf_of_dvd hSNF (S.mulVec b) hdvd le_rfl)
        (minorGcd_dvd_augment (S * A * T) (S.mulVec b))
    · intro heq
      exact full_rank_minor_eq_implies_dvd hSNF (S.mulVec b) (hgcdA ▸ hne) (by rw [← hgcdA, ← hgcdAug, heq])
  · intro a b n
    constructor
    · rintro ⟨x, y, hxy⟩
      have h : (a.gcd b : ℤ) ∣ (n : ℤ) := by
        rw [← hxy]
        exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) x)
          (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) y)
      exact Int.natCast_dvd_natCast.mp h
    · rintro ⟨k, hk⟩
      refine ⟨Int.gcdA a b * (k : ℤ), Int.gcdB a b * (k : ℤ), ?_⟩
      calc a * (Int.gcdA a b * k) + b * (Int.gcdB a b * k)
          = (a * Int.gcdA a b + b * Int.gcdB a b) * k := by ring
        _ = (a.gcd b : ℤ) * k := by rw [← Int.gcd_eq_gcd_ab]
        _ = (n : ℤ) := by rw [hk]; push_cast; rfl
