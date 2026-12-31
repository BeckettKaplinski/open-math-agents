import OMAStatements.S_mo_118954_c2

open Matrix hiding J
open Module OMA.S_mo_118954_c2
open scoped ComplexOrder

namespace QEP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma ones_mul (x : ι → ℂ) :
    J ι *ᵥ x = (∑ i, x i) • (fun _ : ι => (1 : ℂ)) := by
  ext i
  simp [J, mulVec, dotProduct]

private lemma equation {D : Mat ι} {z : ℂ} {x : ι → ℂ}
    (h : (1 + z • (1 - J ι) + z ^ 2 • D) *ᵥ x = 0) :
    (1 + z) • x = z • (J ι *ᵥ x) - z ^ 2 • (D *ᵥ x) := by
  rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec] at h
  linear_combination (norm := module) h

/-- 线性化后，除去 -1 对应的向量，第一分量只需取在包含两矩阵像的空间 U 中。 -/
private lemma count (D : Mat ι) (U : Submodule ℂ (ι → ℂ))
    (hJ : ∀ x, J ι *ᵥ x ∈ U) (hD : ∀ x, D *ᵥ x ∈ U) :
    (qep D).encard ≤ ↑(finrank ℂ U + D.rank + 1 : ℕ) := by
  classical
  let V := LinearMap.range D.mulVecLin
  -- 对每个 z，把 x 提升到 (x, z • D x)，得到 T 的特征值 z⁻¹。
  let T : End ℂ ((ι → ℂ) × (ι → ℂ)) :=
    let p := LinearMap.fst ℂ (ι → ℂ) (ι → ℂ)
    let q := LinearMap.snd ℂ (ι → ℂ) (ι → ℂ)
    ((J ι).mulVecLin.comp p - p - q).prod (D.mulVecLin.comp p)
  let e := U.subtype.prodMap V.subtype
  let S := qep D \ {(-1 : ℂ)}
  have lifts : ∀ z : S, ∃ w : U × V, T.HasEigenvector (z.val⁻¹) (e w) := by
    intro z
    obtain ⟨x, hx, he⟩ := z.property.1
    have h := equation he
    have hz : z.val ≠ 0 := by
      intro hz
      apply hx
      simpa [hz] using h
    have hn : 1 + z.val ≠ 0 := by
      intro hn
      exact z.property.2 (show z.val = -1 by linear_combination hn)
    have hu : x ∈ U := by
      have hm : (1 + z.val) • x ∈ U := by
        rw [h]
        exact U.sub_mem (U.smul_mem _ (hJ x)) (U.smul_mem _ (hD x))
      simpa only [inv_smul_smul₀ hn] using U.smul_mem (1 + z.val)⁻¹ hm
    have hv : z.val • (D *ᵥ x) ∈ V := V.smul_mem _ ⟨x, rfl⟩
    refine ⟨(⟨x, hu⟩, ⟨_, hv⟩), End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · apply Prod.ext
      · change J ι *ᵥ x - x - z.val • (D *ᵥ x) = z.val⁻¹ • x
        rw [eq_inv_smul_iff₀ hz]
        linear_combination (norm := module) -h
      · change D *ᵥ x = z.val⁻¹ • (z.val • (D *ᵥ x))
        rw [inv_smul_smul₀ hz]
    · exact fun hw => hx (congrArg Prod.fst hw)
  choose w hw using lifts
  have li : LinearIndependent ℂ w := by
    apply LinearIndependent.of_comp e
    exact T.eigenvectors_linearIndependent' (fun z : S => z.val⁻¹)
      (fun _ _ h => Subtype.ext (inv_injective h)) _ hw
  have : Finite S := li.finite
  let : Fintype S := Fintype.ofFinite S
  have hs : S.encard ≤ ↑(finrank ℂ U + D.rank : ℕ) := by
    rw [Set.encard, ENat.card_eq_coe_fintype_card, ENat.natCast_le_natCast]
    simpa only [Module.finrank_prod, V, Matrix.rank] using li.fintype_card_le_finrank
  calc
    _ ≤ S.encard + ({(-1 : ℂ)} : Set ℂ).encard :=
      Set.encard_le_encard_sdiff_add_encard _ _
    _ ≤ _ := by
      rw [Set.encard_singleton, Nat.cast_add, Nat.cast_one]
      exact add_le_add hs le_rfl

private lemma rank_bound (D : Mat ι) :
    (qep D).encard ≤ ↑(2 * D.rank + 2 : ℕ) := by
  let W := LinearMap.range (J ι).mulVecLin
  let V := LinearMap.range D.mulVecLin
  have hw : finrank ℂ W ≤ 1 := by
    change (J ι).rank ≤ 1
    have hJ : J ι = vecMulVec (fun _ : ι => (1 : ℂ)) (fun _ : ι => (1 : ℂ)) := by
      ext
      simp [J, vecMulVec]
    rw [hJ]
    exact rank_vecMulVec_le _ _
  have hv : finrank ℂ V = D.rank := rfl
  refine (count D (W ⊔ V) (fun x => Submodule.mem_sup_left ⟨x, rfl⟩)
    (fun x => Submodule.mem_sup_right ⟨x, rfl⟩)).trans ?_
  rw [ENat.natCast_le_natCast]
  have := Submodule.finrank_add_le_finrank_add_finrank W V
  omega

private lemma small (D : Mat ι) (hr : D.rank ≤ 1) :
    (qep D).encard ≤ 4 ∧ ((∃ y : ι → ℂ, D *ᵥ y = fun _ => 1) → (qep D).encard ≤ 3) := by
  constructor
  · refine (rank_bound D).trans ?_
    exact_mod_cast (show 2 * D.rank + 2 ≤ 4 by omega)
  · rintro ⟨y, hy⟩
    let V := LinearMap.range D.mulVecLin
    have hJ : ∀ x, J ι *ᵥ x ∈ V := by
      intro x
      rw [ones_mul]
      exact V.smul_mem _ ⟨y, hy⟩
    refine (count D V hJ (fun x => ⟨x, rfl⟩)).trans ?_
    have hv : finrank ℂ V = D.rank := rfl
    exact_mod_cast (show finrank ℂ V + D.rank + 1 ≤ 3 by omega)

/-- 公共特征向量把特征值倒数的方程化成标量二次方程。 -/
private lemma common (D : Mat ι) {x : ι → ℂ} {a b t : ℂ} (hx : x ≠ 0)
    (hJ : J ι *ᵥ x = a • x) (hD : D *ᵥ x = b • x)
    (ht : t ≠ 0) (h : t ^ 2 + (1 - a) * t + b = 0) : t⁻¹ ∈ qep D := by
  refine ⟨x, hx, ?_⟩
  have hz : 1 + t⁻¹ * (1 - a) + (t⁻¹) ^ 2 * b = 0 := by
    field_simp
    linear_combination h
  rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hJ, hD]
  calc
    _ = (1 + t⁻¹ * (1 - a) + (t⁻¹) ^ 2 * b) • x := by module
    _ = 0 := by rw [hz, zero_smul]

section Sharpness

private abbrev Idx (r : ℕ) := Option (Fin r) × Bool

variable {r : ℕ}

/-- 每对坐标上的差向量。保留一对坐标不加权。 -/
private def diff (i : Option (Fin r)) : Idx r → ℂ :=
  Pi.single (i, true) 1 - Pi.single (i, false) 1

private def B (r : ℕ) : Matrix (Fin r) (Idx r) ℂ := Matrix.of fun i => diff (some i)

private noncomputable def weight (i : Fin r) : ℂ :=
  (i.val + 1 : ℂ) * (i.val + 2 : ℂ) / 2

/-- 取负的加权 Gram 矩阵。第 k 对差向量的特征值为 -k(k+1)。 -/
private noncomputable def exampleMat (r : ℕ) : Mat (Idx r) :=
  -(Matrix.conjTranspose (B r) * Matrix.diagonal (weight (r := r)) * B r)

private lemma example_neg (r : ℕ) : (-(exampleMat r)).PosSemidef := by
  rw [exampleMat, neg_neg]
  apply PosSemidef.conjTranspose_mul_mul_same
  apply PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ weight i
  have h : weight i = (((i.val : ℝ) + 1) * (i.val + 2) / 2 : ℝ) := by
    simp [weight]
  rw [h, Complex.zero_le_real]
  positivity

private lemma example_rank_le (r : ℕ) : (exampleMat r).rank ≤ r := by
  rw [exampleMat, ← Matrix.neg_mul]
  refine (rank_mul_le_right _ _).trans ?_
  simpa using (B r).rank_le_card_height

private lemma diff_ne (i : Option (Fin r)) : diff i ≠ 0 := by
  intro h
  simpa [diff, Pi.single_apply] using congrFun h (i, true)

private lemma J_diff (i : Option (Fin r)) : J (Idx r) *ᵥ diff i = 0 := by
  rw [diff, mulVec_sub, mulVec_single_one, mulVec_single_one]
  ext
  simp [J]

private lemma B_diff (i : Fin r) : B r *ᵥ diff (some i) = Pi.single i 2 := by
  rw [diff, mulVec_sub, mulVec_single_one, mulVec_single_one]
  funext j
  by_cases h : j = i
  · subst j
    norm_num [B, diff, Pi.single_apply]
  · simp [B, diff, h, Ne.symm h]

private lemma example_diff (i : Fin r) :
    exampleMat r *ᵥ diff (some i) =
      (-((i.val + 1 : ℂ) * (i.val + 2 : ℂ))) • diff (some i) := by
  rw [exampleMat, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, B_diff,
    diagonal_mulVec_single, mulVec_single]
  funext j
  simp [B, diff, Pi.single_apply, weight]
  ring

private lemma example_zero {x : Idx r → ℂ} (hx : B r *ᵥ x = 0) :
    exampleMat r *ᵥ x = 0 := by
  rw [exampleMat, neg_mulVec, ← mulVec_mulVec, hx, mulVec_zero, neg_zero]

private lemma example_unused (r : ℕ) : exampleMat r *ᵥ diff none = 0 := by
  apply example_zero
  rw [diff, mulVec_sub, mulVec_single_one, mulVec_single_one]
  ext
  simp [B, diff]

private lemma example_const (r : ℕ) : exampleMat r *ᵥ (fun _ => 1) = 0 := by
  apply example_zero
  funext i
  change diff (some i) ⬝ᵥ (fun _ => (1 : ℂ)) = 0
  rw [diff, sub_dotProduct, single_dotProduct, single_dotProduct, sub_self]

/-- 各对差向量给出的两个倒数为 k 和 -(k+1)，其中 1 ≤ k ≤ r。
未加权的一对给出 -1，全一向量给出 2r+1。 -/
private def reciprocal (r : ℕ) : Idx r → ℤ
  | (none, false) => -1
  | (none, true) => 2 * (r : ℤ) + 1
  | (some i, false) => -((i.val : ℤ) + 2)
  | (some i, true) => (i.val : ℤ) + 1

private lemma reciprocal_inj (r : ℕ) : Function.Injective (reciprocal r) := by
  rintro ⟨_ | i, a⟩ ⟨_ | j, b⟩ h <;> cases a <;> cases b <;>
    simp [reciprocal] at h ⊢ <;> omega

private lemma reciprocal_ne (p : Idx r) : (reciprocal r p : ℂ) ≠ 0 := by
  apply Int.cast_ne_zero.mpr
  rcases p with ⟨_ | i, b⟩ <;> cases b <;> simp [reciprocal] <;> omega

private lemma roots_mem (p : Idx r) : (reciprocal r p : ℂ)⁻¹ ∈ qep (exampleMat r) := by
  have ht := reciprocal_ne p
  rcases p with ⟨_ | i, b⟩
  · cases b
    · refine common _ (a := 0) (b := 0) (diff_ne none) ?_ ?_ ht ?_
      · rw [J_diff, zero_smul]
      · rw [example_unused, zero_smul]
      · norm_num [reciprocal]
    · let u : Idx r → ℂ := fun _ => 1
      have hu : u ≠ 0 := by
        intro h
        simpa [u] using congrFun h (none, true)
      refine common _ (a := ((r : ℂ) + 1) * 2) (b := 0) hu ?_ ?_ ht ?_
      · rw [ones_mul]
        simp [u, Idx]
      · rw [zero_smul]
        exact example_const r
      · simp [reciprocal]
        ring
  · refine common _ (a := 0) (diff_ne (some i)) ?_ (example_diff i) ht ?_
    · rw [J_diff, zero_smul]
    · cases b <;> simp [reciprocal] <;> ring

private lemma sharp (r : ℕ) : ∃ D : Mat (Option (Fin r) × Bool),
    (-D).PosSemidef ∧ D.rank = r ∧ (qep D).encard = ↑(2 * r + 2 : ℕ) := by
  let f : Idx r → ℂ := fun p => (reciprocal r p : ℂ)⁻¹
  have hf : Function.Injective f := by
    intro p q h
    exact reciprocal_inj r (Int.cast_injective (α := ℂ) (inv_injective h))
  have hrange : Set.range f ⊆ qep (exampleMat r) := by
    rintro _ ⟨p, rfl⟩
    exact roots_mem p
  have lower : ↑(2 * r + 2 : ℕ) ≤ (qep (exampleMat r)).encard := by
    have hcard : Fintype.card (Idx r) = 2 * r + 2 := by
      simp [Idx]
      omega
    rw [← hcard, ← ENat.card_eq_coe_fintype_card]
    exact hf.encard_range.trans (Set.encard_mono hrange)
  -- 已找到 2r+2 个不同的根，故一般上界也迫使构造的矩阵秩至少为 r。
  have upper := rank_bound (exampleMat r)
  have hr : (exampleMat r).rank = r := by
    have h := ENat.natCast_le_natCast.mp (lower.trans upper)
    have := example_rank_le r
    omega
  rw [hr] at upper
  exact ⟨exampleMat r, example_neg r, hr, le_antisymm upper lower⟩

end Sharpness
end QEP

theorem OMA.solution : type_of% @OMA.S_mo_118954_c2.main := by
  constructor
  · intro ι _ _ D _
    exact ⟨QEP.rank_bound D, QEP.small D⟩
  · exact QEP.sharp
