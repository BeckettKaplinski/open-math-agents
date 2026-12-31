import OMAStatements.S_mo_201517_c2

open Polynomial OMA.S_mo_201517_c2
open scoped Classical

namespace SymmetricGauss

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private lemma units_sum (f : F → ℂ) (h : f 0 = 0) :
    (∑ x : Fˣ, f x) = ∑ x : F, f x := by
  let e : Fˣ ↪ F := ⟨Units.val, Units.val_injective⟩
  change (∑ x : Fˣ, f (e x)) = _
  rw [← Finset.sum_map]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x _ hx
  by_cases hx0 : x = 0
  · exact hx0 ▸ h
  · exact False.elim (hx (Finset.mem_map.mpr ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩))

private lemma initial (ψ : AddChar F ℂ) (χ : MulChar F ℂ) :
    moment ψ 0 χ = if χ = 1 then C (Fintype.card Fˣ : ℂ) else 0 := by
  simp only [moment, symT, mul_one, ← map_sum]
  rw [units_sum (fun x => χ x) χ.map_zero]
  split_ifs with h
  · subst χ
    rw [MulChar.sum_one_eq_card_units]
  · rw [MulChar.sum_eq_zero_of_ne_one h, map_zero]

variable [Fintype (MulChar F ℂ)]

private lemma orthogonal (x y : Fˣ) :
    (∑ χ : MulChar F ℂ, χ⁻¹ x * χ y) =
      if y = x then (Fintype.card Fˣ : ℂ) else 0 := by
  simp only [MulChar.inv_apply', ← map_mul]
  split_ifs with h
  · subst y
    have hc := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F ℂ
    simp only [Nat.card_eq_fintype_card] at hc
    simp [hc]
  · have hne : (x : F)⁻¹ * (y : F) ≠ 1 := by
      intro he
      exact h (Units.ext ((inv_mul_eq_one₀ x.ne_zero).mp he).symm)
    obtain ⟨ρ, hρ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity F ℂ hne
    refine eq_zero_of_mul_eq_self_left hρ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective ρ) _ _ fun _ => rfl

/- 在乘法群上反演，保留多项式系数。 -/
private lemma inversion (f : Fˣ → ℂ[X]) (x : Fˣ) :
    C (Fintype.card Fˣ : ℂ) * f x =
      ∑ χ : MulChar F ℂ, C (χ⁻¹ x) * ∑ y : Fˣ, C (χ y) * f y := by
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, orthogonal]
  simp [apply_ite C, ite_mul]

private lemma gauss_expansion (ψ : AddChar F ℂ) (x : Fˣ) (r : ℕ) :
    C (Fintype.card Fˣ : ℂ) * C (ψ ((x : F) ^ r)) =
      ∑ ρ : MulChar F ℂ, C (ρ⁻¹ x ^ r) * C (gaussSum ρ ψ) := by
  have hg (ρ : MulChar F ℂ) :
      (∑ y : Fˣ, C (ρ y) * C (ψ y)) = C (gaussSum ρ ψ) := by
    simp only [← map_mul, ← map_sum, gaussSum]
    rw [units_sum (fun y => ρ y * ψ y) (by simp [MulChar.map_zero])]
  simpa only [Units.val_pow_eq_pow_val, map_pow, hg] using
    inversion (fun y => C (ψ y)) (x ^ r)

/- 插入 ψ(x^r) 对应于在特征群上按 ρ^r 平移，再以 Gauss 和为权求和。 -/
private lemma twisted (ψ : AddChar F ℂ) (r m : ℕ) (χ : MulChar F ℂ) :
    C (Fintype.card Fˣ : ℂ) *
      (∑ x : Fˣ, C (χ x) * (C (ψ ((x : F) ^ r)) * symT ψ x m)) =
    ∑ ρ : MulChar F ℂ, C (gaussSum ρ ψ) * moment ψ m (χ * (ρ ^ r)⁻¹) := by
  simp only [moment, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    _ = (C (Fintype.card Fˣ : ℂ) * C (ψ ((x : F) ^ r))) *
          (C (χ x) * symT ψ x m) := by ring
    _ = _ := by
      rw [gauss_expansion, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [MulChar.mul_apply, ← inv_pow, MulChar.pow_apply_coe, map_mul]
      ring

omit [Fintype F] [DecidableEq F] [Fintype (MulChar F ℂ)] in
private lemma sym_step (ψ : AddChar F ℂ) (x : Fˣ) (n : ℕ) :
    C (↑(n + 1) : ℂ) * symT ψ x (n + 1) =
      ∑ k : Fin (n + 1), X ^ k.val *
        (C (ψ ((x : F) ^ (k.val + 1))) * symT ψ x (n - k.val)) := by
  have hn : (↑(n + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [symT, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]

private lemma recurrence (ψ : AddChar F ℂ) (n : ℕ) (χ : MulChar F ℂ) :
    C ((Fintype.card Fˣ : ℂ) * ↑(n + 1)) * moment ψ (n + 1) χ =
      ∑ k : Fin (n + 1), X ^ k.val *
        ∑ ρ : MulChar F ℂ, C (gaussSum ρ ψ) *
          moment ψ (n - k.val) (χ * (ρ ^ (k.val + 1))⁻¹) := by
  simp_rw [← twisted]
  simp only [moment, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    _ = (C (Fintype.card Fˣ : ℂ) * C (χ x)) *
          (C (↑(n + 1) : ℂ) * symT ψ x (n + 1)) := by
      rw [map_mul, mul_mul_mul_comm]
    _ = _ := by
      rw [sym_step, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

private lemma coeff_recurrence (ψ : AddChar F ℂ) (n d : ℕ) (h : n ≤ d) (χ : MulChar F ℂ) :
    ((Fintype.card Fˣ : ℂ) * ↑(n + 1)) * (moment ψ (n + 1) χ).coeff d =
      ∑ k : Fin (n + 1), ∑ ρ : MulChar F ℂ, gaussSum ρ ψ *
        (moment ψ (n - k.val) (χ * (ρ ^ (k.val + 1))⁻¹)).coeff (d - k.val) := by
  have e := congrArg (fun p : ℂ[X] => p.coeff d) (recurrence ψ n χ)
  simp only [coeff_C_mul, finsetSum_coeff, coeff_X_pow_mul'] at e
  rw [e]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [if_pos ((Nat.le_of_lt_succ k.isLt).trans h)]

/- 正阶 m 的变换中，次数至少为 m 的系数全部消失。 -/
private lemma vanishing (ψ : AddChar F ℂ) (m d : ℕ) (hd : 0 < d) (hmd : m ≤ d)
    (χ : MulChar F ℂ) : (moment ψ m χ).coeff d = 0 := by
  induction m using Nat.strong_induction_on generalizing d χ with
  | h m ih =>
    cases m with
    | zero =>
      rw [initial]
      split_ifs <;> simp [hd.ne']
    | succ n =>
      have hn : (Fintype.card Fˣ : ℂ) * ↑(n + 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      apply mul_left_cancel₀ hn
      rw [coeff_recurrence ψ n d (by omega), mul_zero]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun ρ _ => ?_
      have hk := k.isLt
      rw [ih (n - k.val) (by omega) (d - k.val) (by omega) (by omega), mul_zero]

/- 在次数 n 处，卷积只剩最后一项。零阶初值筛出所有满足 ρ^(n+1) = χ 的特征。 -/
private lemma roots_formula (ψ : AddChar F ℂ) (n : ℕ) (χ : MulChar F ℂ) :
    (↑(n + 1) : ℂ) * (moment ψ (n + 1) χ).coeff n =
      ∑ ρ : MulChar F ℂ, if ρ ^ (n + 1) = χ then gaussSum ρ ψ else 0 := by
  have hc : (Fintype.card Fˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply mul_left_cancel₀ hc
  rw [← mul_assoc, coeff_recurrence ψ n n le_rfl, Finset.sum_eq_single (Fin.last n)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Fin.val_last, Nat.sub_self, initial]
    by_cases he : ρ ^ (n + 1) = χ
    · rw [if_pos (mul_inv_eq_one.mpr he.symm), if_pos he, coeff_C_zero, mul_comm]
    · rw [if_neg (mt mul_inv_eq_one.mp (Ne.symm he)), if_neg he, coeff_zero, mul_zero, mul_zero]
  · intro k _ hk
    have hlt : k.val < n := by
      have hne : k.val ≠ n := fun he => hk (Fin.ext he)
      have := k.isLt
      omega
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [vanishing ψ (n - k.val) (n - k.val) (by omega) le_rfl, mul_zero]
  · simp

private lemma recover (ψ : AddChar F ℂ) (n : ℕ) (hn : (Fintype.card Fˣ).Coprime (n + 1))
    (ρ : MulChar F ℂ) :
    (↑(n + 1) : ℂ) * (moment ψ (n + 1) (ρ ^ (n + 1))).coeff n = gaussSum ρ ψ := by
  have hc : (Nat.card (MulChar F ℂ)).Coprime (n + 1) := by
    rw [MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F ℂ, Nat.card_eq_fintype_card]
    exact hn
  have hinj : Function.Injective (fun χ : MulChar F ℂ => χ ^ (n + 1)) :=
    hc.pow_left_bijective.injective
  rw [roots_formula, Finset.sum_eq_single ρ]
  · simp
  · intro χ _ hχ
    exact if_neg (fun h => hχ (hinj h))
  · simp

end SymmetricGauss

open SymmetricGauss

theorem OMA.solution : type_of% @OMA.S_mo_201517_c2.main := by
  intro F _ _ _ ψ hψ
  let _ := Fintype.ofFinite (MulChar F ℂ)
  refine ⟨initial ψ, fun n x => inversion (fun y => symT ψ y n) x,
    recurrence ψ, roots_formula ψ, ?_⟩
  intro n hn ρ
  dsimp only
  rw [recover ψ n hn ρ]
  refine ⟨rfl, ?_⟩
  split_ifs with hρ
  · subst ρ
    rw [gaussSum_one_left hψ]
    simp
  · rw [star_gaussSum_eq]
    exact gaussSum_mul_gaussSum_eq_card hρ (AddChar.IsPrimitive.of_ne_one hψ)
