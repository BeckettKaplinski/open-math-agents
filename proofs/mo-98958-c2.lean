import OMAStatements.S_mo_98958_c2

open OMA.S_mo_98958_c2 Matrix Polynomial

namespace CayleyCosets

variable {n : ℕ} [NeZero n]

/- 邻接矩阵在加法特征标基下为对角矩阵。 -/
private theorem singular_iff (S : Finset (ZMod n)) :
    (Matrix.of fun g h : ZMod n => if h - g ∈ S then (1 : ℂ) else 0).det = 0 ↔
      ∃ χ : AddChar (ZMod n) ℂ, ∑ s ∈ S, χ s = 0 := by
  classical
  let A := Matrix.of fun g h : ZMod n => if h - g ∈ S then (1 : ℂ) else 0
  have heig (χ : AddChar (ZMod n) ℂ) :
      A *ᵥ (⇑χ) = (∑ s ∈ S, χ s) • (⇑χ) := by
    funext g
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    change (∑ h : ZMod n, (if h - g ∈ S then (1 : ℂ) else 0) * χ h) = _
    calc
      _ = ∑ s : ZMod n, if s ∈ S then χ s * χ g else 0 := by
        refine Fintype.sum_equiv (Equiv.subRight g) _ _ fun h => ?_
        change _ = if h - g ∈ S then χ (h - g) * χ g else 0
        rw [ite_mul, one_mul, zero_mul, ← χ.map_add_eq_mul, sub_add_cancel]
      _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  change A.det = 0 ↔ _
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hz⟩
    by_contra! hn
    let B := AddChar.complexBasis (ZMod n)
    have hrepr : (∑ χ : AddChar (ZMod n) ℂ, B.repr v χ • (⇑χ)) = v := by
      simpa only [AddChar.complexBasis_apply] using (AddChar.complexBasis (ZMod n)).sum_repr v
    rw [← hrepr, Matrix.mulVec_sum] at hz
    simp only [Matrix.mulVec_smul, heig, smul_smul] at hz
    have hc := (Fintype.linearIndependent_iff.mp (AddChar.linearIndependent (ZMod n) ℂ))
      (fun χ => B.repr v χ * ∑ s ∈ S, χ s) hz
    apply hv
    rw [← hrepr]
    exact Finset.sum_eq_zero fun χ _ => by
      rw [(mul_eq_zero.mp (hc χ)).resolve_right (hn χ), zero_smul]
  · rintro ⟨χ, hχ⟩
    exact ⟨⇑χ, AddChar.coe_ne_zero χ, by rw [heig, hχ, zero_smul]⟩

variable {Q : Type} [AddCommGroup Q]

private def charKernel (χ : AddChar Q ℂ) : AddSubgroup Q where
  carrier := {x | χ x = 1}
  zero_mem' := χ.map_zero_eq_one
  add_mem' := by
    intro x y hx hy
    change χ x = 1 at hx
    change χ y = 1 at hy
    change χ (x + y) = 1
    rw [χ.map_add_eq_mul, hx, hy, one_mul]
  neg_mem' := by
    intro x hx
    change χ x = 1 at hx
    change χ (-x) = 1
    rw [χ.map_neg_eq_inv, hx, inv_one]

/- 核相同的特征标在 1 上的值具有相同的阶，因而在 ℚ 上有相同的最小多项式。 -/
private theorem vanish_same_kernel (S : Finset (ZMod n)) (χ ψ : AddChar (ZMod n) ℂ)
    (he : ∀ x, χ x = 1 ↔ ψ x = 1) (hz : ∑ s ∈ S, χ s = 0) :
    ∑ s ∈ S, ψ s = 0 := by
  have pow (φ : AddChar (ZMod n) ℂ) (k : ℕ) : φ 1 ^ k = φ (k : ZMod n) := by
    rw [← φ.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  have hp (k : ℕ) : χ 1 ^ k = 1 ↔ ψ 1 ^ k = 1 := by rw [pow, pow, he]
  have hχ : χ 1 ^ n = 1 := by rw [pow, ZMod.natCast_self, χ.map_zero_eq_one]
  obtain ⟨d, hd, hroot⟩ := IsPrimitiveRoot.exists_pos hχ (NeZero.ne n)
  have hroot' : IsPrimitiveRoot (ψ 1) d :=
    ⟨(hp d).mp hroot.pow_eq_one, fun k hk => hroot.dvd_of_pow_eq_one k ((hp k).mpr hk)⟩
  have hmin : minpoly ℚ (χ 1) = minpoly ℚ (ψ 1) :=
    (cyclotomic_eq_minpoly_rat hroot hd).symm.trans (cyclotomic_eq_minpoly_rat hroot' hd)
  let P : ℚ[X] := ∑ s ∈ S, X ^ s.val
  have ev (φ : AddChar (ZMod n) ℂ) : aeval (φ 1) P = ∑ s ∈ S, φ s := by
    simp only [P, map_sum, map_pow, aeval_X, pow, ZMod.natCast_zmod_val]
  have hdvd := minpoly.dvd ℚ (χ 1) ((ev χ).trans hz)
  rw [hmin] at hdvd
  obtain ⟨p, h⟩ := hdvd
  rw [← ev ψ, h, map_mul, minpoly.aeval, zero_mul]

/- 非单射特征标的各个非空纤维都是其非平凡核的陪集。 -/
private theorem fiber_function [Fintype Q] (ψ : AddChar Q ℂ)
    (hψ : ¬ Function.Injective ψ) (F : ℂ → ℚ) :
    (fun x => F (ψ x)) ∈ cosetSpan Q := by
  classical
  have hk : charKernel ψ ≠ ⊥ := by
    intro h
    apply hψ
    rw [AddChar.injective_iff]
    intro x hx
    have hm : x ∈ charKernel ψ := hx
    rwa [h, AddSubgroup.mem_bot] at hm
  let I := Finset.univ.image (⇑ψ)
  have heq : (fun x => F (ψ x)) =
      ∑ y ∈ I, F y • (fun x => if ψ x = y then (1 : ℚ) else 0) := by
    funext x
    have hx : ψ x ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, if_pos hx]
  rw [heq]
  refine (cosetSpan Q).sum_mem fun y hy => (cosetSpan Q).smul_mem (F y) ?_
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
  apply Submodule.subset_span
  refine ⟨charKernel ψ, hk, a, ?_⟩
  funext x
  have h : x - a ∈ charKernel ψ ↔ ψ x = ψ a := by
    change ψ (x - a) = 1 ↔ _
    rw [ψ.map_sub_eq_div, div_eq_one_iff_eq (ψ.val_isUnit a).ne_zero]
  simp only [h]

/- 在商群上作 Fourier 反演。选取将 |Q| 映到 1 的有理线性泛函，
   可以直接得到有理系数的陪集分解。 -/
omit [NeZero n] in
private theorem counts_mem [Fintype Q] (π : ZMod n →+ Q) (S : Finset (ZMod n))
    (hz : ∀ ψ : AddChar Q ℂ, Function.Injective ψ → ∑ s ∈ S, ψ (π s) = 0) :
    fiberCounts π S ∈ cosetSpan Q := by
  classical
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℚ
    (show (Fintype.card Q : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let term (ψ : AddChar Q ℂ) (x : Q) := L ((∑ s ∈ S, ψ (π s)) / ψ x)
  have heq : fiberCounts π S = ∑ ψ : AddChar Q ℂ, term ψ := by
    funext x
    rw [Fintype.sum_apply]
    simp only [term, Finset.sum_div, ← AddChar.map_sub_eq_div]
    rw [← map_sum, Finset.sum_comm (s := Finset.univ), map_sum]
    simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, apply_ite L, hL, map_zero, fiberCounts]
  rw [heq]
  refine (cosetSpan Q).sum_mem fun ψ _ => ?_
  by_cases hψ : Function.Injective ψ
  · have ht : term ψ = 0 := by
      funext x
      simp [term, hz ψ hψ]
    rw [ht]
    exact (cosetSpan Q).zero_mem
  · exact fiber_function ψ hψ (fun z => L ((∑ s ∈ S, ψ (π s)) / z))

/- 反向用平移消去每个非平凡陪集在单射特征标上的和。 -/
private theorem span_vanish [Fintype Q] (ψ : AddChar Q ℂ) (hψ : Function.Injective ψ)
    (f : Q → ℚ) (hf : f ∈ cosetSpan Q) : ∑ x, (f x : ℂ) * ψ x = 0 := by
  classical
  unfold cosetSpan at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨H, hH, a, ha⟩ := hf
    obtain ⟨t, ht⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hH
    have hne : ψ t ≠ 1 := by
      intro he
      exact ht (Subtype.ext (hψ (he.trans ψ.map_zero_eq_one.symm)))
    have per (x : Q) : f (x + t) = f x := by
      have h : x + t - a ∈ H ↔ x - a ∈ H := by
        rw [add_sub_right_comm]
        exact ⟨fun h => by simpa using H.sub_mem h t.property, fun h => H.add_mem h t.property⟩
      simp only [ha, h]
    let T := ∑ x, (f x : ℂ) * ψ x
    have hT : T * ψ t = T := by
      unfold T
      rw [Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.addRight (t : Q)) _ _ fun x => ?_
      change _ = (f (x + t) : ℂ) * ψ (x + t)
      rw [per, ψ.map_add_eq_mul, mul_assoc]
    have hzero : T * (ψ t - 1) = 0 := by rw [mul_sub, hT, mul_one, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne)
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib, hf, hg, add_zero]
  | smul r f _ hf =>
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum, hf, mul_zero]

/- 每个有限循环商群都有单射特征标。 -/
private theorem faithful [Finite Q] (hc : IsAddCyclic Q) :
    ∃ ψ : AddChar Q ℂ, Function.Injective ψ := by
  let : NeZero (Nat.card Q) := ⟨Nat.card_pos.ne'⟩
  let e := (zmodAddCyclicAddEquiv hc).symm
  exact ⟨ZMod.stdAddChar.compAddMonoidHom e.toAddMonoidHom,
    ZMod.injective_stdAddChar.comp e.injective⟩

omit [NeZero n] in
private theorem sum_counts [Fintype Q] (π : ZMod n →+ Q) (S : Finset (ZMod n))
    (ψ : AddChar Q ℂ) :
    (∑ x, (fiberCounts π S x : ℂ) * ψ x) = ∑ s ∈ S, ψ (π s) := by
  classical
  simp only [fiberCounts, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (π s)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

end CayleyCosets

open CayleyCosets

theorem OMA.solution : type_of% @OMA.S_mo_98958_c2.main := by
  classical
  intro n hn S hS
  rw [singular_iff]
  constructor
  · rintro ⟨χ, hχ⟩
    let K := charKernel χ
    have hK : K < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro he
      have hu (x : ZMod n) : χ x = 1 := show x ∈ K from he.symm ▸ AddSubgroup.mem_top x
      have hcard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
      exact hcard (by simpa [hu] using hχ)
    refine ⟨K, hK, ?_⟩
    let := Fintype.ofFinite (ZMod n ⧸ K)
    apply counts_mem
    intro ψ hψ
    apply vanish_same_kernel S χ (ψ.compAddMonoidHom (QuotientAddGroup.mk' K)) _ hχ
    intro x
    change x ∈ K ↔ ψ (QuotientAddGroup.mk' K x) = 1
    rw [← ψ.map_zero_eq_one, hψ.eq_iff, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
  · rintro ⟨K, _, hK⟩
    let := Fintype.ofFinite (ZMod n ⧸ K)
    let π := QuotientAddGroup.mk' K
    obtain ⟨ψ, hψ⟩ := faithful (isAddCyclic_of_surjective π (QuotientAddGroup.mk'_surjective K))
    refine ⟨ψ.compAddMonoidHom π, ?_⟩
    exact (sum_counts π S ψ).symm.trans (span_vanish ψ hψ _ hK)
