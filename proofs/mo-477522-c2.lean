import OMAStatements.S_mo_477522_c2
open Polynomial OMA.S_mo_477522_c2
open scoped ComplexOrder

namespace Count477522

private def NN (q : ℂ[X]) := ∀ k, 0 ≤ q.coeff k

private lemma nn_mul {p q : ℂ[X]} (hp : NN p) (hq : NN q) : NN (p*q) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (hq _)

private lemma expand_mul (p q : ℝ[X]) (x : ℝ) :
    expansion (p*q) x = expansion p x * expansion q x := by
  simp only [expansion, Polynomial.map_mul, mul_comp]
  ring

private lemma ofReal_apply (x : ℝ) : Complex.ofRealHom x = (x : ℂ) := rfl

private lemma nn_linear (r x : ℝ) : NN (expansion (X - C r) x) := by
  have e : expansion (X - C r) x = C (((x-r)^2 : ℝ) : ℂ) + X^2 := by
    simp only [expansion, Polynomial.map_sub, map_X, map_C, sub_comp, X_comp, C_comp,
      ofReal_apply, Complex.ofReal_pow, Complex.ofReal_sub, map_pow, map_sub]
    have hi : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linear_combination -X^2 * hi
  rw [e]
  intro k
  rw [coeff_add, coeff_C, coeff_X_pow]
  exact add_nonneg (by split ; exact Complex.zero_le_real.mpr (sq_nonneg _) ; exact le_rfl) (by split <;> simp)

private lemma nn_of_splits {p : ℝ[X]} (hp : p.Splits) (x : ℝ) : NN (expansion p x) := by
  rw [hp.eq_prod_roots]
  generalize p.roots = m
  induction m using Multiset.induction_on with
  | empty =>
    intro k
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, expansion, map_C, C_comp,
      ofReal_apply, ← map_mul, coeff_C]
    split
    · rw [← Complex.ofReal_mul]
      exact Complex.zero_le_real.mpr (mul_self_nonneg _)
    · exact le_rfl
  | @cons r m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, expand_mul]
    exact nn_mul (nn_linear r x) ih

private lemma eval_pos {q : ℂ[X]} (hn : q ≠ 0) (h : ∀ k ≤ q.natDegree, 0 ≤ q.coeff k)
    {t : ℝ} (ht : 0 < t) : 0 < q.eval (t : ℂ) := by
  rw [eval_eq_sum_range]
  have ht' := Complex.zero_lt_real.mpr ht
  refine Finset.sum_pos' (fun i hi => mul_nonneg (h i (Nat.le_of_lt_succ
    (Finset.mem_range.mp hi))) (pow_nonneg ht'.le _)) ?_
  refine ⟨q.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), mul_pos ?_ (pow_pos ht' _)⟩
  exact lt_of_le_of_ne (h _ le_rfl) (by rw [coeff_natDegree]; exact (leadingCoeff_ne_zero.mpr hn).symm)

private lemma expansion_ne {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) : expansion p x ≠ 0 := by
  have hq : p.map Complex.ofRealHom ≠ 0 := (Polynomial.map_ne_zero hp)
  unfold expansion
  dsimp only
  apply mul_ne_zero <;> rw [Ne, comp_eq_zero_iff] <;> intro h
  all_goals
    have e := congrArg (fun f : ℂ[X] => f.coeff 1) ((h.resolve_left hq).2)
    simp [coeff_C, Complex.I_ne_zero] at e

private lemma of_passes {p : ℝ[X]} (h : passes p) : p.Splits := by
  by_cases hp : p = 0
  · simp [hp]
  apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have he := (mem_roots (Polynomial.map_ne_zero hp : p.map Complex.ofRealHom ≠ 0)).mp hz
  change (p.map Complex.ofRealHom).eval z = 0 at he
  have hi : z.im = 0 := by
    by_contra hn
    have hpos := eval_pos (expansion_ne hp z.re) (h z.re) (abs_pos.mpr hn)
    apply hpos.ne'
    simp only [expansion, eval_mul, eval_comp, eval_add, eval_sub, eval_C, eval_X]
    rcases lt_or_gt_of_ne hn with hneg | hpos'
    · rw [abs_of_neg hneg, Complex.ofReal_neg, mul_neg, sub_neg_eq_add,
        mul_comm Complex.I, Complex.re_add_im, he, mul_zero]
    · rw [abs_of_pos hpos', mul_comm Complex.I, Complex.re_add_im, he, zero_mul]
  exact ⟨z.re, by simpa [hi] using Complex.re_add_im z⟩

private lemma chosen_coeff (a : ℕ → ℝ) (s : Finset ℕ) (k : ℕ) :
    (chosen a s).coeff k = if k ∈ s then a k else 0 := by
  simp [chosen, finsetSum_coeff]

private lemma chosen_support {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i ≤ n, 0 < a i)
    {s : Finset ℕ} (hs : s ⊆ Finset.range (n+1)) : (chosen a s).support = s := by
  ext k
  rw [mem_support_iff, chosen_coeff]
  split
  · next hk => simp [hk, (ha k (Nat.le_of_lt_succ (Finset.mem_range.mp (hs hk)))).ne']
  · next hk => simp [hk]

private def DenseCoeffs (p : ℝ[X]) : Prop :=
  (∀ k, 0 ≤ p.coeff k) ∧ ∃ l u : ℕ, l ≤ u ∧ ∀ k, 0 < p.coeff k ↔ l ≤ k ∧ k ≤ u

private lemma dense_step {p : ℝ[X]} (hp : DenseCoeffs p) {r : ℝ} (hr : r ≤ 0) :
    DenseCoeffs (p * (X - C r)) := by
  obtain ⟨h, l, u, hlu, he⟩ := hp
  rcases hr.eq_or_lt with rfl | hr
  · rw [map_zero, sub_zero]
    refine ⟨?_, l+1, u+1, by omega, ?_⟩
    · rintro (_|k)
      · simp
      · rw [coeff_mul_X]; exact h _
    · rintro (_|k)
      · simp
      · rw [coeff_mul_X, he]; omega
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      0 < a - b*r ↔ 0 < a ∨ 0 < b := by
    rcases hb.eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact iff_of_true (sub_pos.mpr ((mul_neg_of_pos_of_neg hpos hr).trans_le ha)) (.inr hpos)
  rw [mul_sub]
  have hx (k : ℕ) : 0 ≤ (p*X).coeff k := by
    cases k with
    | zero => simp
    | succ k => rw [coeff_mul_X]; exact h _
  refine ⟨fun k => ?_, l, u+1, by omega, fun k => ?_⟩
  · rw [coeff_sub, coeff_mul_C]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (h _) hr.le).trans (hx _))
  · rw [coeff_sub, coeff_mul_C, aux _ _ (hx _) (h _), he]
    cases k with
    | zero => rw [coeff_mul_X_zero]; simp
    | succ k => rw [coeff_mul_X, he]; omega

private lemma dense_prod (m : Multiset ℝ) (hm : ∀ r ∈ m, r ≤ 0) :
    DenseCoeffs (m.map (fun r => (X - C r : ℝ[X]))).prod := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    refine ⟨fun k => ?_, 0, 0, le_rfl, fun k => ?_⟩ <;> cases k <;> simp [coeff_one]
  | @cons r m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    exact dense_step (ih fun y hy => hm y (Multiset.mem_cons_of_mem hy)) (hm r (by simp))

private lemma interval {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i ≤ n, 0 < a i)
    {s : Finset ℕ} (hs : s ⊆ Finset.range (n+1)) (hne : s.Nonempty)
    (hp : (chosen a s).Splits) : ∃ l u : ℕ, l ≤ u ∧ u ≤ n ∧ s = Finset.Icc l u := by
  have pos (i) (hi : i ∈ s) := ha i (Nat.le_of_lt_succ (Finset.mem_range.mp (hs hi)))
  have hsupp := chosen_support ha hs
  have hn : chosen a s ≠ 0 := by
    intro h
    rw [h, support_zero] at hsupp
    exact hne.ne_empty hsupp.symm
  have hr (r) (h : r ∈ (chosen a s).roots) : r ≤ 0 := by
    by_contra! hpos
    have e := (mem_roots hn).mp h
    change (chosen a s).eval r = 0 at e
    rw [chosen, eval_finsetSum] at e
    refine (Finset.sum_pos (fun i hi => ?_) hne).ne' e
    rw [eval_mul, eval_C, eval_pow, eval_X]
    exact mul_pos (pos i hi) (pow_pos hpos _)
  obtain ⟨hnn, l, u, hlu, he⟩ := dense_prod _ hr
  have e : s = Finset.Icc l u := by
    rw [← hsupp]
    ext k
    rw [mem_support_iff, hp.eq_prod_roots, coeff_C_mul, mul_ne_zero_iff,
      and_iff_right (leadingCoeff_ne_zero.mpr hn), Finset.mem_Icc, ← he]
    exact ⟨fun h => lt_of_le_of_ne (hnn _) h.symm, fun h => h.ne'⟩
  refine ⟨l, u, hlu, ?_, e⟩
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (hs (e.symm ▸ Finset.mem_Icc.mpr ⟨hlu, le_rfl⟩)))

private lemma mem_blocks (n : ℕ) (s : Finset ℕ) :
    s ∈ blocks n ↔ ∃ l u : ℕ, l ≤ u ∧ u ≤ n ∧ s = Finset.Icc l u := by
  simp only [blocks, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨l,u,⟨⟨_,hu⟩,hl⟩,e⟩
    exact ⟨l,u,hl,by omega,e.symm⟩
  · rintro ⟨l,u,hl,hu,rfl⟩
    exact ⟨l,u,⟨⟨by omega,by omega⟩,hl⟩,rfl⟩

private lemma pass_iff (p : ℝ[X]) : passes p ↔ p.Splits :=
  ⟨of_passes, fun hp x k _ => nn_of_splits hp x k⟩

end Count477522

open Count477522

theorem OMA.solution : type_of% @OMA.S_mo_477522_c2.main := by
  classical
  intro n a ha hf
  let U := Finset.range (n+1)
  let S := U.powerset.filter (fun s => s.Nonempty ∧ (chosen a s).Splits)
  have sub {s} (h : s ∈ S) : s ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have inj : Set.InjOn (chosen a) (↑S) := by
    intro s hs t ht e
    rw [← chosen_support ha (sub hs), ← chosen_support ha (sub ht), e]
  have eq : S = (blocks n).filter (fun s => passes (chosen a s)) := by
    ext s
    simp only [S, Finset.mem_filter, Finset.mem_powerset, mem_blocks, pass_iff]
    constructor
    · rintro ⟨hs, hne, hp⟩
      exact ⟨interval ha hs hne hp, hp⟩
    · rintro ⟨⟨l,u,hl,hu,rfl⟩,hp⟩
      refine ⟨?_, ⟨l, Finset.mem_Icc.mpr ⟨le_rfl,hl⟩⟩,hp⟩
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hk).2.trans hu))
  have full : U ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ⟨0, Finset.mem_range.mpr (by omega)⟩, hf⟩
  change (S.image (chosen a)).card = 1 + ∑ s ∈ (blocks n).erase U, score (chosen a s)
  rw [Finset.card_image_iff.mpr inj, ← Finset.card_erase_add_one full, add_comm, eq,
    ← Finset.filter_erase]
  simp only [score, Finset.sum_boole, Nat.cast_id]
