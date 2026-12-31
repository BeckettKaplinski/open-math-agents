import OMAStatements.S_mo_409519
import Mathlib
-- Problem: mo-409519
-- Credit: @apullin
-- Idea: the boundaries are the cochains whose rows -2 and -1 vanish. The invariant is unbounded on real configurations, so no
-- polynomial kills it and its powers are linearly independent; this is transported to the quotient by LinearIndependent.of_comp.

open OMA.S_mo_409519

theorem reg : invariant ∈ functions := by
  have d i j : (fun x : Base => x.val i - x.val j) ∈ functions :=
    sub_mem (Algebra.subset_adjoin (.inl ⟨i, rfl⟩)) (Algebra.subset_adjoin (.inl ⟨j, rfl⟩))
  have e i j : (fun x : Base => (x.val i - x.val j)⁻¹) ∈ functions := Algebra.subset_adjoin (.inr ⟨(i, j), rfl⟩)
  convert sum_mem (t := Finset.univ) fun (σ : Perm) _ => pow_mem (mul_mem (mul_mem (d (σ 0) (σ 1)) (d (σ 2) (σ 3))) (mul_mem (e (σ 0) (σ 2)) (e (σ 1) (σ 3)))) 2
  ext
  simp [invariant, term, div_eq_mul_inv, mul_comm]

theorem inf : (Set.range invariant).Infinite := by
  intro h
  have ⟨B, b⟩ := (h.image Complex.re).bddAbove
  obtain ⟨t, u, v⟩ : ∃ t, 1 < t ∧ B < t := ⟨B ^ 2 + 2, by nlinarith, by nlinarith⟩
  let x : Base := ⟨fun i => (![0, t, 1, t + 1, t + 2, t + 3] i : ℝ), Complex.ofReal_injective.comp fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at * <;> linarith⟩
  have p σ : 0 ≤ (term x σ).re := by
    simp only [term, x]
    norm_cast
    positivity
  have q : (term x 1).re = (t * t) ^ 2 := by
    simp [term, x]
    norm_cast
  have := b ⟨_, ⟨x, rfl⟩, rfl⟩
  have := Finset.single_le_sum (fun σ _ => p σ) (Finset.mem_univ 1)
  have : t < t * t := by nlinarith
  simp only [invariant, Complex.re_sum] at *
  nlinarith

theorem fr (x y : Base) (A : Two) (σ : Perm) (h : changeFrame x y A σ) : invariant x = invariant y := by
  have ⟨a, h⟩ := h
  have e i j : y.val (σ i) - y.val (σ j) = A.det * (x.val i - x.val j) / (denominator A (x.val i) * denominator A (x.val j)) := by
    rw [eq_div_iff (mul_ne_zero (h i).1 (h j).1), Matrix.det_fin_two]
    have p := (h i).2
    have q := (h j).2
    unfold denominator at *
    grind
  refine Fintype.sum_equiv (.mulLeft σ) _ _ fun τ => ?_
  have p := sub_ne_zero.2 (x.2.ne (τ.injective.ne (show (0 : Fin 6) ≠ 2 by decide)))
  have q := sub_ne_zero.2 (x.2.ne (τ.injective.ne (show (1 : Fin 6) ≠ 3 by decide)))
  simp only [term, Equiv.coe_mulLeft, Equiv.Perm.mul_apply, e]
  have d i := (h i).1
  congr 1
  field_simp [d]

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_409519.main := by
  have k w : w ∈ LinearMap.ker project ↔ ∀ n, -3 < n → n < 0 → w.2 n = 0 := by
    refine ⟨fun h n _ _ => ?_, fun h => ?_⟩
    · obtain rfl | rfl : n = -2 ∨ n = -1 := by omega
      · exact funext₂ fun j x => congr($h x 0 j)
      · exact funext₂ fun j x => congr($h x 1 j)
    · ext x i j
      exact congr($(h (i - 2) (by omega) (by omega)) j x)
  have b : boundaries = regular ⊓ LinearMap.ker project := by
    refine le_antisymm (sup_le (fun w ⟨a, h⟩ => ⟨a, (k w).2 fun n _ i => (h n i).2⟩) fun w ⟨a, h⟩ => ⟨a, (k w).2 fun n i _ => (h n).2 i⟩) fun w ⟨a, h⟩ => ?_
    have f (p : ℤ → Prop) [DecidablePred p] : (w.1.filter p, w.2.filter p) ∈ regular := fun n i => by
      simp only [Finsupp.filter_apply]
      split_ifs
      exacts [a n i, ⟨zero_mem _, zero_mem _⟩]
    exact Submodule.mem_sup.2 ⟨_, ⟨f (0 ≤ ·), fun n h => by simp [h.not_ge]⟩, _, ⟨f (¬0 ≤ ·), fun n => ⟨fun i => by simp [i.le], fun i => by simpa [Finsupp.filter_apply] using (k w).1 h n i⟩⟩, Prod.ext (Finsupp.filter_add_filter_not ..) (Finsupp.filter_add_filter_not ..)⟩
  have m (M : Base → Two) : (∃ w ∈ cocycles, project w = M) ↔ (∀ i j, (fun x => M x i j) ∈ functions) ∧
      ∀ x y A σ, changeFrame x y A σ → M y * A = A * M x := by
    refine ⟨fun ⟨w, ⟨r, d⟩, e⟩ => e ▸ ⟨fun i j => (r _ j).2, d⟩, fun ⟨r, d⟩ => ?_⟩
    have p : project (0, .single (-2) (fun j x => M x 0 j) + .single (-1) fun j x => M x 1 j) = M := by
      ext x i j
      fin_cases i <;> simp [project, Finsupp.single_apply]
    refine ⟨_, ⟨fun n j => ⟨zero_mem _, ?_⟩, fun x y A σ h => by rw [p]; exact d x y A σ h⟩, p⟩
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    apply add_mem <;> split_ifs
    exacts [r 0 j, zero_mem _, r 1 j, zero_mem _]
  choose c h p using fun n : ℕ => (m fun x => invariant x ^ n • 1).2 ⟨fun i j => mul_mem (pow_mem reg n) (algebraMap_mem _ ((1 : Two) i j)), fun x y A σ h => by simp [fr x y A σ h]⟩
  have l : LinearIndependent ℂ fun n => boundaries.mkQ (c n) := by
    have z := (Polynomial.basisMonomials ℂ).linearIndependent.map' (Polynomial.aeval invariant).toLinearMap (LinearMap.ker_eq_bot'.2 fun q h => Polynomial.eq_zero_of_infinite_isRoot q (inf.mono (by rintro _ ⟨x, rfl⟩; simpa [Polynomial.aeval_fn_apply] using congr($h x))))
    let f := (((Matrix.entryLinearMap ℂ ℂ 0 0).compLeft Base) ∘ₗ boundaries.liftQ project (b.trans_le inf_le_right))
    have e : f ∘ (fun n => boundaries.mkQ (c n)) = Polynomial.aeval invariant ∘ Polynomial.basisMonomials ℂ := by
      ext
      simp [f, p]
    exact .of_comp f (e ▸ z)
  have v : LinearIndependent ℂ fun n => (⟨_, c n, h n, rfl⟩ : H1) := .of_comp H1.subtype l
  exact ⟨b, m, reg, inf, fr, ⟨c, fun n => ⟨h n, congrFun (p n)⟩, l⟩, ⟨_, 0, v.ne_zero 0⟩, fun _ => have := v.finite; not_finite ℕ⟩
