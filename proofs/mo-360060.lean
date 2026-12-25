import OMAStatements.S_mo_360060
open OMA.S_mo_360060 MulOpposite Submodule LinearMap

lemma Q {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (f : Module.End K V) : ∃ g, f * g * f = f := by
  obtain ⟨s, h⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, e⟩ := s.exists_extend
  use g
  ext x
  have := congr(($h ⟨f x, x, rfl⟩).1)
  simpa [← e] using this

lemma P {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (f : Module.End K V) :
    ∃ g, f * g * f = f ∧ ∀ n, ∃ a, f ^ (n + 1) * g = a * f ^ n := by
  let W := range f
  let L n := ker (f ^ n)
  have N n (C : {C // C ≤ L n ∧ Disjoint C W}) : ∃ D : {C // C ≤ L (n + 1) ∧ Disjoint C W}, C.1 ≤ D ∧ L (n + 1) ≤ D.1 ⊔ W ⊓ L (n + 1) := by
    obtain ⟨D, c, d⟩ := (C.2.2.mono_right (inf_le_left : W ⊓ L (n + 1) ≤ W)).exists_isCompl
    have l : L n ≤ L (n + 1) := fun x h => by simp_all [L, pow_succ']
    refine ⟨⟨D ⊓ L (n + 1), inf_le_right, ?_⟩, le_inf c (C.2.1.trans l), ?_⟩
    · rw [disjoint_iff, inf_assoc, inf_comm (L _), d.inf_eq_bot]
    · rw [sup_comm, ← sup_inf_assoc_of_le _ inf_le_right, sup_comm, d.sup_eq_top, top_inf_eq]
  choose F a b using N
  let S n : {C // C ≤ L n ∧ Disjoint C W} := n.rec ⟨⊥, by simp⟩ F
  have m : Monotone fun n => (S n).1 := monotone_nat_of_le_succ fun n => a ..
  obtain ⟨C, c, d⟩ := (m.directed_le.disjoint_iSup_left.2 fun n => (S n).2.2).exists_isCompl
  let p : Module.End K V := W.projection C d.symm
  have i x : f x ∈ W := ⟨x, rfl⟩
  have k n x (h : x ∈ L n) : p x ∈ L n := by
    cases n
    · simp_all [L]
    · obtain ⟨u, v, w, q, rfl⟩ := mem_sup.1 (b _ (S _) h)
      rw [map_add, projection_apply_of_mem_right _ (c (mem_iSup_of_mem (p := fun n => (S n).1) (_ + 1) v)), projection_apply_of_mem_left _ q.1, zero_add]
      exact q.2
  obtain ⟨g, h⟩ := Q f
  have e x : f (g (p x)) = p x := by
    obtain ⟨y, e⟩ : p x ∈ W := projection_apply_mem ..
    rw [← e]
    exact congr($h y)
  have j x : p (f x) = f x := projection_apply_of_mem_left _ (i x)
  refine ⟨g * p, ?_, fun n => ?_⟩
  · ext x
    simpa [j] using e (f x)
  · obtain ⟨q, h⟩ := Q (f ^ n)
    use f ^ n * p * q
    ext x
    have := k n (q ((f ^ n) x) - x) (by simpa [L, sub_eq_zero] using congr($h x))
    simp_all [L, pow_succ, sub_eq_zero]

universe u
lemma Z {R : Type u} [Ring R] (s : R) (M : ModuleCat.{u} Rᵐᵒᵖ) (n : ℕ) : stage s M n = Set.range (op (s ^ n) • · : M → M) := by
  induction n with
  | zero => simp [stage]
  | succ n h =>
    rw [Nat.cast_succ, stage, Ordinal.limitRecOn_add_one, ← stage, h, ← Set.range_comp, pow_succ]
    simp [Function.comp_def, mul_smul]

abbrev K := ULift.{u} ℚ

def Y : Module.End K.{u} (ℕ → K.{u}) := funLeft _ _ Nat.succ

lemma y (n) (x : ℕ → K.{u}) (i) : (Y ^ n) x i = x (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n h => exact pow_succ' Y.{u} n ▸ (h _).trans (congrArg x (by omega))

lemma z (n) : (Y.{u} ^ (n + 1)) (Pi.single n 1) = 0 := by
  ext i
  simp [y, show i + (n + 1) ≠ n by omega]

-- The ring is End(V) for V of countably infinite dimension, which is not commutative and where the shift has infinite rank.
-- For every s there is g with s g s = s such that s^(n+1) g lies in R s^n for all n (a projection onto the range of s that
-- respects all kernels of s^n), so the divisibility chain of every module stops at the first infinite ordinal.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360060.main) := by
  intro H
  refine absurd ((H (Module.End K (ℕ → K))).1 ⟨Y, funLeft _ _ Nat.pred, fun h => ?_⟩ ⟨Y, fun n e => ?_⟩) fun ⟨s, h⟩ => ?_
  · simpa [Y] using congr($h (Pi.single 0 1) 0)
  · obtain ⟨x, h⟩ : Y ^ n ∈ _ := e.subset ⟨1, one_mul _⟩
    simpa [z, y] using congr($h (Pi.single n 1) 0)
  · obtain ⟨t, a, b⟩ := P s
    obtain ⟨M, h⟩ := h .omega0
    have w y : y ∈ stage s M .omega0 ↔ ∀ n : ℕ, ∃ x : M, op (s ^ n) • x = y := by
      rw [stage, Ordinal.limitRecOn_limit _ _ _ _ Ordinal.isSuccLimit_omega0]
      constructor
      · intro h n
        have := h n (Ordinal.natCast_lt_omega0 n)
        exact (Z s M n).subset this
      · intro h a ha
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
        exact (Z s M n).superset (h n)
    apply h
    conv_rhs => rw [stage, Ordinal.limitRecOn_add_one, ← stage]
    ext y
    simp only [Set.mem_image, w]
    constructor
    · refine fun h => ⟨op t • y, fun n => ?_, ?_⟩
      · obtain ⟨x, rfl⟩ := h (n + 1)
        obtain ⟨c, e⟩ := b n
        exact ⟨op c • x, by simp only [← mul_smul, ← op_mul, e]⟩
      · obtain ⟨x, rfl⟩ := h 1
        simp only [← mul_smul, ← op_mul, pow_one, a]
    · rintro ⟨x, h, rfl⟩ n
      obtain ⟨z, rfl⟩ := h n
      exact ⟨op s • z, by simp only [← mul_smul, ← op_mul, ← pow_succ, ← pow_succ']⟩
