import OMAStatements.S_mo_294278_c2
open OMA.S_mo_294278_c2
open scoped RealInnerProductSpace

namespace Parabolic
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def flipRoot (a z : E) := z - pairing z a • a

lemma flip_dot {a : E} (ha : a ≠ 0) (z : E) :
    ⟪flipRoot a z, a⟫ = -⟪z, a⟫ := by
  have h : ⟪a, a⟫ ≠ 0 := (real_inner_self_pos.mpr ha).ne'
  rw [flipRoot, inner_sub_left, real_inner_smul_left, pairing, div_mul_cancel₀ _ h]
  ring

lemma flip_twice {a : E} (ha : a ≠ 0) (z : E) :
    flipRoot a (flipRoot a z) = z := by
  have h : pairing (flipRoot a z) a = -pairing z a := by
    unfold pairing
    rw [flip_dot ha, mul_neg, neg_div]
  change flipRoot a z - pairing (flipRoot a z) a • a = z
  rw [h, neg_smul, sub_neg_eq_add, flipRoot, sub_add_cancel]

noncomputable def coeff (S : Finset E) (a : E) :=
  ∑ z ∈ S, ⟪z, a⟫ ^ 2 / ⟪a, a⟫

variable {S : Finset E}

lemma coeff_pos {a : E} (ha : a ≠ 0) (haS : a ∈ S) : 0 < coeff S a := by
  have h := real_inner_self_pos.mpr ha
  exact Finset.sum_pos' (fun z _ => div_nonneg (sq_nonneg _) h.le)
    ⟨a, haS, div_pos (pow_pos h _) h⟩

/-- Reflection symmetry makes every root an eigenvector of the sum of
the rank-one operators associated to the roots. -/
lemma eigen {a : E} (ha : a ≠ 0) (hs : ∀ z ∈ S, flipRoot a z ∈ S) (x : E) :
    ∑ z ∈ S, ⟪x, z⟫ * ⟪z, a⟫ = coeff S a * ⟪x, a⟫ := by
  let f := fun z : E => ⟪x, z⟫ * ⟪z, a⟫
  have reindex : ∑ z ∈ S, f (flipRoot a z) = ∑ z ∈ S, f z :=
    Finset.sum_nbij' (flipRoot a) (flipRoot a) hs hs
      (fun z _ => flip_twice ha z) (fun z _ => flip_twice ha z) (fun _ _ => rfl)
  have h : ∑ z ∈ S, (f z + f (flipRoot a z)) = 2 * (coeff S a * ⟪x, a⟫) := by
    rw [coeff, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp [f]
    rw [flip_dot ha, flipRoot, inner_sub_right, real_inner_smul_right, pairing]
    ring
  rw [Finset.sum_add_distrib, reindex] at h
  change ∑ z ∈ S, f z = _
  linarith

noncomputable def proj (S : Finset E) (x : E) :=
  ∑ z ∈ S, (⟪x, z⟫ / coeff S z) • z

lemma proj_dot (hn : ∀ z ∈ S, z ≠ 0) (hs : ∀ a ∈ S, ∀ z ∈ S, flipRoot a z ∈ S)
    (x : E) {a : E} (ha : a ∈ S) : ⟪proj S x, a⟫ = ⟪x, a⟫ := by
  have ev := fun z hz => eigen (hn z hz) (hs z hz)
  apply mul_left_cancel₀ (coeff_pos (hn a ha) ha).ne'
  rw [proj, sum_inner, Finset.mul_sum, ← ev a ha x]
  refine Finset.sum_congr rfl fun z hz => ?_
  have eq : coeff S a * ⟪z, a⟫ = coeff S z * ⟪z, a⟫ := by
    rw [← ev a ha z, real_inner_comm a z, ← ev z hz a]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [real_inner_comm w z, real_inner_comm a w, mul_comm]
  rw [real_inner_smul_left, mul_left_comm, eq, ← mul_assoc,
    div_mul_cancel₀ _ (coeff_pos (hn z hz) hz).ne']

lemma product_nonneg {x u a : E} (hi : ∃ k : ℤ, pairing x a = k)
    (hm : pairing u a = 0 ∨ pairing u a = 1 ∨ pairing u a = -1)
    (ha : a ≠ 0) : 0 ≤ ⟪x, a⟫ * ⟪x + u, a⟫ := by
  obtain ⟨k, hk⟩ := hi
  have h := real_inner_self_pos.mpr ha
  have hu : -1 ≤ pairing u a ∧ pairing u a ≤ 1 := by
    rcases hm with e | e | e <;> rw [e] <;> norm_num
  unfold pairing at hk hu
  have hx := (div_eq_iff h.ne').mp hk
  have hl := (le_div_iff₀ h).mp hu.1
  have hr := (div_le_iff₀ h).mp hu.2
  rw [inner_add_left]
  rcases lt_trichotomy k 0 with neg | zero | pos
  · have kn : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have := mul_le_mul_of_nonneg_right kn h.le
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · rw [zero, Int.cast_zero, zero_mul] at hx
    rw [show ⟪x, a⟫ = 0 by linarith, zero_mul]
  · have kp : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have := mul_le_mul_of_nonneg_right kp h.le
    exact mul_nonneg (by linarith) (by linarith)

end Parabolic

open Parabolic

theorem OMA.solution : type_of% @OMA.S_mo_294278_c2.main := by
  classical
  intro E _ _ n R b H I u hu hm j
  let U := Submodule.span ℝ (b '' I)
  let S := R.filter (· ∈ U)
  let x := b j
  have hx : x ∈ R := H.simple j
  by_cases hxU : x ∈ U
  · have hp : ∀ i, 0 ≤ b.repr x i := by
      intro i
      rw [show x = b j from rfl, b.repr_self, Finsupp.single_apply]
      split <;> norm_num
    rcases hm x hx hxU hp with e | e <;> change -2 < pairing u x <;> rw [e] <;> norm_num
  have mem : ∀ a, a ∈ S ↔ a ∈ R ∧ a ∈ U := fun _ => Finset.mem_filter
  have hn : ∀ a ∈ S, a ≠ 0 := fun a ha => H.nonzero a ((mem a).mp ha).1
  have hs : ∀ a ∈ S, ∀ z ∈ S, flipRoot a z ∈ S := by
    intro a ha z hz
    obtain ⟨ar, au⟩ := (mem a).mp ha
    obtain ⟨zr, zu⟩ := (mem z).mp hz
    exact (mem _).mpr ⟨H.reflect a ar z zr, U.sub_mem zu (U.smul_mem _ au)⟩
  have small : ∀ a ∈ S, pairing u a = 0 ∨ pairing u a = 1 ∨ pairing u a = -1 := by
    intro a ha
    obtain ⟨ar, au⟩ := (mem a).mp ha
    rcases H.signs a ar with hp | hp
    · exact (hm a ar au hp).imp_right Or.inl
    have hneg : -a ∈ R := by
      have e : flipRoot a a = -a := by
        have he : pairing a a = 2 := by
          rw [pairing, mul_div_cancel_right₀ _ (real_inner_self_pos.mpr (hn a ha)).ne']
        rw [flipRoot, he, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
      rw [← e]
      exact H.reflect a ar a ar
    have h := hm (-a) hneg (U.neg_mem au) (by
      intro i
      simpa using hp i)
    have e : pairing u (-a) = -pairing u a := by
      simp [pairing, inner_neg_right, neg_div]
    rw [e] at h
    rcases h with h | h
    · left; linarith
    · right; right; linarith
  have pU : proj S x ∈ U :=
    U.sum_mem fun a ha => U.smul_mem _ ((mem a).mp ha).2
  have ortho : ∀ y ∈ U, ⟪x - proj S x, y⟫ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem a ha =>
      have ar : a ∈ R := by
        obtain ⟨i, _, rfl⟩ := ha
        exact H.simple i
      rw [inner_sub_left, proj_dot hn hs x ((mem a).mpr ⟨ar, Submodule.subset_span ha⟩),
        sub_self]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul r a _ ha => rw [real_inner_smul_right, ha, mul_zero]
  have hproj : 0 ≤ ⟪proj S x, x + u⟫ := by
    rw [proj, sum_inner]
    refine Finset.sum_nonneg fun a ha => ?_
    rw [real_inner_smul_left, real_inner_comm (x + u) a, div_mul_eq_mul_div]
    exact div_nonneg (product_nonneg (H.integral a ((mem a).mp ha).1 x hx)
      (small a ha) (hn a ha)) (coeff_pos (hn a ha) ha).le
  have hr : 0 < ⟪x - proj S x, x - proj S x⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (fun e => hxU (e.symm ▸ pU)))
  rw [inner_sub_right, ortho _ pU, sub_zero] at hr
  have h : 0 < ⟪x, x + u⟫ := by
    have he : 0 < ⟪x - proj S x, x + u⟫ := by
      rw [inner_add_right, ortho _ hu, add_zero]
      exact hr
    rw [inner_sub_left] at he
    linarith
  rw [inner_add_right, real_inner_comm u x] at h
  change -2 < 2 * ⟪u, x⟫ / ⟪x, x⟫
  exact (lt_div_iff₀ (real_inner_self_pos.mpr (H.nonzero x hx))).mpr (by linarith)
