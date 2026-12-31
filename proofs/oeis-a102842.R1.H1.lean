import OMAReductions.R_oeis_a102842_R1
/-!
We construct primitive permutation groups in each of the five degrees.
The affine action on a field of size q gives degree q. The action of
SL(2,q) on the projective line gives q + 1. For the middle degree we use
the projective space of a binary vector space of dimension a.

In each case the acting group has order smaller than half the factorial
of the degree. Passing to its permutation image preserves primitivity
and can only decrease the order.
-/

namespace PrimitiveRuns

open OMA.S_oeis_a102842

private theorem fourth_bound (n : ℕ) (hn : 13 ≤ n) : 2 * n ^ 4 < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h : (n + 1) ^ 3 ≤ n ^ 4 := calc
      (n + 1) ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ = 8 * n ^ 3 := by ring
      _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ 4 := by ring
    rw [Nat.factorial_succ, pow_succ, ← mul_assoc, mul_comm (n + 1) n.factorial]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_left 2 h).trans_lt ih) (by omega)

private theorem binary_bound (a : ℕ) (ha : 4 ≤ a) :
    2 * 2 ^ (a * a) < (2 ^ a - 1).factorial := by
  induction a, ha using Nat.le_induction with
  | base => decide +kernel
  | succ a ha ih =>
    have h : 16 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    exact calc
      2 * 2 ^ ((a + 1) * (a + 1)) ≤ 2 * 2 ^ (a * a + a * 3) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by nlinarith))
      _ = 2 * 2 ^ (a * a) * (2 ^ a) ^ 3 := by rw [pow_add, pow_mul 2 a 3, mul_assoc]
      _ < (2 ^ a - 1).factorial * (2 ^ a) ^ 3 :=
        Nat.mul_lt_mul_of_pos_right ih (by positivity)
      _ ≤ (2 ^ a - 1 + 3).factorial := by
        simpa only [Nat.sub_add_cancel (show 1 ≤ 2 ^ a by omega)] using
          (@Nat.factorial_mul_pow_le_factorial (2 ^ a - 1) 3)
      _ ≤ (2 ^ (a + 1) - 1).factorial := Nat.factorial_le (by rw [pow_succ]; omega)

-- Relabel the points and take the image, without requiring a faithful action.
private theorem from_action (G X : Type) [Group G] [MulAction G X] [Finite G] [Finite X]
    [MulAction.IsPreprimitive G X] (h : 2 * Nat.card G < (Nat.card X).factorial) :
    NonInsipid (Nat.card X) := by
  let e := Finite.equivFin X
  let ρ := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G X)
  let f : X →ₑ[ρ.rangeRestrict] Fin (Nat.card X) :=
    { toFun := e
      map_smul' := fun g x => by
        change e (g • x) = e (g • e.symm (e x))
        rw [e.symm_apply_apply] }
  have hs : 2 * Nat.card ρ.range < Nat.card (Equiv.Perm (Fin (Nat.card X))) := by
    rw [Nat.card_perm, Nat.card_fin]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2
      (Nat.card_le_card_of_surjective _ ρ.rangeRestrict_surjective)) h
  have : Nontrivial (Fin (Nat.card X)) := by
    apply Fin.nontrivial_iff_two_le.mpr
    by_contra! hn
    have hl := Nat.factorial_le (show Nat.card X ≤ 1 by omega)
    have hg : 0 < Nat.card G := Nat.card_pos
    rw [Nat.factorial_one] at hl
    omega
  refine ⟨ρ.range, MulAction.IsPreprimitive.of_surjective (f := f) e.surjective, ?_, ?_⟩
  · intro he
    rw [he, two_mul_nat_card_alternatingGroup] at hs
    exact (lt_irrefl _) hs
  · intro he
    rw [he, Subgroup.card_top] at hs
    omega

-- A nonconstant affine map is determined by its values at zero and one.
private theorem affine_case (K : Type) [Field K] [Fintype K] (h : 13 ≤ Nat.card K) :
    NonInsipid (Nat.card K) := by
  let G : Subgroup (Equiv.Perm K) :=
    { carrier := {g | ∃ u v : K, u ≠ 0 ∧ ∀ x, g x = u * x + v}
      one_mem' := ⟨1, 0, one_ne_zero, fun _ => by simp⟩
      mul_mem' := by
        rintro f g ⟨u, v, hu, hf⟩ ⟨s, t, hs, hg⟩
        refine ⟨u * s, u * t + v, mul_ne_zero hu hs, fun x => ?_⟩
        change f (g x) = _
        rw [hf, hg]
        ring
      inv_mem' := by
        rintro f ⟨u, v, hu, hf⟩
        refine ⟨u⁻¹, -(u⁻¹ * v), inv_ne_zero hu, fun x => ?_⟩
        apply f.injective
        change f (f.symm x) = _
        rw [f.apply_symm_apply, hf]
        simp only [mul_add, mul_neg, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
        ring }
  have : MulAction.IsPreprimitive G K := by
    apply MulAction.isPreprimitive_of_is_two_pretransitive
    rw [MulAction.is_two_pretransitive_iff]
    intro a b c d hab hcd
    let u := (c - d) / (a - b)
    have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hcd) (sub_ne_zero.mpr hab)
    let v := d - u * b
    let f : Equiv.Perm K :=
      { toFun := fun x => u * x + v
        invFun := fun y => (y - v) / u
        left_inv := fun x => by simp [hu]
        right_inv := fun y => by
          change u * ((y - v) / u) + v = y
          rw [mul_comm u, div_mul_cancel₀ _ hu, sub_add_cancel] }
    refine ⟨⟨f, u, v, hu, fun _ => rfl⟩, ?_, ?_⟩
    · change u * a + (d - u * b) = c
      have he : u * (a - b) = c - d := div_mul_cancel₀ _ (sub_ne_zero.mpr hab)
      linear_combination he
    · change u * b + (d - u * b) = d
      ring
  have hi : Function.Injective (fun g : G => (g.val 0, g.val 1)) := by
    intro f g hfg
    obtain ⟨u, v, _, hf⟩ := f.property
    obtain ⟨s, t, _, hg⟩ := g.property
    simp only [hf, hg, mul_zero, zero_add, mul_one, Prod.mk.injEq] at hfg
    have huv : u = s := add_right_cancel (hfg.1 ▸ hfg.2 : u + t = s + t)
    apply Subtype.ext
    ext x
    rw [hf, hg, huv, hfg.1]
  apply from_action G K
  apply lt_of_le_of_lt _ (fourth_bound _ h)
  apply Nat.mul_le_mul_left
  refine (Nat.card_le_card_of_injective _ hi).trans ?_
  rw [Nat.card_prod, ← sq]
  exact Nat.pow_le_pow_right (by omega) (by decide)

-- The matrix entries give a uniform bound for the order of SL.
private theorem projective_case (K : Type) [Field K] [Fintype K] (d : ℕ)
    (h : 2 * (Nat.card K) ^ (d * d) <
      (Nat.card (Projectivization K (Fin d → K))).factorial) :
    NonInsipid (Nat.card (Projectivization K (Fin d → K))) := by
  apply from_action (Matrix.SpecialLinearGroup (Fin d) K)
  let entries : Matrix.SpecialLinearGroup (Fin d) K → Fin d → Fin d → K :=
    fun g i j => g.val i j
  have hi : Function.Injective entries := by
    intro g g' he
    apply Subtype.ext
    ext i j
    exact congrFun (congrFun he i) j
  have hb := Nat.card_le_card_of_injective entries hi
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul] at hb
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hb) h

private theorem line_case (K : Type) [Field K] [Fintype K] (h : 13 ≤ Nat.card K) :
    NonInsipid (Nat.card K + 1) := by
  have hc := Projectivization.card_of_finrank_two K (Fin 2 → K) (by simp)
  rw [← hc]
  apply projective_case
  rw [hc]
  exact (fourth_bound _ h).trans_le (Nat.factorial_le (Nat.le_succ _))

private theorem binary_case (a : ℕ) (ha : 4 ≤ a) : NonInsipid (2 ^ a - 1) := by
  have hc := Projectivization.card (ZMod 2) (Fin a → ZMod 2)
  have h2 : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_fun, Nat.card_fin, h2, show 2 - 1 = (1 : ℕ) by rfl, mul_one] at hc
  rw [hc]
  apply projective_case
  rw [← hc, h2]
  exact binary_bound a ha

end PrimitiveRuns

open OMA.S_oeis_a102842 PrimitiveRuns

theorem OMA.solution : OMA.R_oeis_a102842_R1.H1 := by
  intro a ha hp j
  have h16 : 16 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have : Fact (2 ^ a - 3).Prime := ⟨hp⟩
  let K := ZMod (2 ^ a - 3)
  let L := GaloisField 2 a
  let _ : Fintype L := Fintype.ofFinite L
  have hk : Nat.card K = 2 ^ a - 3 := by
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card _
  have hl : Nat.card L = 2 ^ a := GaloisField.card 2 a (by omega)
  have hk' : 13 ≤ Nat.card K := by omega
  have hl' : 13 ≤ Nat.card L := by omega
  fin_cases j
  · simpa only [hk, Nat.add_zero, Fin.val_zero] using affine_case K hk'
  · simpa only [hk, Fin.val_one] using line_case K hk'
  · change NonInsipid (2 ^ a - 3 + 2)
    rw [show 2 ^ a - 3 + 2 = 2 ^ a - 1 by omega]
    exact binary_case a ha
  · change NonInsipid (2 ^ a - 3 + 3)
    rw [show 2 ^ a - 3 + 3 = Nat.card L by omega]
    exact affine_case L hl'
  · change NonInsipid (2 ^ a - 3 + 4)
    rw [show 2 ^ a - 3 + 4 = Nat.card L + 1 by omega]
    exact line_case L hl'
