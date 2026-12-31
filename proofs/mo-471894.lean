import OMAStatements.S_mo_471894
import Mathlib.Tactic
open OMA.S_mo_471894

-- v translates the hand-made rationals to ℚ, V is the dictionary for simp
def v (a : Q) : ℚ := a.num / a.den

@[simp] lemma V : (∀ n, v (qOfInt n) = n) ∧ (∀ n d h, v (qOfNatPair n d h) = n / d) ∧ (∀ a, v (qNeg a) = -v a) ∧
    ∀ a b, v (qAdd a b) = v a + v b ∧ v (qMul a b) = v a * v b ∧ (qEq a b ↔ v a = v b) ∧ (qLe a b ↔ v a ≤ v b) ∧ (qLt a b ↔ v a < v b) := by
  and_intros <;> intros <;> and_intros <;> simp [v, qOfInt, qOfNatPair, qNeg, qAdd, qMul, qEq, qLe, qLt, neg_div, div_add_div, div_mul_div_comm, div_eq_div_iff, div_le_div_iff₀, div_lt_div_iff₀, Q.den_pos, (Q.den_pos _).ne', mul_comm] <;> norm_cast

-- congruence by p ↦ s p + (x, y) with s = ±1
lemma C {A B : QPt → Prop} (s x y : Q) (hs : v s * v s = 1)
    (h : ∀ p, A p → B (qAdd (qMul s p.1) x, qAdd (qMul s p.2) y))
    (g : ∀ p, B p → A (qMul s (qSub p.1 x), qMul s (qSub p.2 y))) : IsCongruent A B := by
  refine ⟨_, ⟨fun p q => ?_, fun p => ⟨(qMul s (qSub p.1 x), qMul s (qSub p.2 y)), ?_⟩⟩, h, fun p hp => ⟨_, g p hp, ?_⟩⟩ <;>
  simp [dist2, qSub] <;> grind

-- non-congruence: p, q in A are further apart than any two points of B
lemma S {A B : QPt → Prop} (p q : QPt) (X Y : ℚ) (hp : A p) (hq : A q)
    (h : ∀ x y, B x → B y → v x.1 - v y.1 ≤ X ∧ v x.2 - v y.2 ≤ Y)
    (g : X ^ 2 + Y ^ 2 < (v p.1 - v q.1) ^ 2 + (v p.2 - v q.2) ^ 2) : ¬ IsCongruent A B := by
  rintro ⟨T, ⟨i, _⟩, m, _⟩
  have i := i p q
  have := h _ _ (m p hp) (m q hq)
  have := h _ _ (m q hq) (m p hp)
  simp [dist2, qSub] at i
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_471894.main := by
  refine ⟨fun S x y c h p q hp hq t ht hs => ⟨h _ _ hp.1 hq.1 _ ht hs, ?_⟩, fun a b m hm ha hb => ⟨?_, fun j _ =>
    ⟨?_, C (qOfInt 1) (qMul (qOfNatPair j m (by omega)) a) (qOfInt 0) ?_ ?_ ?_⟩, fun j _ =>
    ⟨?_, C (qOfInt 1) (qOfInt 0) (qMul (qOfNatPair j m (by omega)) b) ?_ ?_ ?_⟩, ?_⟩,
    fun k _ => ⟨?_, ?_, C (qOfInt (-1)) (qOfInt 0) (qOfInt 0) ?_ ?_ ?_⟩, fun k n hk hn => ?_⟩
  · have := hp.2
    have := hq.2
    simp [qSub] at *
    nlinarith
  any_goals
    intro p q hp hq t ht hs
    simp [rectRegion, vertStrip, horizStrip, halfPos, halfNeg, unitSquare, qSub] at *
    and_intros <;> nlinarith
  case refine_11 =>
    simp at ha hb
    have : 1 < (m : ℚ) := by exact_mod_cast hm
    have h := inv_lt_one_of_one_lt₀ this
    have : 0 < (m : ℚ)⁻¹ := by positivity
    refine S (qOfInt 0, qOfInt 0) (qMul (qOfNatPair 1 m (by omega)) a, b) (v a) ((m : ℚ)⁻¹ * v b) ?_ ?_ ?_ ?_ <;>
      simp [vertStrip, horizStrip]
    any_goals intros; constructor <;> nlinarith
    nlinarith [mul_pos (sub_pos.2 (pow_lt_pow_left₀ hb ha.le two_ne_zero)) (sub_pos.2 (pow_lt_one₀ this.le h two_ne_zero))]
  case refine_17 =>
    have h1 : 1 ≤ (k : ℚ) := by exact_mod_cast hk
    have h2 : (k : ℚ) < n := by exact_mod_cast hn
    have h0 : 0 < (n : ℚ) := by linarith
    have := inv_strictAnti₀ (by linarith) h2
    have := inv_pos.2 h0
    have := inv_le_one_of_one_le₀ h1
    refine S (qOfInt (-1), qOfInt 1) (qOfInt 1, qNeg (qOfNatPair 1 k hk)) 2 (1 + 1 / n) ?_ ?_ ?_ ?_ <;>
      simp [halfPos, unitSquare]
    · linarith
    · grind
    · intro x y _ _ _ _ _ _ _ _ _ _
      have := (le_inv_mul_iff₀ h0).2 (by linarith : n * -v y.2 ≤ 1)
      constructor <;> linarith
    · nlinarith
  all_goals
    simp [vertStrip, horizStrip, halfPos, halfNeg, unitSquare, qSub]
    try grind
