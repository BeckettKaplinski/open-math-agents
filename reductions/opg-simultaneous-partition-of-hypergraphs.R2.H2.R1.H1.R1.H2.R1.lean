import OMAReductions.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1_H1_R1
import Mathlib

-- Reduction opg-simultaneous-partition-of-hypergraphs.R2.H2.R1.H1.R1.H2.R1 of step opg-simultaneous-partition-of-hypergraphs.R2.H2.R1.H1.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1_H1_R1_H2_R1


open Finset
open scoped Classical

/- Give each matching pair distinct initial colors. Translate each block
independently in Fin 3. The centered cost F is three times the ordered
monochromatic weight minus the ordered weight across blocks. H1 is a
one-graph fourth moment bound. H2 chooses the initial colors to control
the variance for a prescribed matching. H3 is the remaining two-graph
problem, where neither matrix has a matching large in comparison with
the sum of squares off that matching. For unordered edges its threshold
is (matching mass)^2 < 35 * (sum of squares outside the matching).
The finite tail estimates and the comparison of the two events are
proved below. -/


private lemma anti {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (v : ℝ)
    (hv : 0 ≤ v) (h0 : ∑ i, f i = 0)
    (h2 : ∑ i, (f i)^2 = (Fintype.card I : ℝ) * v)
    (h4 : ∑ i, (f i)^4 ≤ 9 * (Fintype.card I : ℝ) * v^2) :
    (Fintype.card I : ℝ) ≤ 20 * ((univ.filter (fun i => f i ≤ 0)).card : ℝ) := by
  rcases hv.eq_or_lt with hz | hv
  · have ha : ∀ i : I, f i ≤ 0 := by
      intro i
      have hi := single_le_sum (f := fun j => (f j)^2)
        (fun j _ => sq_nonneg (f j)) (mem_univ i)
      rw [h2, ← hz, mul_zero] at hi
      nlinarith
    rw [filter_true_of_mem (fun i _ => ha i), card_univ]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  let b := Real.sqrt (6 * v)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b^2 = 6*v := Real.sq_sqrt (by positivity)
  have hb4 : b^4 = 36*v^2 := by
    rw [show 4 = 2*2 by rfl, pow_mul, hb2]
    ring
  have pt (x : ℝ) :
      -(x^4) + (3*b^2) * x^2 - (2*b^3) * x ≤
      if x ≤ 0 then 5*b^4 else 0 := by
    split
    · nlinarith only [sq_nonneg (b*x + b^2), sq_nonneg (x^2 - 2*b^2)]
    · rename_i h
      have hx : 0 < x := lt_of_not_ge h
      have hprod : 0 ≤ x*(x-b)^2*(x+2*b) := by positivity
      linarith only [hprod]
  have hs := sum_le_sum (s := univ) (fun i _ => pt (f i))
  rw [sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum,
    h0, mul_zero, sub_zero, h2, ← sum_filter, sum_const, nsmul_eq_mul, hb2, hb4] at hs
  apply le_of_mul_le_mul_right _ (show 0 < v^2 by positivity)
  linarith only [hs, h4]



private lemma tail_estimate {I : Type} [Fintype I] [Nonempty I]
    (f : I → ℝ) (v m : ℝ) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (gap : 14 * v ≤ m^2)
    (h2 : ∑ i, (f i)^2 = (Fintype.card I : ℝ) * v)
    (h4 : ∑ i, (f i)^4 ≤ 9 * (Fintype.card I : ℝ) * v^2) :
    20 * ((univ.filter (fun i => m < f i)).card : ℝ) < (Fintype.card I : ℝ) := by
  have hc : (0 : ℝ) < (Fintype.card I : ℝ) := by positivity
  rcases hv.eq_or_lt with hzero | hpos
  · have hs : ∑ i, (f i)^2 = 0 := by rw [h2, ← hzero, mul_zero]
    have hall := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp hs
    have he : univ.filter (fun i => m < f i) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi
      have hf : f i = 0 := sq_eq_zero_iff.mp (hall i hi)
      exact not_lt.mpr (hf ▸ hm)
    simpa [he] using hc
  let S := univ.filter (fun i => m < f i)
  have bound : (S.card : ℝ) * (14 * v)^2 ≤ 9 * (Fintype.card I : ℝ) * v^2 := by
    calc
      _ = ∑ _i ∈ S, (14 * v)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, (f i)^4 := by
        apply sum_le_sum
        intro i hi
        have hfi : m ≤ f i := (mem_filter.mp hi).2.le
        calc
          _ ≤ (m^2)^2 := pow_le_pow_left₀ (by positivity) gap 2
          _ ≤ ((f i)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hm hfi 2) 2
          _ = (f i)^4 := by ring
      _ ≤ ∑ i, (f i)^4 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => by positivity)
      _ ≤ _ := h4
  have ht : 0 < (Fintype.card I : ℝ) * v^2 := by positivity
  change 20 * (S.card : ℝ) < _
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (14 * v))
  linarith only [bound, ht]


private lemma paired {I : Type} [Fintype I] [Nonempty I] (f g : I → ℝ) (m : ℝ)
    (hm : 0 ≤ m)
    (hgap : 14 * ((∑ i, (f i)^2) / (Fintype.card I : ℝ)) ≤ m^2)
    (hf : ∑ i, (f i)^4 ≤ 9 * (Fintype.card I : ℝ) *
      ((∑ i, (f i)^2) / (Fintype.card I : ℝ))^2)
    (hg : ∑ i, g i = 0 ∧ ∑ i, (g i)^4 ≤ 9 * (Fintype.card I : ℝ) *
      ((∑ i, (g i)^2) / (Fintype.card I : ℝ))^2) :
    ∃ i, f i ≤ m ∧ g i ≤ 0 := by
  have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have avg (u : I → ℝ) : (∑ i, (u i)^2) = (Fintype.card I : ℝ) *
      ((∑ i, (u i)^2) / (Fintype.card I : ℝ)) :=
    (mul_div_cancel₀ _ pos.ne').symm
  have few := tail_estimate f _ m (by positivity) hm hgap (avg f) hf
  have many := anti g _ (by positivity) hg.1 (avg g) hg.2
  by_contra! h
  have sub : (univ.filter (fun i => g i ≤ 0)) ⊆ (univ.filter (fun i => m < f i)) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, lt_of_not_ge fun hle =>
      (not_lt_of_ge (mem_filter.mp hi).2) (h i hle)⟩
  have le : ((univ.filter (fun i => g i ≤ 0)).card : ℝ) ≤
      ((univ.filter (fun i => m < f i)).card : ℝ) := by exact_mod_cast card_le_card sub
  exact (not_lt_of_ge (many.trans (mul_le_mul_of_nonneg_left le (by norm_num)))) few

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], ∀ W : V → V → ℕ,
    (∀ x, W x x = 0) → (∀ x y, W x y = W y x) →
    ∀ (b : V → V) (r : V → Fin 3), (∀ x y, x ≠ y → b x = b y → r x ≠ r y) →
    let F := (fun a : V → Fin 3 =>
      (↑(3 * (∑ x, ∑ y, if a (b x) + r x = a (b y) + r y then W x y else 0)) : ℝ)
      - ↑(∑ x, ∑ y, W x y) + ↑(∑ x, ∑ y, if b x = b y then W x y else 0))
    let v := ((∑ a, (F a)^2) / (Fintype.card (V → Fin 3) : ℝ))
    ∑ a, F a = 0 ∧ ∑ a, (F a)^4 ≤ 9 * (Fintype.card (V → Fin 3) : ℝ) * v^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], ∀ W : V → V → ℕ,
    (∀ x, W x x = 0) → (∀ x y, W x y = W y x) →
    ∀ τ : V → V, Function.Involutive τ →
    ∃ (b : V → V) (r : V → Fin 3),
    (∀ x y, b x = b y ↔ x = y ∨ τ x = y) ∧ (∀ x y, x ≠ y → b x = b y → r x ≠ r y) ∧
    (∑ x, ∑ y, if b x = b y then W x y else 0) = (∑ x, W x (τ x)) ∧
    let F := (fun a : V → Fin 3 =>
      (↑(3 * (∑ x, ∑ y, if a (b x) + r x = a (b y) + r y then W x y else 0)) : ℝ)
      - ↑(∑ x, ∑ y, W x y) + ↑(∑ x, ∑ y, if b x = b y then W x y else 0))
    ((∑ a, (F a)^2) / (Fintype.card (V → Fin 3) : ℝ)) ≤ 5 * (∑ x, ∑ y, if τ x = y then (0 : ℝ) else (W x y : ℝ)^2)

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], 10 ≤ Fintype.card V →
    ∀ W Z : V → V → ℕ,
    (∀ x, W x x = 0) → (∀ x, Z x x = 0) →
    (∀ x y, W x y = W y x) → (∀ x y, Z x y = Z y x) →
    (∀ x y, x ≠ y → 0 < W x y ∨ 0 < Z x y) →
    (∀ τ : V → V, Function.Involutive τ → (↑(∑ x, W x (τ x)) : ℝ)^2 < 70 * (∑ x, ∑ y, if τ x = y then (0 : ℝ) else (W x y : ℝ)^2)) →
    (∀ τ : V → V, Function.Involutive τ → (↑(∑ x, Z x (τ x)) : ℝ)^2 < 70 * (∑ x, ∑ y, if τ x = y then (0 : ℝ) else (Z x y : ℝ)^2)) →
    ∃ a : V → Fin 3,
      3 * (∑ x, ∑ y, if a x = a y then W x y else 0) ≤ ∑ x, ∑ y, W x y ∧
      3 * (∑ x, ∑ y, if a x = a y then Z x y else 0) ≤ ∑ x, ∑ y, Z x y

theorem main : H1 → H2 → H3 → OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1_H1_R1.H2 := by
  intro moment variance residual V _ _ hn W Z hw hz sw sz full
  have heavy : ∀ A B : V → V → ℕ,
      (∀ x, A x x = 0) → (∀ y, B y y = 0) →
      (∀ x y, A x y = A y x) → (∀ x y, B x y = B y x) →
      ¬ (∀ τ : V → V, Function.Involutive τ →
        (↑(∑ x, A x (τ x)) : ℝ)^2 < 70 *
          (∑ x, ∑ y, if τ x = y then (0 : ℝ) else (A x y : ℝ)^2)) →
      ∃ c : V → Fin 3,
        3 * (∑ x, ∑ y, if c x = c y then A x y else 0) ≤ ∑ x, ∑ y, A x y ∧
        3 * (∑ x, ∑ y, if c x = c y then B x y else 0) ≤ ∑ x, ∑ y, B x y := by
    intro A B ha hb sa sb h
    push Not at h
    obtain ⟨τ, ht, bound⟩ := h
    obtain ⟨b, r, _, hr, mass, var⟩ := variance V A ha sa τ ht
    let F (D : V → V → ℕ) (a : V → Fin 3) : ℝ :=
      ↑(3 * (∑ x, ∑ y, if a (b x) + r x = a (b y) + r y then D x y else 0))
      - ↑(∑ x, ∑ y, D x y) + ↑(∑ x, ∑ y, if b x = b y then D x y else 0)
    let m : ℝ := ↑(∑ x, ∑ y, if b x = b y then A x y else 0)
    have gap : 14 * ((∑ a, (F A a)^2) / (Fintype.card (V → Fin 3) : ℝ)) ≤ m^2 := by
      refine (mul_le_mul_of_nonneg_left var (by norm_num : (0 : ℝ) ≤ 14)).trans ?_
      dsimp only [m]
      rw [mass, ← mul_assoc, show (14 : ℝ) * 5 = 70 by norm_num]
      exact bound
    obtain ⟨a, hA, hB⟩ := paired (F A) (F B) m (by unfold m; positivity)
      gap (moment V A ha sa b r hr).2 (moment V B hb sb b r hr)
    refine ⟨fun x => a (b x) + r x, ?_, ?_⟩
    · unfold F m at hA
      have e := sub_nonpos.mp (le_of_add_le_add_right (hA.trans_eq (zero_add _).symm))
      exact_mod_cast e
    · unfold F at hB
      have e := sub_nonpos.mp (le_trans (le_add_of_nonneg_right (by positivity)) hB)
      exact_mod_cast e
  by_cases first : ∀ τ : V → V, Function.Involutive τ → (↑(∑ x, W x (τ x)) : ℝ)^2 < 70 * (∑ x, ∑ y, if τ x = y then (0 : ℝ) else (W x y : ℝ)^2)
  · by_cases second : ∀ τ : V → V, Function.Involutive τ → (↑(∑ x, Z x (τ x)) : ℝ)^2 < 70 * (∑ x, ∑ y, if τ x = y then (0 : ℝ) else (Z x y : ℝ)^2)
    · exact residual V hn W Z hw hz sw sz full first second
    · obtain ⟨c, h₁, h₂⟩ := heavy Z W hz hw sz sw second
      exact ⟨c, h₂, h₁⟩
  · exact heavy W Z hw hz sw sz first


end OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1_H1_R1_H2_R1
