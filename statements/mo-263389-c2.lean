-- corrects: mo-263389
import Mathlib

/-!
MathOverflow 263389. Periods are numbered from zero. The cut indexed by
(i,j) uses periods [i,j) and opening inventory s i. We supply the missing
demand summand in the displayed product and also treat the period-weighted
version. Each family is used separately.

For a tolerance e, keep the first endpoint in each positive demand bucket
of width e, with every earlier start. A single forward scan of the demand
prefixes detects bucket changes, even when a large demand skips buckets.
With e = total demand / m for positive total demand, at most n*m rows
give uniform additive error at most e in inventory units. This measures
cut strength and row count, without predicting solver run time.
-/

namespace OMA.S_mo_263389_c2

noncomputable def pref (a : ℕ → ℝ) (j : ℕ) : ℝ := ∑ t ∈ Finset.range j, a t

noncomputable def product (d y : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (pref d j - pref d i) * (1 - (pref y j - pref y i))

noncomputable def weighted (d y : ℕ → ℝ) (i j : ℕ) : ℝ :=
  let w := fun t => d t * (1 - (pref y (t+1) - pref y i))
  pref w j - pref w i

def Root (n : ℕ) (M : ℝ) (d x s y : ℕ → ℝ) : Prop :=
  (∀ i ≤ n, 0 ≤ s i) ∧ ∀ t < n, 0 ≤ x t ∧ 0 ≤ y t ∧ y t ≤ 1 ∧
    s t + x t = d t + s (t+1) ∧ x t ≤ M * y t

noncomputable def endpoint (d : ℕ → ℝ) (e : ℝ) (b : ℕ) : ℕ :=
  sInf {j : ℕ | (b : ℝ) * e ≤ pref d j}

noncomputable def selected (n m : ℕ) (d : ℕ → ℝ) (e : ℝ) : Finset (ℕ × ℕ) :=
  (((Finset.range n) ×ˢ (Finset.Icc 1 m)).image
    (fun p => (p.1, endpoint d e p.2))).filter (fun p => p.1 < p.2 ∧ p.2 ≤ n)

def Guarantee (R : (ℕ → ℝ) → ℕ → ℕ → ℝ) (n : ℕ) (M : ℝ)
    (d : ℕ → ℝ) (e : ℝ) (C : Finset (ℕ × ℕ)) : Prop :=
  ∀ x s y, Root n M d x s y →
    ((∀ t < n, y t = 0 ∨ y t = 1) → ∀ i j, i < j → j ≤ n → R y i j ≤ s i) ∧
    ((∀ p ∈ C, R y p.1 p.2 ≤ s p.1) → ∀ i j, i < j → j ≤ n → R y i j ≤ s i + e)

theorem main :
    (∀ (n m : ℕ) (M e : ℝ) (d : ℕ → ℝ), 0 ≤ M → 0 < e →
      (∀ t < n, 0 ≤ d t) → pref d n ≤ (m : ℝ) * e →
      let C := selected n m d e
      C.card ≤ n * m ∧ (∀ p ∈ C, p.1 < p.2 ∧ p.2 ≤ n) ∧
      Guarantee (product d) n M d e C ∧ Guarantee (weighted d) n M d e C) ∧
    (∀ n : ℕ, 0 < n → ∃ x s y, Root n 2 (fun _ => 1) x s y ∧
      ∀ R ∈ ({product (fun _ => 1), weighted (fun _ => 1)} :
          Set ((ℕ → ℝ) → ℕ → ℕ → ℝ)),
        R y 0 1 = s 0 + 1/2 ∧
        ∀ i j, i < j → j ≤ n → (i,j) ≠ (0,1) → R y i j ≤ s i) := by sorry

end OMA.S_mo_263389_c2
