-- corrects: mo-129263
import Mathlib

/-!
MathOverflow 129263. We give an exact finite upper bound by inclusion-exclusion.
Write k = n² and take any integral S = αk. Samples are labelled, so coincident
points count separately. Opposite faces have identical projection counts.
-/
namespace OMA.S_mo_129263_c2

open Finset

abbrev Face (n : ℕ) := Fin n × Fin n
abbrev Point (n : ℕ) := Face n × Fin n
abbrev Sample (n : ℕ) := Fin (n^2) → Point n

def bad {n : ℕ} (s : ℕ) (x : Sample n) : Prop :=
  ∃ I : Finset (Fin (n^2)), I.card = s ∧
    (I.image (fun i => (x i).1)).card ≤ s / 2 ∧
    (I.image (fun i => ((x i).1.1, (x i).2))).card ≤ s / 2 ∧
    (I.image (fun i => ((x i).1.2, (x i).2))).card ≤ s / 2

open Classical in
noncomputable def probability (n s : ℕ) : ℚ :=
  ((univ.filter (bad (n := n) s)).card : ℚ) / Fintype.card (Sample n)

structure Cover (n : ℕ) where
  indices : Finset (Fin (n^2))
  xy : Finset (Face n)
  xz : Finset (Face n)
  yz : Finset (Face n)
  deriving Fintype

def covers (n s : ℕ) : Finset (Cover n) :=
  univ.filter fun c => c.indices.card = s ∧ c.xy.card ≤ s / 2 ∧
    c.xz.card ≤ s / 2 ∧ c.yz.card ≤ s / 2

def allows {n : ℕ} (c : Cover n) (i : Fin (n^2)) (p : Point n) : Prop :=
  i ∈ c.indices → p.1 ∈ c.xy ∧ (p.1.1, p.2) ∈ c.xz ∧ (p.1.2, p.2) ∈ c.yz

open Classical in
/-- Count allowed cells for one label, using only the three face masks of each cover. -/
noncomputable def cells {n : ℕ} (T : Finset (Cover n)) (i : Fin (n^2)) : ℕ :=
  (univ.filter fun p : Point n => ∀ c ∈ T, allows c i p).card

/-- The sum counts the complement. Each term factors into single-point counts. -/
noncomputable def bound (n s : ℕ) : ℚ :=
  1 - (∑ T ∈ (covers n s).powerset, (-1 : ℚ)^T.card *
    ∏ i : Fin (n^2), (cells T i : ℚ)) / (n : ℚ)^(3 * n^2)

theorem main :
    ∀ (n s : ℕ) (α : ℝ), 0 < n → 0 < α → α ≤ 1 → (s : ℝ) = α * (n : ℝ)^2 →
      probability n s = bound n s ∧ bound n s < 1 := by
  sorry

end OMA.S_mo_129263_c2
