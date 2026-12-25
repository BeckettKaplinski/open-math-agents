import OMAStatements.S_mo_481936
-- Every lattice vector is the exponent of an explicit word, so the edge-lattice statement is proved by induction on words.
import Mathlib

open OMA.S_mo_481936 Finset

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [AddAction (ι → ℤ) X] {b : X} {r : X → ι → ℤ}

lemma S w : exponent (ι := ι) w = (w.map letter).sum := by
  induction w <;> simp [exponent, *]

lemma E (z : ι → ℤ) : ∃ w, exponent w = z ∧ w.length = lengthCost z ∧ ((∀ i, 0 ≤ z i) → ∀ l ∈ w, l.2 = true) := by
  refine ⟨univ.toList.flatMap fun i => .replicate (z i).natAbs (i, 0 ≤ z i), ?_, by simp [List.length_flatMap, lengthCost], by simp +contextual⟩
  ext j
  simp [S, List.flatMap_def, List.sum_flatten, letter]
  exact (sum_congr rfl fun c _ => show _ = if j = c then z c else 0 by simp [ite_apply, unitCoeff]; grind).trans (by simp)

lemma C w : lengthCost (exponent (ι := ι) w) ≤ w.length := by
  induction w with
  | nil => simp [exponent, lengthCost]
  | cons l w h =>
    have : lengthCost (letter l) = 1 := by
      obtain ⟨i, _ | _⟩ := l <;> simp [lengthCost, letter, unitCoeff, apply_ite]
    have : lengthCost (letter l + exponent w) ≤ lengthCost (letter l) + lengthCost (exponent w) := by
      simp only [lengthCost, ← sum_add_distrib]
      exact sum_le_sum fun i _ => Int.natAbs_add_le ..
    grind [exponent]

lemma A (h : r b = 0) (k : ∀ x, r x +ᵥ b = x) x z : z +ᵥ b = x ↔ z - r x ∈ edgeLattice r := by
  constructor
  · rintro rfl
    have T x : r x + z - r (z +ᵥ x) ∈ edgeLattice r := by
      obtain ⟨w, rfl, -⟩ := E z
      induction w generalizing x with
      | nil => simp [exponent]
      | cons l w n =>
        have m i x : r x + unitCoeff i - r (unitCoeff i +ᵥ x) ∈ edgeLattice r := AddSubgroup.subset_closure ⟨i, x, rfl⟩
        have : r (exponent w +ᵥ x) + letter l - r (letter l +ᵥ exponent w +ᵥ x) ∈ edgeLattice r := by
          obtain ⟨i, _ | _⟩ := l
          · simpa [letter, edgeLattice, sub_eq_add_neg, add_comm, add_assoc, add_left_comm] using neg_mem (m i (-unitCoeff i +ᵥ exponent w +ᵥ x))
          · exact m i _
        convert add_mem (n x) this using 1
        rw [exponent, add_vadd]
        abel
    simpa [h] using T b
  · intro m
    have : (z - r x) +ᵥ b = b := (AddSubgroup.closure_le (AddAction.stabilizer _ b)).2 (by
      rintro _ ⟨i, x, rfl⟩
      rw [sub_eq_neg_add, add_comm (r x)]
      simp [add_vadd, k, neg_vadd_eq_iff]) m
    rw [← add_sub_cancel (r x) z, add_vadd, this, k]

theorem OMA.solution : type_of% @OMA.S_mo_481936.main := by
  intro ι O _ _ X _ b r h k
  have a o := A (h o) (k o)
  refine ⟨a, fun t L => ⟨⟨fun ⟨w, h, k⟩ => ⟨_, (C w).trans h, fun o => (a ..).1 (k o)⟩, fun ⟨z, h, k⟩ => ?_⟩,
    fun ⟨w, h, p, k⟩ => ⟨_, (C w).trans h, fun i => by
      clear h k
      induction w <;> simp_all [exponent, letter, unitCoeff]
      grind, fun o => (a ..).1 (k o)⟩, fun ⟨z, h, p, k⟩ => ?_⟩, fun u L => ?_⟩
  any_goals obtain ⟨w, rfl, l, q⟩ := E z
  · exact ⟨w, l.trans_le h, fun o => (a ..).2 (k o)⟩
  · exact ⟨w, l.trans_le h, q p, fun o => (a ..).2 (k o)⟩
  · rw [← Nat.cast_le (α := ℤ), show (lengthCost u : ℤ) = ∑ i, |u i| by simp [lengthCost]]
    exact ⟨fun h σ => (sum_le_sum fun i _ => by grind).trans h, fun h => (sum_congr rfl fun i _ => by grind).trans_le (h (0 ≤ u ·))⟩
