import OMAReductions.R_oeis_a329230_R1_H1_R1

/-!
# A329230, the 1116 endpoint

Separate a finite interval, for which a simultaneous quadratic reciprocity
sieve works, from a short walk in increasing integers. For the latter
set f(j)/4 = 2 D(j) - j². Starting at j=23 gives D(23)=404.
A positive jump adds 2j+1 to D, a negative jump leaves D fixed.
Until j² reaches p, D lies strictly between 0 and p, so the walk cannot
return to the canonical negative-square trajectory. We only keep the
non-return test at lag four. The large-prime step needs neither the
priority rule nor the full permutation constraint.
-/

namespace OMA.R_oeis_a329230_R1_H1_R1_H1_R1

/-- Simultaneously exclude both endpoints in the bounded range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 500 < p → p ≤ 268435456 → p % 8 = 7 →
    ¬ ∃ f : ℕ → ZMod p, f 0 = 0 ∧
      (∀ i j : ℕ, i < j → j ≤ p / 2 → f i ≠ f j) ∧
      (∀ j : ℕ, 0 < j → j ≤ p / 2 → ¬ IsSquare (f j)) ∧
      ∀ j : ℕ, j + 1 ≤ p / 2 →
        let r := f j + 4 * (2 * (j : ZMod p) + 1)
        let l := f j - 4 * (2 * (j : ZMod p) + 1)
        (f (j + 1) = r ∨ f (j + 1) = l) ∧
        ((¬ IsSquare r ∧ (∀ i ≤ j, f i ≠ r)) → f (j + 1) = r)

/-- Exclude the relaxed integer path up to the square root of a large prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 268435456 < p → p % 8 = 7 →
    ¬ ∃ D : ℕ → ℕ, D 23 = 404 ∧
      ∀ j : ℕ, 23 ≤ j → j*j < p →
        404 ≤ D j ∧ D j + 125 ≤ j*j ∧
        ¬ IsSquare (2*(D j : ZMod p) - (j : ZMod p)^2) ∧
        ((j+1)*(j+1) < p → D (j+1) = D j ∨ D (j+1) = D j + (2*j+1)) ∧
        ((j+4)*(j+4) < p → D (j+4) ≠ D j + (4*j+8))

theorem main : H1 → H2 → OMA.R_oeis_a329230_R1_H1_R1.H1 := by
  intro h1 h2 p pp lo hm
  rintro ⟨f, tail, h23⟩
  by_cases small : p ≤ 268435456
  · exact h1 p pp lo small hm ⟨f, tail⟩
  obtain ⟨_, distinct, ns, moves⟩ := tail
  let w : ℕ → ℕ := fun k =>
    if f (k+1) = f k + 4*(2*(k : ZMod p)+1) then 2*k+1 else 0
  let D : ℕ → ℕ := fun j => 404 + ∑ k ∈ Finset.Ico 23 j, w k
  have start : D 23 = 404 := by simp [D]
  have delta (j : ℕ) (hj : 23 ≤ j) : D (j+1) = D j + w j := by
    simp only [D, Finset.sum_Ico_succ_top hj, add_assoc]
  have path (j : ℕ) (hj : 23 ≤ j) (limit : j ≤ p/2) :
      404 ≤ D j ∧ D j + 125 ≤ j*j ∧
      f j = 4 * (2*(D j : ZMod p) - (j : ZMod p)^2) := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [start, h23]
      norm_num
    | succ j hj ih =>
      obtain ⟨lower, upper, eq⟩ := ih (by omega)
      have side := (moves j limit).1
      rw [delta j hj]
      have sq : (j+1)*(j+1) = j*j + (2*j+1) := by ring
      rw [sq]
      by_cases right : f (j+1) = f j + 4*(2*(j : ZMod p)+1)
      · rw [show w j = 2*j+1 by exact if_pos right]
        refine ⟨by omega, by omega, ?_⟩
        rw [right, eq]
        push_cast
        ring
      · rw [show w j = 0 by exact if_neg right]
        refine ⟨by omega, by omega, ?_⟩
        rw [side.resolve_left right, eq]
        push_cast
        ring
  have within (j : ℕ) (hj : 23 ≤ j) (lt : j*j < p) : j ≤ p/2 := by
    have := Nat.mul_le_mul_right j (by omega : 2 ≤ j)
    omega
  apply h2 p pp (by omega) hm
  refine ⟨D, start, ?_⟩
  intro j hj lt
  have limit := within j hj lt
  obtain ⟨lower, upper, eq⟩ := path j hj limit
  refine ⟨lower, upper, ?_, ?_, ?_⟩
  · rintro ⟨z,hz⟩
    apply ns j (by omega) limit
    refine ⟨2*z, ?_⟩
    rw [eq, hz]
    ring
  · intro _
    rw [delta j hj]
    unfold w
    split <;> simp
  · intro lt4 e
    have bound := within (j+4) (by omega) lt4
    apply distinct j (j+4) (by omega) bound
    rw [eq, (path (j+4) (by omega) bound).2.2, e]
    push_cast
    ring

end OMA.R_oeis_a329230_R1_H1_R1_H1_R1
