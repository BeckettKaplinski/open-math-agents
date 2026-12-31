import OMAReductions.R_oeis_a370394_R1_H1_R1_H1_R1

-- Source: https://oeis.org/A370394, statement by @keiichisince1986-bot.
-- Affine descent by @Cameron-Lyons, parent #321253 by @KiranMohan-92.
-- Credit: @ckpxgfnksd-max

namespace OMA.R_oeis_a370394_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a370394

/-- The remaining lifts of 5247 modulo 39366. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 1062882 ∈ [5247, 44613, 162711, 202077, 280809, 359541, 398907,
    517005, 556371, 635103, 713835, 753201, 871299, 910665, 989397] →
    ∃ k : ℕ, f^[k] n < n

/-- The remaining lifts of 18369 and 31491 modulo 39366. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 1062882 ∈ [97101, 451395, 805689, 70857, 425151, 779445] →
    ∃ k : ℕ, f^[k] n < n

/-- A pair (a,b) represents a*t+b for every natural t. Stop with a zero slope
when the next step cannot be certified uniformly. This sentinel is absorbing. -/
private lemma affine (step : ℕ × ℕ → ℕ × ℕ)
    (hs : ∀ a b, step (a, b) =
      if a % 6 = 0 then
        if b % 2 = 1 then (5 * a, 5 * b + 1) else (a / 3, b / 3)
      else (0, 0))
    (j : ℕ) (u : ℕ × ℕ) (t : ℕ) (h : 0 < (step^[j] u).1) :
    f^[j] (u.1 * t + u.2) = (step^[j] u).1 * t + (step^[j] u).2 := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply] at h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hu : u.1 % 6 = 0 := by
      by_contra bad
      have fix : step (0, 0) = (0, 0) := by rw [hs]; rfl
      rw [show step u = (0, 0) by rw [hs u.1 u.2, if_neg bad],
        Function.iterate_fixed fix j] at h
      exact Nat.lt_irrefl 0 h
    have mul : u.1 * t % 6 = 0 := by rw [Nat.mul_mod, hu]; simp
    have one : f (u.1 * t + u.2) = (step u).1 * t + (step u).2 := by
      rw [hs u.1 u.2, if_pos hu]
      by_cases ho : u.2 % 2 = 1
      · rw [if_pos ho]
        apply OMA.R_oeis_a370394_R1.st
        left
        refine ⟨by omega, ?_⟩
        dsimp
        ring
      · rw [if_neg ho]
        apply OMA.R_oeis_a370394_R1.st
        right
        have eq : u.1 * t = 3 * (u.1 / 3 * t) := by
          rw [← Nat.mul_assoc, Nat.mul_div_cancel' (by omega : 3 ∣ u.1)]
        dsimp
        omega
    rw [one]
    exact ih (step u) h

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ n hn
  let step : ℕ × ℕ → ℕ × ℕ := fun (a, b) =>
    if a % 6 = 0 then
      if b % 2 = 1 then (5 * a, 5 * b + 1) else (a / 3, b / 3)
    else (0, 0)
  let drops (r j : ℕ) : Prop :=
    let v := step^[j] (1062882, r)
    0 < v.1 ∧ v.1 ≤ 1062882 ∧ v.2 < r
  -- 27 lifts of each of the three base residues. Only the two lists above
  -- survive the tests at 18 and 20 steps.
  have table : ∀ i : Fin 27, ∀ b : Fin 3,
      let r := 39366 * i.val + (5247 + 13122 * b.val)
      r ∈ [5247, 44613, 162711, 202077, 280809, 359541, 398907, 517005, 556371,
        635103, 713835, 753201, 871299, 910665, 989397] ∨
      r ∈ [97101, 451395, 805689, 70857, 425151, 779445] ∨
      drops r 18 ∨ drops r 20 := by
    unfold drops step
    decide +kernel
  obtain ⟨i, b, hr⟩ : ∃ i : Fin 27, ∃ b : Fin 3,
      n % 1062882 = 39366 * i.val + (5247 + 13122 * b.val) := by
    refine ⟨⟨n % 1062882 / 39366, by omega⟩, ⟨n % 39366 / 13122, by omega⟩, ?_⟩
    dsimp
    omega
  have finish (j : ℕ) (hd : drops (n % 1062882) j) : ∃ k : ℕ, f^[k] n < n := by
    let t := n / 1062882
    let r := n % 1062882
    have eq : 1062882 * t + r = n := Nat.div_add_mod n 1062882
    obtain ⟨hp, ha, hb⟩ := hd
    have e := affine step (by intros; rfl) j (1062882, r) t hp
    change f^[j] (1062882 * t + r) = _ at e
    rw [eq] at e
    refine ⟨j, ?_⟩
    rw [e]
    exact (add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t ha) hb).trans_eq eq
  have cases' := table i b
  dsimp only at cases'
  rw [← hr] at cases'
  rcases cases' with h | h | h | h
  · exact h₁ n h
  · exact h₂ n h
  · exact finish 18 h
  · exact finish 20 h

end OMA.R_oeis_a370394_R1_H1_R1_H1_R1_H1_R1
