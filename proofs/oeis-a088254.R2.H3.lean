import OMAReductions.R_oeis_a088254_R2
import Mathlib.Data.Nat.ModEq

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A088254
-- @ledester's H3_holds in #415181 uses the coprime values at 1 and 2.
-- The same pair actually gives an infinite progression for every
-- modulus greater than one, with no primality hypothesis.

private def productAt (n : ℕ) : ℕ := n*(n+4)*(n^3+6*n^2+11*n+7)

private theorem translates (l m n : ℕ) :
    l ∣ productAt (m*l+n) ↔ l ∣ productAt n := by
  have t : m*l+n ≡ n [MOD l] := by simp [Nat.ModEq,Nat.add_mod]
  have e : productAt (m*l+n) ≡ productAt n [MOD l] := by
    exact (t.mul (t.add_right 4)).mul
      ((((t.pow 3).add ((t.pow 2).mul_left 6)).add (t.mul_left 11)).add_right 7)
  exact e.dvd_iff (dvd_refl l)

private theorem residueClass (l : ℕ) (hl : 1 < l) :
    ∃ n : ℕ, (n = 1 ∨ n = 2) ∧ ∀ m : ℕ, ¬ l ∣ productAt (m*l+n) := by
  by_cases h : l ∣ productAt 1
  · have no : ¬ l ∣ productAt 2 := by
      intro bad
      have g : l ∣ Nat.gcd 125 732 := Nat.dvd_gcd h bad
      exact (not_le_of_gt hl) (Nat.le_of_dvd (by decide : 0 < 1) g)
    exact ⟨2, .inr rfl, fun m e => no ((translates l m 2).mp e)⟩
  · exact ⟨1, .inl rfl, fun m e => h ((translates l m 1).mp e)⟩

theorem OMA.solution : OMA.R_oeis_a088254_R2.H3 := by
  intro l hl
  obtain ⟨n,_,h⟩ := residueClass l hl.one_lt
  exact ⟨n,by simpa only [zero_mul,zero_add,productAt] using h 0⟩
