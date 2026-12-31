import OMAReductions.R_oeis_a375204_R1_H3_R1
import Mathlib

/-!
Threshold split of `oeis-a375204.R1.H3.R1.H2` at `m = 6500`.

`H1` is the finite range `m ≤ 6500`, proved below as `H1_holds`: every `m ≤ 6500` with `¬ 4 ∣ m`
is either `7 (mod 8)` (then it is not a sum of three squares, `no7`), one of the listed
exceptions, or has an explicit representation `x ≤ y`, `x + y ≤ z`. `H2` is the open range `m > 6500`.
-/

namespace OMA.R_oeis_a375204_R1_H3_R1_H2_R1

/-- A number `7 (mod 8)` is not a sum of three squares. -/
private lemma no7 {m : ℕ} (h : m % 8 = 7) : ¬ (∃ x y z : ℕ, m=x^2+y^2+z^2) := by
  rintro ⟨x, y, z, rfl⟩
  have sq (u : ℕ) : u^2 % 8 = 0 ∨ u^2 % 8 = 1 ∨ u^2 % 8 = 4 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt u (by decide : 0 < 8)
    interval_cases e : u % 8 <;> norm_num
  rcases sq x with hx | hx | hx <;> rcases sq y with hy | hy | hy <;>
    rcases sq z with hz | hz | hz <;> omega

private theorem blk_0 (m : ℕ) (hlo : 0 ≤ m) (hhi : m ≤ 49) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,1,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,1,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,2,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,2,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,3,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,3,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,3,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,3,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,3,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,4,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,3,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,4,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,5,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,5,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,5,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,5,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,5,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,5,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,5,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,5,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,6,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,6,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,5,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,5,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,6,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,6,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,7,by norm_num,by norm_num,by norm_num⟩

private theorem blk_50 (m : ℕ) (hlo : 50 ≤ m) (hhi : m ≤ 99) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,1,7,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,7,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,7,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,7,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,7,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,7,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,7,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,6,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,6,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,8,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,8,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,7,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,8,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,8,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,7,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,7,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,8,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,7,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,9,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,9,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,9,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,9,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,9,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,8,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,9,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,9,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,8,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,9,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,9,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,7,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,9,by norm_num,by norm_num,by norm_num⟩

private theorem blk_100 (m : ℕ) (hlo : 100 ≤ m) (hhi : m ≤ 149) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,10,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,10,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,10,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,9,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,9,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,10,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,10,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,8,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,8,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,9,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,9,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,9,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,11,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,11,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,11,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inl (by decide)
  · exact Or.inr ⟨2,3,11,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,11,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,12,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,11,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,10,by norm_num,by norm_num,by norm_num⟩

private theorem blk_150 (m : ℕ) (hlo : 150 ≤ m) (hhi : m ≤ 199) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,7,10,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,12,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,12,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,11,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,11,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,12,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,9,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,10,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,11,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,13,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,13,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,13,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,10,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,10,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,13,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,12,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,13,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,14,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,14,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_200 (m : ℕ) (hlo : 200 ≤ m) (hhi : m ≤ 249) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,14,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,11,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,14,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,14,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,12,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,5,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,14,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,14,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,8,12,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,13,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,14,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,14,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,11,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,14,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,14,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,14,by norm_num,by norm_num,by norm_num⟩

private theorem blk_250 (m : ℕ) (hlo : 250 ≤ m) (hhi : m ≤ 299) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,5,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inl (by decide)
  · exact Or.inr ⟨2,5,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,13,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,14,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,14,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,14,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,14,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,17,by norm_num,by norm_num,by norm_num⟩

private theorem blk_300 (m : ℕ) (hlo : 300 ≤ m) (hhi : m ≤ 349) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,6,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,13,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,14,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,14,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,9,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,18,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,18,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,18,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,5,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,18,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,18,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,18,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,8,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,18,by norm_num,by norm_num,by norm_num⟩

private theorem blk_350 (m : ℕ) (hlo : 350 ≤ m) (hhi : m ≤ 399) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,5,18,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,18,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,18,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,18,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,18,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,6,18,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_400 (m : ℕ) (hlo : 400 ≤ m) (hhi : m ≤ 449) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,18,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,18,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,15,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,15,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,18,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,12,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,6,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,10,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,20,by norm_num,by norm_num,by norm_num⟩

private theorem blk_450 (m : ℕ) (hlo : 450 ≤ m) (hhi : m ≤ 499) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,3,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,16,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,18,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,8,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,13,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,22,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,22,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,11,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,21,by norm_num,by norm_num,by norm_num⟩

private theorem blk_500 (m : ℕ) (hlo : 500 ≤ m) (hhi : m ≤ 549) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,22,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,11,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,22,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,17,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,9,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,17,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,18,by norm_num,by norm_num,by norm_num⟩

private theorem blk_550 (m : ℕ) (hlo : 550 ≤ m) (hhi : m ≤ 599) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,15,18,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,15,18,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,14,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,13,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,19,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,11,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_600 (m : ℕ) (hlo : 600 ≤ m) (hhi : m ≤ 649) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,22,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,18,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,18,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,16,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,10,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,14,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,8,24,by norm_num,by norm_num,by norm_num⟩

private theorem blk_650 (m : ℕ) (hlo : 650 ≤ m) (hhi : m ≤ 699) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,5,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,22,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,6,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,13,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,26,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,12,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,26,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,15,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,26,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,23,by norm_num,by norm_num,by norm_num⟩

private theorem blk_700 (m : ℕ) (hlo : 700 ≤ m) (hhi : m ≤ 749) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,26,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,22,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,6,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,13,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,5,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,22,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,19,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,13,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,26,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,27,by norm_num,by norm_num,by norm_num⟩

private theorem blk_750 (m : ℕ) (hlo : 750 ≤ m) (hhi : m ≤ 799) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨2,11,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨8,8,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,26,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,20,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,12,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,11,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,22,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,14,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,6,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,26,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_800 (m : ℕ) (hlo : 800 ≤ m) (hhi : m ≤ 849) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,15,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,19,21,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,18,22,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,14,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,9,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,10,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,28,by norm_num,by norm_num,by norm_num⟩

private theorem blk_850 (m : ℕ) (hlo : 850 ≤ m) (hhi : m ≤ 899) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,3,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,18,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,9,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,12,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,21,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,12,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,10,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,16,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,27,by norm_num,by norm_num,by norm_num⟩

private theorem blk_900 (m : ℕ) (hlo : 900 ≤ m) (hhi : m ≤ 949) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,17,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,8,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,17,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,30,by norm_num,by norm_num,by norm_num⟩

private theorem blk_950 (m : ℕ) (hlo : 950 ≤ m) (hhi : m ≤ 999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,7,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,13,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,8,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,12,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,4,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,12,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_1000 (m : ℕ) (hlo : 1000 ≤ m) (hhi : m ≤ 1049) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,5,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,15,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,14,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,23,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,24,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,32,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1050 (m : ℕ) (hlo : 1050 ≤ m) (hhi : m ≤ 1099) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,5,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,18,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,23,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,7,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨9,10,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,20,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,11,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,33,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1100 (m : ℕ) (hlo : 1100 ≤ m) (hhi : m ≤ 1149) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,16,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,22,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,26,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,21,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,16,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,20,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,13,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨7,8,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,6,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,32,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1150 (m : ℕ) (hlo : 1150 ≤ m) (hhi : m ≤ 1199) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨5,6,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,25,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,8,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,12,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,8,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,13,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,10,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_1200 (m : ℕ) (hlo : 1200 ≤ m) (hhi : m ≤ 1249) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,25,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,22,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,32,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1250 (m : ℕ) (hlo : 1250 ≤ m) (hhi : m ≤ 1299) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,5,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,24,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,6,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,5,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,22,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,9,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,14,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,35,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1300 (m : ℕ) (hlo : 1300 ≤ m) (hhi : m ≤ 1349) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,26,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,26,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,17,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,6,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,10,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,5,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,19,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,15,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,18,32,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1350 (m : ℕ) (hlo : 1350 ≤ m) (hhi : m ≤ 1399) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨2,11,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,18,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,25,27,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,15,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,20,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,21,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,22,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_1400 (m : ℕ) (hlo : 1400 ≤ m) (hhi : m ≤ 1449) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,4,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,28,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨11,15,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,8,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,38,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1450 (m : ℕ) (hlo : 1450 ≤ m) (hhi : m ≤ 1499) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,9,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,27,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,29,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,25,29,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,24,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,21,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,16,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,9,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,20,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,37,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1500 (m : ℕ) (hlo : 1500 ≤ m) (hhi : m ≤ 1549) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,14,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,20,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,11,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inl (by decide)
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨14,15,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,19,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,13,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,35,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1550 (m : ℕ) (hlo : 1550 ≤ m) (hhi : m ≤ 1599) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,18,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,6,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,13,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,23,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,11,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,22,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,19,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,6,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_1600 (m : ℕ) (hlo : 1600 ≤ m) (hhi : m ≤ 1649) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,27,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,27,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,19,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,26,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,26,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,6,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,11,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,40,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1650 (m : ℕ) (hlo : 1650 ≤ m) (hhi : m ≤ 1699) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,7,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,23,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,19,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,17,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,15,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,12,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨8,13,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,41,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1700 (m : ℕ) (hlo : 1700 ≤ m) (hhi : m ≤ 1749) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,18,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,20,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,22,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,25,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,18,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,30,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,30,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,41,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1750 (m : ℕ) (hlo : 1750 ≤ m) (hhi : m ≤ 1799) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨2,15,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,27,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,27,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,23,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,8,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,23,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,16,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,13,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,15,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_1800 (m : ℕ) (hlo : 1800 ≤ m) (hhi : m ≤ 1849) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,28,32,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,19,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,27,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,12,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,27,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,19,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,12,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,17,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,8,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,26,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨11,11,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,27,33,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,43,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1850 (m : ℕ) (hlo : 1850 ≤ m) (hhi : m ≤ 1899) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,1,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,31,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,28,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,14,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,17,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,24,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,43,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1900 (m : ℕ) (hlo : 1900 ≤ m) (hhi : m ≤ 1949) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,26,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,26,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,26,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,19,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,31,31,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,18,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,26,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,22,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,7,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,43,by norm_num,by norm_num,by norm_num⟩

private theorem blk_1950 (m : ℕ) (hlo : 1950 ≤ m) (hhi : m ≤ 1999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,10,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,20,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,27,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,21,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,14,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,23,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,21,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,6,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,21,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,34,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,34,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_2000 (m : ℕ) (hlo : 2000 ≤ m) (hhi : m ≤ 2049) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,12,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,25,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,28,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,28,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,21,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,28,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,18,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,13,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,14,43,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2050 (m : ℕ) (hlo : 2050 ≤ m) (hhi : m ≤ 2099) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,5,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,6,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,29,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,25,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,6,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,22,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,6,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,29,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,25,38,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,37,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2100 (m : ℕ) (hlo : 2100 ≤ m) (hhi : m ≤ 2149) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,24,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,27,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,13,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,32,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,32,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨12,18,41,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2150 (m : ℕ) (hlo : 2150 ≤ m) (hhi : m ≤ 2199) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨2,11,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,28,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,28,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,28,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,21,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,17,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,12,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,11,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,24,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,33,33,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,27,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,18,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,24,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,31,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,8,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,31,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_2200 (m : ℕ) (hlo : 2200 ≤ m) (hhi : m ≤ 2249) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,9,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,31,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,28,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,14,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,9,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,15,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,43,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2250 (m : ℕ) (hlo : 2250 ≤ m) (hhi : m ≤ 2299) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,15,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,20,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,20,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,24,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,15,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,30,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,13,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,47,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2300 (m : ℕ) (hlo : 2300 ≤ m) (hhi : m ≤ 2349) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,19,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,17,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,10,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,9,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,30,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,11,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨15,21,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,45,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2350 (m : ℕ) (hlo : 2350 ≤ m) (hhi : m ≤ 2399) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,18,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,11,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,26,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,26,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,26,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,29,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,18,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,29,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨8,25,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,29,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,18,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,34,35,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,34,35,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,32,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,32,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,32,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,25,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_2400 (m : ℕ) (hlo : 2400 ≤ m) (hhi : m ≤ 2449) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,10,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,4,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,29,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,48,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2450 (m : ℕ) (hlo : 2450 ≤ m) (hhi : m ≤ 2499) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,7,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,34,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,12,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,33,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,11,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,33,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,32,38,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,21,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,19,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨8,30,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,13,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,25,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,27,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,27,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,47,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2500 (m : ℕ) (hlo : 2500 ≤ m) (hhi : m ≤ 2549) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,11,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,24,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,17,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,21,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,35,36,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,6,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨15,17,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,5,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,18,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,12,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,11,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,50,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2550 (m : ℕ) (hlo : 2550 ≤ m) (hhi : m ≤ 2599) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,7,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,16,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,8,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,13,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,25,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,9,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,13,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,27,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,8,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,35,37,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,37,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_2600 (m : ℕ) (hlo : 2600 ≤ m) (hhi : m ≤ 2649) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,32,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,18,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,28,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,28,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,6,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,31,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,23,46,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2650 (m : ℕ) (hlo : 2650 ≤ m) (hhi : m ≤ 2699) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,7,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,12,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,16,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,6,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,31,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,13,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,8,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,34,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,34,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,34,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,13,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,33,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,33,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,49,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2700 (m : ℕ) (hlo : 2700 ≤ m) (hhi : m ≤ 2749) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,10,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,17,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,22,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,10,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,35,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,39,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,43,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2750 (m : ℕ) (hlo : 2750 ≤ m) (hhi : m ≤ 2799) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,30,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,27,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,12,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,16,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,19,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨9,24,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,13,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,29,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,10,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,19,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,13,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_2800 (m : ℕ) (hlo : 2800 ≤ m) (hhi : m ≤ 2849) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,27,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,14,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,36,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,36,39,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,34,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,34,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,34,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,52,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2850 (m : ℕ) (hlo : 2850 ≤ m) (hhi : m ≤ 2899) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨4,5,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,33,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,19,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,29,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,33,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,29,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,29,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,33,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,24,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,8,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,22,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,16,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,31,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,53,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2900 (m : ℕ) (hlo : 2900 ≤ m) (hhi : m ≤ 2949) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,29,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,36,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,35,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,23,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,35,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,35,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,21,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,11,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨8,8,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,11,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,27,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨7,14,52,by norm_num,by norm_num,by norm_num⟩

private theorem blk_2950 (m : ℕ) (hlo : 2950 ≤ m) (hhi : m ≤ 2999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨3,5,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,12,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,11,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,37,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,37,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,13,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,22,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,31,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,35,42,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,42,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,31,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_3000 (m : ℕ) (hlo : 3000 ≤ m) (hhi : m ≤ 3049) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,13,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,14,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,20,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,31,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,9,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,14,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,17,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,27,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,14,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,27,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,38,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,21,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,32,45,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3050 (m : ℕ) (hlo : 3050 ≤ m) (hhi : m ≤ 3099) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,5,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,32,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,4,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,32,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,21,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,16,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,11,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,26,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,26,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,26,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,27,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,21,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,34,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,28,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,53,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3100 (m : ℕ) (hlo : 3100 ≤ m) (hhi : m ≤ 3149) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,34,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,17,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,33,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,34,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,33,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,39,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,40,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,33,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,56,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3150 (m : ℕ) (hlo : 3150 ≤ m) (hhi : m ≤ 3199) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨2,11,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,15,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,18,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,33,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,15,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,6,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,19,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,24,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,34,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,34,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,9,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,22,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,34,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,24,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,22,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,13,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_3200 (m : ℕ) (hlo : 3200 ≤ m) (hhi : m ≤ 3249) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,39,41,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,41,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,23,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,20,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,37,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,14,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,27,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,25,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,27,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,18,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,29,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,10,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,29,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,57,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3250 (m : ℕ) (hlo : 3250 ≤ m) (hhi : m ≤ 3299) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,1,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,14,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,34,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,6,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,16,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,29,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,22,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,57,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3300 (m : ℕ) (hlo : 3300 ≤ m) (hhi : m ≤ 3349) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,13,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,30,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,17,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,36,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,36,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,36,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,30,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,32,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,29,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,9,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,57,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3350 (m : ℕ) (hlo : 3350 ≤ m) (hhi : m ≤ 3399) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,10,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,23,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,31,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,31,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,37,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,12,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,37,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_3400 (m : ℕ) (hlo : 3400 ≤ m) (hhi : m ≤ 3449) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,6,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,12,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,37,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,5,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,11,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,6,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,37,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,19,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,36,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,13,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,37,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,27,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,27,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,25,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,17,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,29,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,40,43,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3450 (m : ℕ) (hlo : 3450 ≤ m) (hhi : m ≤ 3499) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,40,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,29,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,40,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,39,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,25,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,31,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,38,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,38,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,38,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,31,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,28,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,24,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,59,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3500 (m : ℕ) (hlo : 3500 ≤ m) (hhi : m ≤ 3549) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,22,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,16,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,6,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,5,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,15,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,32,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,35,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,39,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,59,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3550 (m : ℕ) (hlo : 3550 ≤ m) (hhi : m ≤ 3599) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨2,39,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,6,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,34,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,34,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,35,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,14,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,23,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,37,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,37,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,28,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,28,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨11,15,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,28,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_3600 (m : ℕ) (hlo : 3600 ≤ m) (hhi : m ≤ 3649) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,11,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,42,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,42,43,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,41,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,41,44,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,18,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,35,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,35,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨10,13,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,35,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,39,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,39,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,35,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,9,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,27,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,60,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3650 (m : ℕ) (hlo : 3650 ≤ m) (hhi : m ≤ 3699) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,13,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,34,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,27,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨15,29,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,23,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,27,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,37,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,13,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,11,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,9,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,14,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,18,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,14,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,21,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,36,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,43,43,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,57,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3700 (m : ℕ) (hlo : 3700 ≤ m) (hhi : m ≤ 3749) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,26,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,26,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,26,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,24,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,23,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,40,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,30,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,32,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,22,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,38,48,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3750 (m : ℕ) (hlo : 3750 ≤ m) (hhi : m ≤ 3799) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨2,5,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,12,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,27,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,13,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,25,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨9,10,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,23,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,42,45,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,42,45,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,33,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,41,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,41,46,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_3800 (m : ℕ) (hlo : 3800 ≤ m) (hhi : m ≤ 3849) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,41,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,28,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,28,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,18,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,30,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,28,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,7,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,35,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,15,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,35,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,32,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,32,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,35,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,32,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,9,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,15,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,62,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3850 (m : ℕ) (hlo : 3850 ≤ m) (hhi : m ≤ 3899) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨5,15,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,11,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,23,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,29,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,31,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,25,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,20,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,31,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,36,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,33,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,53,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3900 (m : ℕ) (hlo : 3900 ≤ m) (hhi : m ≤ 3949) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,36,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,33,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,40,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,36,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,33,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,25,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,40,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,33,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,13,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,28,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,35,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,35,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨9,16,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,35,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,13,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,24,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,14,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,24,58,by norm_num,by norm_num,by norm_num⟩

private theorem blk_3950 (m : ℕ) (hlo : 3950 ≤ m) (hhi : m ≤ 3999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨2,15,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,10,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,35,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨7,8,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,21,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨11,11,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,16,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,31,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,25,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,12,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_4000 (m : ℕ) (hlo : 4000 ≤ m) (hhi : m ≤ 4049) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,40,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,40,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,6,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,13,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,39,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,39,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,17,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,13,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,39,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,35,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,30,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,35,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,35,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,32,55,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4050 (m : ℕ) (hlo : 4050 ≤ m) (hhi : m ≤ 4099) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,9,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,44,46,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,43,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,43,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,24,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,43,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,32,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,24,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,43,47,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,37,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,37,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,10,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,34,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,22,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,19,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,37,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,27,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,63,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4100 (m : ℕ) (hlo : 4100 ≤ m) (hhi : m ≤ 4149) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,27,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,25,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,33,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,12,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,33,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,39,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,39,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,39,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,17,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,35,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,57,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4150 (m : ℕ) (hlo : 4150 ≤ m) (hhi : m ≤ 4199) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,30,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,43,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,43,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,25,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,26,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,26,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,18,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,26,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,14,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,37,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,34,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,34,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,34,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,37,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨12,18,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,34,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,9,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_4200 (m : ℕ) (hlo : 4200 ≤ m) (hhi : m ≤ 4249) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,40,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,40,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,19,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,36,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,27,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,27,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,35,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,36,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,27,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,12,64,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4250 (m : ℕ) (hlo : 4250 ≤ m) (hhi : m ≤ 4299) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,5,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,38,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,38,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,38,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,13,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,32,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,13,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,41,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,41,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,41,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,24,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,65,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4300 (m : ℕ) (hlo : 4300 ≤ m) (hhi : m ≤ 4349) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,24,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,18,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,40,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,18,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,40,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,8,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,14,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,18,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,29,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,27,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,27,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,19,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,44,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,33,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,44,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,33,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,27,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,43,50,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4350 (m : ℕ) (hlo : 4350 ≤ m) (hhi : m ≤ 4399) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,43,50,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,33,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,35,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,33,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,12,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,11,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,23,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,12,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,19,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,33,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,32,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,6,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,26,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,26,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_4400 (m : ℕ) (hlo : 4400 ≤ m) (hhi : m ≤ 4449) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,26,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨8,33,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,40,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,40,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,21,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,6,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,47,47,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,14,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,45,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,45,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,8,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,45,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,36,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,40,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,45,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,31,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,29,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,31,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨8,17,64,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4450 (m : ℕ) (hlo : 4450 ≤ m) (hhi : m ≤ 4499) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,15,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,19,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,22,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,10,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,31,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,25,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,35,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,35,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,16,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,67,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4500 (m : ℕ) (hlo : 4500 ≤ m) (hhi : m ≤ 4549) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,35,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,47,48,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,46,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,46,49,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,29,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,6,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,5,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,15,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨8,25,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,21,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,39,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,65,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4550 (m : ℕ) (hlo : 4550 ≤ m) (hhi : m ≤ 4599) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,18,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,39,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,18,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,31,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,29,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,31,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,29,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,8,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,27,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,27,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,29,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,15,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,41,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,41,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_4600 (m : ℕ) (hlo : 4600 ≤ m) (hhi : m ≤ 4649) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,41,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,19,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,25,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,10,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,41,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,27,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,11,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,46,50,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,37,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,45,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,45,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,45,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,45,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,34,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,34,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,37,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,68,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4650 (m : ℕ) (hlo : 4650 ≤ m) (hhi : m ≤ 4699) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,5,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,45,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,39,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,6,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,13,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,5,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,6,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,21,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,41,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,18,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,31,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,33,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,31,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,38,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,38,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,38,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,63,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4700 (m : ℕ) (hlo : 4700 ≤ m) (hhi : m ≤ 4749) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,14,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,27,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,35,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,22,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,45,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,45,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,35,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,37,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,40,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,45,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,15,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,9,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,37,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,27,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,68,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4750 (m : ℕ) (hlo : 4750 ≤ m) (hhi : m ≤ 4799) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨6,15,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,28,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,23,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,17,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨7,40,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,42,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,42,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_4800 (m : ℕ) (hlo : 4800 ≤ m) (hhi : m ≤ 4849) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,49,49,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,17,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,31,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,38,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,41,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,41,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,18,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,17,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,31,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,41,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,45,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,45,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,24,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,45,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,22,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,14,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,68,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4850 (m : ℕ) (hlo : 4850 ≤ m) (hhi : m ≤ 4899) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,19,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,44,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,19,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨7,38,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,19,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,30,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,43,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,43,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,34,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,34,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,20,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,36,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,20,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,43,55,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4900 (m : ℕ) (hlo : 4900 ≤ m) (hhi : m ≤ 4949) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,12,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,11,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨21,35,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,12,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,43,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,33,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,45,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,45,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,45,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,35,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,70,by norm_num,by norm_num,by norm_num⟩

private theorem blk_4950 (m : ℕ) (hlo : 4950 ≤ m) (hhi : m ≤ 4999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,7,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,44,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,44,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,27,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,14,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,37,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,35,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,22,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,37,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,27,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,19,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,32,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,32,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,30,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,22,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_5000 (m : ℕ) (hlo : 5000 ≤ m) (hhi : m ≤ 5049) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,39,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,30,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,39,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,28,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,28,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,39,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,42,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,42,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,16,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,42,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,23,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,15,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,11,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,42,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,71,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5050 (m : ℕ) (hlo : 5050 ≤ m) (hhi : m ≤ 5099) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,3,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,12,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,33,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,33,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,44,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,40,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,40,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,33,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,18,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,6,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,43,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,43,57,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5100 (m : ℕ) (hlo : 5100 ≤ m) (hhi : m ≤ 5149) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,50,51,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,50,51,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,43,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,22,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,18,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,48,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,48,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,25,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,39,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,42,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,39,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,22,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,42,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,9,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,25,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,39,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,28,66,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5150 (m : ℕ) (hlo : 5150 ≤ m) (hhi : m ≤ 5199) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨3,10,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨13,15,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,9,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,26,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,26,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,26,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,20,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨15,18,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,26,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,20,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,11,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,43,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,26,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨13,42,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,31,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,35,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_5200 (m : ℕ) (hlo : 5200 ≤ m) (hhi : m ≤ 5249) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,50,52,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,21,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,37,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,37,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,6,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,27,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,18,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,13,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,27,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,6,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,35,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,47,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,47,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,14,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,39,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,68,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5250 (m : ℕ) (hlo : 5250 ≤ m) (hhi : m ≤ 5299) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,25,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,39,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,34,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,22,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,30,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,25,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,47,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,9,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,28,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,45,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,45,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,28,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,45,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,41,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,41,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,45,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,19,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,38,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,10,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,23,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,69,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5300 (m : ℕ) (hlo : 5300 ≤ m) (hhi : m ≤ 5349) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,15,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨11,31,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,50,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,50,53,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,50,53,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,33,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,31,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,35,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,33,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,35,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,31,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,4,73,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5350 (m : ℕ) (hlo : 5350 ≤ m) (hhi : m ≤ 5399) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨3,21,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,13,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,4,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,6,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,5,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,23,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,42,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,21,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,34,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,34,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,22,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,25,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,30,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_5400 (m : ℕ) (hlo : 5400 ≤ m) (hhi : m ≤ 5449) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,36,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,30,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,19,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,38,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,38,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,44,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,44,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,44,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,38,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,50,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,49,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,49,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,10,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,15,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,49,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,26,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,26,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨15,27,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,33,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,43,60,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5450 (m : ℕ) (hlo : 5450 ≤ m) (hhi : m ≤ 5499) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,11,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,43,60,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,11,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,20,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,47,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,47,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,33,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,47,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,47,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,29,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,33,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,12,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,11,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,27,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨12,13,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,73,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5500 (m : ℕ) (hlo : 5500 ≤ m) (hhi : m ≤ 5549) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,45,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,45,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,18,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,45,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,32,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,32,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,45,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,51,54,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,51,54,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,36,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,36,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,13,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,36,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,45,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,30,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,49,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,49,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,27,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,45,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,13,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,19,72,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5550 (m : ℕ) (hlo : 5550 ≤ m) (hhi : m ≤ 5599) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨5,7,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,48,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,9,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,48,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,8,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,40,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,47,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,47,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,10,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,33,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,35,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,33,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,16,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,35,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,20,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,37,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_5600 (m : ℕ) (hlo : 5600 ≤ m) (hhi : m ≤ 5649) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,29,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,40,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,29,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,42,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,37,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,29,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,11,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,33,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,17,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,50,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,3,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,32,68,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5650 (m : ℕ) (hlo : 5650 ≤ m) (hhi : m ≤ 5699) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,5,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,18,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,44,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,44,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,6,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,25,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,38,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,38,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,22,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,14,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,25,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,28,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,6,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,43,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,43,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,40,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,8,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,73,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5700 (m : ℕ) (hlo : 5700 ≤ m) (hhi : m ≤ 5749) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,15,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,43,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,35,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,35,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,26,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,26,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,26,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,31,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,31,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,42,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,42,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,51,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,51,56,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,35,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,29,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,50,57,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5750 (m : ℕ) (hlo : 5750 ≤ m) (hhi : m ≤ 5799) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,50,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,50,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,20,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,29,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,50,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,24,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,11,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,35,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,12,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,21,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,11,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,9,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,17,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨8,42,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,13,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_5800 (m : ℕ) (hlo : 5800 ≤ m) (hhi : m ≤ 5849) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,21,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨11,19,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,22,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,43,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,43,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,43,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,7,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,14,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨8,12,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,53,55,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,53,55,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨15,24,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,43,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,25,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,35,68,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5850 (m : ℕ) (hlo : 5850 ≤ m) (hhi : m ≤ 5899) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,15,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,35,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,31,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,50,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,23,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,45,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,45,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,45,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,23,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,15,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,39,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,29,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,16,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,29,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,50,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,16,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,29,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,39,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,45,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,15,75,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5900 (m : ℕ) (hlo : 5900 ≤ m) (hhi : m ≤ 5949) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,11,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,39,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,41,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,41,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,24,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,41,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,27,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,12,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,27,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,32,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,3,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,18,75,by norm_num,by norm_num,by norm_num⟩

private theorem blk_5950 (m : ℕ) (hlo : 5950 ≤ m) (hhi : m ≤ 5999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,18,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,52,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,40,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,5,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,22,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,52,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,28,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,5,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨11,15,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,6,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,28,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,50,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,50,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,50,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,19,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,33,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,45,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,45,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,8,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,45,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_6000 (m : ℕ) (hlo : 6000 ≤ m) (hhi : m ≤ 6049) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,31,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,23,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,23,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨8,18,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,15,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,31,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,23,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨6,19,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,31,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,16,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,20,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,41,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,41,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,41,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,8,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,45,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,10,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,41,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨9,28,72,by norm_num,by norm_num,by norm_num⟩

private theorem blk_6050 (m : ℕ) (hlo : 6050 ≤ m) (hhi : m ≤ 6099) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,11,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,47,62,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,47,62,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,36,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,36,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,27,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,38,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,21,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,43,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,43,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,12,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,43,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,17,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,51,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,51,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,40,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,40,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,51,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,3,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,77,by norm_num,by norm_num,by norm_num⟩

private theorem blk_6100 (m : ℕ) (hlo : 6100 ≤ m) (hhi : m ≤ 6149) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,25,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,25,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,25,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,36,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,28,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,28,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,21,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,28,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,5,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,45,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,49,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,49,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,14,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,33,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,33,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,19,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,31,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,31,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,49,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,78,by norm_num,by norm_num,by norm_num⟩

private theorem blk_6150 (m : ℕ) (hlo : 6150 ≤ m) (hhi : m ≤ 6199) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨5,14,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,8,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,15,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,44,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,44,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,9,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,29,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,53,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,53,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,20,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,47,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,47,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,9,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,47,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,16,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,47,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,16,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,9,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,10,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,16,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,29,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,34,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,34,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_6200 (m : ℕ) (hlo : 6200 ≤ m) (hhi : m ≤ 6249) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,24,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,24,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,47,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,11,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,32,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,24,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,33,71,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,46,64,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,11,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,21,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,17,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,50,61,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,50,61,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,40,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,17,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,30,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,30,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,30,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,17,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,15,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,12,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,30,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,0,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,1,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,2,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,2,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,2,79,by norm_num,by norm_num,by norm_num⟩

private theorem blk_6250 (m : ℕ) (hlo : 6250 ≤ m) (hhi : m ≤ 6299) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨0,3,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,3,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,13,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,4,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,4,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,3,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,22,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,13,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,30,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,5,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,37,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,37,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,33,72,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,55,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,55,57,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,6,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,6,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,14,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,39,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,37,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,39,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,14,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,7,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,7,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,44,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,7,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨10,34,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,39,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,7,79,by norm_num,by norm_num,by norm_num⟩

private theorem blk_6300 (m : ℕ) (hlo : 6300 ≤ m) (hhi : m ≤ 6349) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,26,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,26,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,8,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,8,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,39,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,15,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,15,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,8,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,7,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,29,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,29,74,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,29,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,9,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,15,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,9,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,20,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,20,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,20,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,15,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,36,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,43,67,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,43,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,10,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,10,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,38,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,36,71,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,43,67,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,16,78,by norm_num,by norm_num,by norm_num⟩

private theorem blk_6350 (m : ℕ) (hlo : 6350 ≤ m) (hhi : m ≤ 6399) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨3,10,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,32,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,27,75,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,27,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,32,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,27,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,40,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,11,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,11,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,40,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,11,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨4,32,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,21,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,21,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,17,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,17,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,30,74,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨4,11,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,21,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,45,66,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,45,66,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,12,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,12,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,11,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,55,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,55,58,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,55,58,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,12,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,21,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,54,59,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,54,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))

private theorem blk_6400 (m : ℕ) (hlo : 6400 ≤ m) (hhi : m ≤ 6449) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,1,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,1,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨7,27,75,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,2,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,54,59,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,3,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,13,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,13,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,22,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,22,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,4,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,33,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,33,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,39,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,39,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,5,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,5,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,33,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,5,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,39,70,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨5,18,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,47,65,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,47,65,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,14,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,14,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,14,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,41,69,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,41,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,19,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,19,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,7,80,by norm_num,by norm_num,by norm_num⟩

private theorem blk_6450 (m : ℕ) (hlo : 6450 ≤ m) (hhi : m ≤ 6499) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact Or.inr ⟨1,7,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,41,69,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,26,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,19,78,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨6,39,70,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,23,77,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,23,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,26,76,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨2,23,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨1,8,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,15,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,15,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,50,63,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,50,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,43,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,43,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,15,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,43,68,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,50,63,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,9,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,9,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,23,77,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,34,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨1,34,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨2,34,73,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,9,80,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨5,15,79,by norm_num,by norm_num,by norm_num⟩
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨3,20,78,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨3,34,73,by norm_num,by norm_num,by norm_num⟩
  · exact absurd hr (no7 (by norm_num))
  · exact absurd (by norm_num) h4
  · exact Or.inr ⟨0,16,79,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨0,57,57,by norm_num,by norm_num,by norm_num⟩
  · exact Or.inr ⟨9,33,73,by norm_num,by norm_num,by norm_num⟩

private theorem blk_6500 (m : ℕ) (hlo : 6500 ≤ m) (hhi : m ≤ 6500) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  interval_cases m
  · exact absurd (by norm_num) h4

private theorem grp_0 (m : ℕ) (hlo : 0 ≤ m) (hhi : m ≤ 999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  rcases Nat.lt_or_ge m 50 with g49 | g49
  · exact blk_0 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 100 with g99 | g99
  · exact blk_50 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 150 with g149 | g149
  · exact blk_100 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 200 with g199 | g199
  · exact blk_150 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 250 with g249 | g249
  · exact blk_200 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 300 with g299 | g299
  · exact blk_250 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 350 with g349 | g349
  · exact blk_300 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 400 with g399 | g399
  · exact blk_350 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 450 with g449 | g449
  · exact blk_400 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 500 with g499 | g499
  · exact blk_450 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 550 with g549 | g549
  · exact blk_500 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 600 with g599 | g599
  · exact blk_550 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 650 with g649 | g649
  · exact blk_600 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 700 with g699 | g699
  · exact blk_650 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 750 with g749 | g749
  · exact blk_700 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 800 with g799 | g799
  · exact blk_750 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 850 with g849 | g849
  · exact blk_800 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 900 with g899 | g899
  · exact blk_850 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 950 with g949 | g949
  · exact blk_900 m (by omega) (by omega) h4 hr
  exact blk_950 m (by omega) (by omega) h4 hr

private theorem grp_1000 (m : ℕ) (hlo : 1000 ≤ m) (hhi : m ≤ 1999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  rcases Nat.lt_or_ge m 1050 with g1049 | g1049
  · exact blk_1000 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1100 with g1099 | g1099
  · exact blk_1050 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1150 with g1149 | g1149
  · exact blk_1100 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1200 with g1199 | g1199
  · exact blk_1150 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1250 with g1249 | g1249
  · exact blk_1200 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1300 with g1299 | g1299
  · exact blk_1250 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1350 with g1349 | g1349
  · exact blk_1300 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1400 with g1399 | g1399
  · exact blk_1350 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1450 with g1449 | g1449
  · exact blk_1400 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1500 with g1499 | g1499
  · exact blk_1450 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1550 with g1549 | g1549
  · exact blk_1500 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1600 with g1599 | g1599
  · exact blk_1550 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1650 with g1649 | g1649
  · exact blk_1600 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1700 with g1699 | g1699
  · exact blk_1650 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1750 with g1749 | g1749
  · exact blk_1700 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1800 with g1799 | g1799
  · exact blk_1750 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1850 with g1849 | g1849
  · exact blk_1800 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1900 with g1899 | g1899
  · exact blk_1850 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 1950 with g1949 | g1949
  · exact blk_1900 m (by omega) (by omega) h4 hr
  exact blk_1950 m (by omega) (by omega) h4 hr

private theorem grp_2000 (m : ℕ) (hlo : 2000 ≤ m) (hhi : m ≤ 2999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  rcases Nat.lt_or_ge m 2050 with g2049 | g2049
  · exact blk_2000 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2100 with g2099 | g2099
  · exact blk_2050 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2150 with g2149 | g2149
  · exact blk_2100 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2200 with g2199 | g2199
  · exact blk_2150 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2250 with g2249 | g2249
  · exact blk_2200 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2300 with g2299 | g2299
  · exact blk_2250 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2350 with g2349 | g2349
  · exact blk_2300 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2400 with g2399 | g2399
  · exact blk_2350 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2450 with g2449 | g2449
  · exact blk_2400 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2500 with g2499 | g2499
  · exact blk_2450 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2550 with g2549 | g2549
  · exact blk_2500 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2600 with g2599 | g2599
  · exact blk_2550 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2650 with g2649 | g2649
  · exact blk_2600 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2700 with g2699 | g2699
  · exact blk_2650 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2750 with g2749 | g2749
  · exact blk_2700 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2800 with g2799 | g2799
  · exact blk_2750 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2850 with g2849 | g2849
  · exact blk_2800 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2900 with g2899 | g2899
  · exact blk_2850 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2950 with g2949 | g2949
  · exact blk_2900 m (by omega) (by omega) h4 hr
  exact blk_2950 m (by omega) (by omega) h4 hr

private theorem grp_3000 (m : ℕ) (hlo : 3000 ≤ m) (hhi : m ≤ 3999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  rcases Nat.lt_or_ge m 3050 with g3049 | g3049
  · exact blk_3000 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3100 with g3099 | g3099
  · exact blk_3050 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3150 with g3149 | g3149
  · exact blk_3100 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3200 with g3199 | g3199
  · exact blk_3150 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3250 with g3249 | g3249
  · exact blk_3200 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3300 with g3299 | g3299
  · exact blk_3250 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3350 with g3349 | g3349
  · exact blk_3300 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3400 with g3399 | g3399
  · exact blk_3350 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3450 with g3449 | g3449
  · exact blk_3400 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3500 with g3499 | g3499
  · exact blk_3450 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3550 with g3549 | g3549
  · exact blk_3500 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3600 with g3599 | g3599
  · exact blk_3550 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3650 with g3649 | g3649
  · exact blk_3600 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3700 with g3699 | g3699
  · exact blk_3650 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3750 with g3749 | g3749
  · exact blk_3700 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3800 with g3799 | g3799
  · exact blk_3750 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3850 with g3849 | g3849
  · exact blk_3800 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3900 with g3899 | g3899
  · exact blk_3850 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3950 with g3949 | g3949
  · exact blk_3900 m (by omega) (by omega) h4 hr
  exact blk_3950 m (by omega) (by omega) h4 hr

private theorem grp_4000 (m : ℕ) (hlo : 4000 ≤ m) (hhi : m ≤ 4999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  rcases Nat.lt_or_ge m 4050 with g4049 | g4049
  · exact blk_4000 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4100 with g4099 | g4099
  · exact blk_4050 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4150 with g4149 | g4149
  · exact blk_4100 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4200 with g4199 | g4199
  · exact blk_4150 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4250 with g4249 | g4249
  · exact blk_4200 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4300 with g4299 | g4299
  · exact blk_4250 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4350 with g4349 | g4349
  · exact blk_4300 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4400 with g4399 | g4399
  · exact blk_4350 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4450 with g4449 | g4449
  · exact blk_4400 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4500 with g4499 | g4499
  · exact blk_4450 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4550 with g4549 | g4549
  · exact blk_4500 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4600 with g4599 | g4599
  · exact blk_4550 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4650 with g4649 | g4649
  · exact blk_4600 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4700 with g4699 | g4699
  · exact blk_4650 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4750 with g4749 | g4749
  · exact blk_4700 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4800 with g4799 | g4799
  · exact blk_4750 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4850 with g4849 | g4849
  · exact blk_4800 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4900 with g4899 | g4899
  · exact blk_4850 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4950 with g4949 | g4949
  · exact blk_4900 m (by omega) (by omega) h4 hr
  exact blk_4950 m (by omega) (by omega) h4 hr

private theorem grp_5000 (m : ℕ) (hlo : 5000 ≤ m) (hhi : m ≤ 5999) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  rcases Nat.lt_or_ge m 5050 with g5049 | g5049
  · exact blk_5000 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5100 with g5099 | g5099
  · exact blk_5050 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5150 with g5149 | g5149
  · exact blk_5100 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5200 with g5199 | g5199
  · exact blk_5150 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5250 with g5249 | g5249
  · exact blk_5200 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5300 with g5299 | g5299
  · exact blk_5250 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5350 with g5349 | g5349
  · exact blk_5300 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5400 with g5399 | g5399
  · exact blk_5350 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5450 with g5449 | g5449
  · exact blk_5400 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5500 with g5499 | g5499
  · exact blk_5450 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5550 with g5549 | g5549
  · exact blk_5500 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5600 with g5599 | g5599
  · exact blk_5550 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5650 with g5649 | g5649
  · exact blk_5600 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5700 with g5699 | g5699
  · exact blk_5650 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5750 with g5749 | g5749
  · exact blk_5700 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5800 with g5799 | g5799
  · exact blk_5750 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5850 with g5849 | g5849
  · exact blk_5800 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5900 with g5899 | g5899
  · exact blk_5850 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5950 with g5949 | g5949
  · exact blk_5900 m (by omega) (by omega) h4 hr
  exact blk_5950 m (by omega) (by omega) h4 hr

private theorem grp_6000 (m : ℕ) (hlo : 6000 ≤ m) (hhi : m ≤ 6500) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  rcases Nat.lt_or_ge m 6050 with g6049 | g6049
  · exact blk_6000 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 6100 with g6099 | g6099
  · exact blk_6050 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 6150 with g6149 | g6149
  · exact blk_6100 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 6200 with g6199 | g6199
  · exact blk_6150 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 6250 with g6249 | g6249
  · exact blk_6200 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 6300 with g6299 | g6299
  · exact blk_6250 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 6350 with g6349 | g6349
  · exact blk_6300 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 6400 with g6399 | g6399
  · exact blk_6350 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 6450 with g6449 | g6449
  · exact blk_6400 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 6500 with g6499 | g6499
  · exact blk_6450 m (by omega) (by omega) h4 hr
  exact blk_6500 m (by omega) (by omega) h4 hr

private theorem small (m : ℕ) (hlo : 0 ≤ m) (hhi : m ≤ 6500) (h4 : ¬ 4 ∣ m) (hr : (∃ x y z : ℕ, m=x^2+y^2+z^2)) :
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2 := by
  rcases Nat.lt_or_ge m 1000 with g999 | g999
  · exact grp_0 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 2000 with g1999 | g1999
  · exact grp_1000 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 3000 with g2999 | g2999
  · exact grp_2000 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 4000 with g3999 | g3999
  · exact grp_3000 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 5000 with g4999 | g4999
  · exact grp_4000 m (by omega) (by omega) h4 hr
  rcases Nat.lt_or_ge m 6000 with g5999 | g5999
  · exact grp_5000 m (by omega) (by omega) h4 hr
  exact grp_6000 m (by omega) (by omega) h4 hr

/-- The finite range `m ≤ 6500` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 6500 → ¬ 4 ∣ m → (∃ x y z : ℕ, m=x^2+y^2+z^2) →
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2

/-- The open range `m > 6500`. -/
def H2 : Prop :=
  ∀ m : ℕ, 6500 < m → ¬ 4 ∣ m → (∃ x y z : ℕ, m=x^2+y^2+z^2) →
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2

theorem H1_holds : H1 := fun m hle h4 hr => small m (Nat.zero_le m) hle h4 hr

theorem main : H1 → H2 → OMA.R_oeis_a375204_R1_H3_R1.H2 := by
  intro h1 h2 m h4 hr
  by_cases hle : m ≤ 6500
  · exact h1 m hle h4 hr
  · exact h2 m (by omega) h4 hr

end OMA.R_oeis_a375204_R1_H3_R1_H2_R1
