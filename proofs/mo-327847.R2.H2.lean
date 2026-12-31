import OMAReductions.R_mo_327847_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
A permutation commuting with all the right translations is uniquely
determined by the image of one point. For a transitive permutation
action regular modulo its kernel, construct those right translations
directly on the orbit, without choosing a model of the quotient.
-/

theorem OMA.solution : OMA.R_mo_327847_R2.H2 := by
  classical
  intro P X _ _ x a ha hreg v hv g hg
  choose s hs using (show ∀ y, ∃ g, a g x = y from ha)
  apply Equiv.ext
  intro y
  obtain ⟨t, ht⟩ := ha y
  -- Right multiplication by t on the orbit commutes with every left action.
  let r : X → X := fun z => a (s z) y
  have hr (u : P) : r (a u x) = a u y := by
    dsimp [r]
    rw [hreg _ u (hs _)]
  have surj : Function.Surjective r := by
    intro z
    obtain ⟨k, hk⟩ := ha z
    refine ⟨a (k * t⁻¹) x, ?_⟩
    rw [hr, ← ht, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, hk]
  let e := Equiv.ofBijective r (Finite.surjective_iff_bijective.mp surj)
  have comm (k : P) (z : X) : e (a k z) = a k (e z) := by
    change r (a k z) = a k (r z)
    obtain ⟨u, rfl⟩ := ha z
    rw [← Equiv.Perm.mul_apply, ← map_mul, hr, hr, map_mul, Equiv.Perm.mul_apply]
  have hx : e x = y := by simpa [e] using hr 1
  calc
    a g y = e (a g x) := by rw [comm, hx]
    _ = e (v x) := by rw [hg]
    _ = v y := by rw [hv e comm, hx]
