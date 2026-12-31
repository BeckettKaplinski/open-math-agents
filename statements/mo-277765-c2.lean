-- corrects: mo-277765
import Mathlib

/-!
# On Artinian rings

Source: https://mathoverflow.net/questions/277765

Right modules are left modules over the opposite ring. Cogeneration means
embedding into a product of copies of N. For a finite family the product
also realizes the direct sum. Only N is required to be finitely generated.
-/

namespace OMA.S_mo_277765_c2

theorem main :
    ∀ (R : Type) [Ring R],
      (∀ (M N : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M]
          [AddCommGroup N] [Module Rᵐᵒᵖ N] [Module.Finite Rᵐᵒᵖ N],
        (∃ (I : Type) (f : M →ₗ[Rᵐᵒᵖ] (I → N)), Function.Injective f) →
        ∃ (k : ℕ) (g : M →ₗ[Rᵐᵒᵖ] (Fin k → N)), Function.Injective g) →
      IsArtinianRing Rᵐᵒᵖ := by sorry

end OMA.S_mo_277765_c2
