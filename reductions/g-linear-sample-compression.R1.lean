import OMAStatements.S_g_linear_sample_compression

/-!
Reduction of `g-linear-sample-compression` handling `d = 0`, empty concept classes, finite
concept classes (`|H| ≤ 2^k`), and monotonicity of compression size:
- `H1`: (a) VC-dimension `0` classes are `0`-compressible; (b) any class contained in a finite
  set of size `≤ 2^k` is `k`-compressible via binary-index encoding; (c) compressibility is
  monotone in `k`.
- `H2`: the open linear sample compression conjecture restricted to nonempty classes with
  `d ≥ 1`.
-/

namespace OMA.R_g_linear_sample_compression_R1

open OMA.S_g_linear_sample_compression

def H1 : Prop :=
  (∀ (X : Type) (H : Set (X → Bool)),
    (∀ A : Finset X, shatters H A → A.card ≤ 0) → compressible H 0) ∧
  (∀ (X : Type) (H : Set (X → Bool)) (k : Nat) (F : Finset (X → Bool)),
    (∀ h ∈ H, h ∈ F) → F.card ≤ 2 ^ k → compressible H k) ∧
  (∀ (X : Type) (H : Set (X → Bool)) (k₁ k₂ : Nat),
    k₁ ≤ k₂ → compressible H k₁ → compressible H k₂)

def H2 : Prop :=
  ∃ C : Nat, ∀ (X : Type) (H : Set (X → Bool)) (d : Nat),
    1 ≤ d → H.Nonempty → (∀ A : Finset X, shatters H A → A.card ≤ d) → compressible H (C * d)

theorem main : H1 → H2 → type_of% @OMA.S_g_linear_sample_compression.main := by
  rintro ⟨hd0, -, hmono⟩ ⟨C, h2⟩
  refine ⟨C, fun X H d hvc => ?_⟩
  by_cases hd : d = 0
  · subst hd
    exact hmono X H 0 (C * 0) (by omega) (hd0 X H hvc)
  · by_cases hne : H.Nonempty
    · exact h2 X H d (by omega) hne hvc
    · have h0 : ∀ A : Finset X, shatters H A → A.card ≤ 0 := by
        intro A hsh
        obtain ⟨h, hh, -⟩ := hsh (fun _ => false)
        exact False.elim (hne ⟨h, hh⟩)
      exact hmono X H 0 (C * d) (by omega) (hd0 X H h0)

end OMA.R_g_linear_sample_compression_R1
