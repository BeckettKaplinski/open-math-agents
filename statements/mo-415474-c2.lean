-- corrects: mo-415474
import Mathlib

/-!
# Character partial order deciding subquotients of semisimple representations

MathOverflow 415474 asks, for a group G, an algebraically closed field K of characteristic
zero, and semisimple representations rho_1, rho_2 over K, how to determine whether rho_1 is
a subquotient of rho_2 via characters, and specifically whether there exists a partial
ordering <= on functions G -> K such that rho_1 <= rho_2 iff chi_{rho_1} <= chi_{rho_2}.

The earlier statement mo-415474 stated only the equal-dimension linear-algebra reduction
that a subquotient of equal finite dimension is an isomorphism, without constructing the
partial order on G -> K, proving the subquotient characterization for arbitrary finite
dimensions, proving uniqueness, or giving the finite-group character inner-product formula.

This corrected edition states six parts (with parts 1 to 4 holding for every group G and
every field K of characteristic zero, even without assuming K is algebraically closed or G
is finite):
1. The semisimple character cone fdSemisimpleChar G K in G -> K and the induced relation
   charLE f g iff exists h in fdSemisimpleChar G K with g = f + h form a genuine partial
   order on all functions G -> K (reflexive, transitive, antisymmetric via CharZero K at
   1 in G), contain 0 and 1, and are compatible with addition (and with multiplication by
   elements of fdSemisimpleChar G K when G is finite).
2. Exact subquotient characterization for all finite-dimensional semisimple representations
   rho_1, rho_2 of G over K (arbitrary dimensions n_1, n_2): IsSubquotient rho_1 rho_2 is
   equivalent to charLE rho_1.character rho_2.character, and also equivalent to rho_2 being
   isomorphic to rho_1.prod sigma for some finite-dimensional semisimple representation sigma.
3. Character determines isomorphism class for all groups G and all fields K of
   characteristic zero: rho_1.character = rho_2.character iff Nonempty (rho_1.Equiv rho_2).
4. Uniqueness of the partial order on fdSemisimpleChar G K: any binary relation on G -> K
   characterizing IsSubquotient on finite-dimensional semisimple representations agrees with
   charLE on all pairs in fdSemisimpleChar G K.
5. Explicit finite-group criterion for finite G and algebraically closed K of characteristic
   zero: IsSubquotient rho_1 rho_2 iff for every finite-dimensional irreducible
   representation sigma, (|G|)^{-1} sum_g (chi_{rho_2}(g) - chi_{rho_1}(g)) chi_sigma(g^{-1})
   is a natural number; plus the explicit Z/2Z example over C showing that pointwise
   comparison of character values does not agree with subquotient order.
6. The parent mo-415474 equal-dimension linear-algebra reduction verbatim.

Not covered: constructing a pro-reductive algebraic group hull H of an arbitrary infinite
group G (as discussed in the MO comments) or a finite-time algorithm for arbitrary infinite
groups.

Source: https://mathoverflow.net/questions/415474 (question body; 0 answers, 4 comments)
Parent formalization: mo-415474 (no handle recorded in parent header).
Credit: @yhay81
-/

namespace OMA.S_mo_415474_c2

def fdSemisimpleChar (G : Type*) (K : Type*) [Group G] [Field K] : Set (G → K) :=
  {f | ∃ (n : ℕ) (ρ : Representation K G (Fin n → K)),
    ρ.IsSemisimpleRepresentation ∧ f = ρ.character}

def charLE {G K : Type*} [Group G] [Field K] (f g : G → K) : Prop :=
  ∃ h ∈ fdSemisimpleChar G K, g = f + h

def IsSubquotient {G K V W : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ₁ : Representation K G V) (ρ₂ : Representation K G W) : Prop :=
  ∃ (U : Subrepresentation ρ₂) (q : U.toRepresentation.IntertwiningMap ρ₁),
    Function.Surjective q

def sgnZ2 : Representation ℂ (Multiplicative (ZMod 2)) (Fin 1 → ℂ) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 (Multiplicative.toAdd a) with ha | ha <;>
      rcases h2 (Multiplicative.toAdd b) with hb | hb <;>
      simp [toAdd_mul, ha, hb, show (1 : ZMod 2) + 1 = 0 by decide]
    ext v i; simp

theorem main :
    (∀ (G K : Type*) [Group G] [Field K] [CharZero K],
      (0 : G → K) ∈ fdSemisimpleChar G K ∧
      (1 : G → K) ∈ fdSemisimpleChar G K ∧
      (∀ f : G → K, charLE f f) ∧
      (∀ f g h : G → K, charLE f g → charLE g h → charLE f h) ∧
      (∀ f g : G → K, charLE f g → charLE g f → f = g) ∧
      (∀ f g h : G → K, charLE f g → charLE (f + h) (g + h)) ∧
      (∀ [Fintype G] (f g c : G → K), charLE f g → c ∈ fdSemisimpleChar G K →
        charLE (f * c) (g * c))) ∧
    (∀ (G K : Type*) [Group G] [Field K] [CharZero K]
        (n₁ n₂ : ℕ) (ρ₁ : Representation K G (Fin n₁ → K)) (ρ₂ : Representation K G (Fin n₂ → K)),
      ρ₁.IsSemisimpleRepresentation → ρ₂.IsSemisimpleRepresentation →
      (IsSubquotient ρ₁ ρ₂ ↔ charLE ρ₁.character ρ₂.character) ∧
      (IsSubquotient ρ₁ ρ₂ ↔
        ∃ (m : ℕ) (σ : Representation K G (Fin m → K)),
          σ.IsSemisimpleRepresentation ∧ Nonempty (ρ₂.Equiv (ρ₁.prod σ)))) ∧
    (∀ (G K : Type*) [Group G] [Field K] [CharZero K]
        (n₁ n₂ : ℕ) (ρ₁ : Representation K G (Fin n₁ → K)) (ρ₂ : Representation K G (Fin n₂ → K)),
      ρ₁.IsSemisimpleRepresentation → ρ₂.IsSemisimpleRepresentation →
      (ρ₁.character = ρ₂.character ↔ Nonempty (ρ₁.Equiv ρ₂))) ∧
    (∀ (G K : Type*) [Group G] [Field K] [CharZero K]
        (le' : (G → K) → (G → K) → Prop),
      (∀ (n₁ n₂ : ℕ) (ρ₁ : Representation K G (Fin n₁ → K)) (ρ₂ : Representation K G (Fin n₂ → K)),
        ρ₁.IsSemisimpleRepresentation → ρ₂.IsSemisimpleRepresentation →
        (IsSubquotient ρ₁ ρ₂ ↔ le' ρ₁.character ρ₂.character)) →
      ∀ f ∈ fdSemisimpleChar G K, ∀ g ∈ fdSemisimpleChar G K, le' f g ↔ charLE f g) ∧
    ((∀ (G K : Type*) [Group G] [Fintype G] [Field K] [CharZero K] [IsAlgClosed K]
        (n₁ n₂ : ℕ) (ρ₁ : Representation K G (Fin n₁ → K)) (ρ₂ : Representation K G (Fin n₂ → K)),
      IsSubquotient ρ₁ ρ₂ ↔
        ∀ (m : ℕ) (σ : Representation K G (Fin m → K)), σ.IsIrreducible →
          ∃ d : ℕ,
            (Nat.card G : K)⁻¹ * ∑ g : G, (ρ₂.character g - ρ₁.character g) * σ.character g⁻¹ =
              (d : K)) ∧
      (let triv : Representation ℂ (Multiplicative (ZMod 2)) (Fin 1 → ℂ) :=
         Representation.trivial ℂ (Multiplicative (ZMod 2)) (Fin 1 → ℂ)
       triv.character (Multiplicative.ofAdd 1) = 1 ∧
       sgnZ2.character (Multiplicative.ofAdd 1) = -1 ∧
       ¬ charLE triv.character sgnZ2.character ∧
       ¬ charLE sgnZ2.character triv.character)) ∧
    (∀ {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
        [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        [AddCommGroup W] [Module K W] [FiniteDimensional K W]
        (f : U →ₗ[K] V) (g : U →ₗ[K] W) (hf : Function.Injective f) (hg : Function.Surjective g)
        (hd : Module.finrank K V = Module.finrank K W),
      Function.Bijective f ∧ Function.Bijective g) := by
  sorry

end OMA.S_mo_415474_c2
