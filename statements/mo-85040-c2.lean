-- corrects: mo-85040
import Mathlib

/-!
# Integer powers in a topological group
https://mathoverflow.net/questions/85040

Use the subtype topology on continuous functions for pointwise convergence.
The closed subgroup test involves no limits of powers. In the compact Hausdorff
case finitely many integer powers suffice as centres at every fixed scale,
and discreteness is equivalent to bounded exponent.
-/

namespace OMA.S_mo_85040_c2
open Topology

abbrev Pointwise (G : Type) [TopologicalSpace G] := {f : G → G // Continuous f}

def powers (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Set (Pointwise G) :=
  Set.range fun n : ℤ => (⟨fun x : G => x ^ n, continuous_zpow n⟩ : Pointwise G)

/-- Underlying functions of the closure taken inside pointwise C(G,G). -/
def operations (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Set (G → G) :=
  Subtype.val '' closure (powers G)

def tube {G : Type} [Group G] (s : Finset G) (U : Set G) (f : G → G) :
    Set (G → G) :=
  {g | ∀ x ∈ s, (f x)⁻¹ * g x ∈ U}

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    (∀ f : Pointwise G, f ∈ closure (powers G) ↔
      ∀ (ι : Type) [Finite ι] (H : Subgroup (ι → G)), IsClosed (H : Set (ι → G)) →
        ∀ x ∈ H, (fun i => f.val (x i)) ∈ H) ∧
    (∀ (f : operations G) (W : Set (operations G)), W ∈ 𝓝 f ↔
      ∃ (s : Finset G) (U : Set G), U ∈ 𝓝 (1 : G) ∧
        ∀ g : operations G, g.val ∈ tube s U f.val → g ∈ W) ∧
    (∀ [CompactSpace G] [T2Space G],
      (∀ (s : Finset G) (U : Set G), U ∈ 𝓝 (1 : G) →
        ∃ t : Finset ℤ, ∀ f ∈ operations G, ∃ n ∈ t, f ∈ tube s U (fun x => x ^ n)) ∧
      (IsDiscrete (operations G) ↔ ∃ m : ℕ, 0 < m ∧ ∀ x : G, x ^ m = 1)) := by sorry

end OMA.S_mo_85040_c2
