import OMAReductions.R_g_linear_sample_compression_R1
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Function

/-!
A finite obstruction for sample compression with the original joint message budget.
Treat a retained labelled set and its bit list as a colour. Only samples larger
than the budget participate. A minimal failure must have a separate conflicting
neighbour able to use each colour of any given vertex.

The compactness idea goes back to Ben-David and Litman. See also Lemma A.2
of Cai et al., arXiv:2611.25011. Here it is applied to lists of messages.
Credit: @iKzN
-/

namespace OMA.R_g_linear_sample_compression_R1_H2_R1

open OMA.S_g_linear_sample_compression

/-- Finite restrictions with pairwise compatible message fibres suffice.
    The finite family may omit every sample of size at most k. -/
def H1 : Prop :=
  ∀ (X : Type) (H : Set (X → Bool)) (k : ℕ),
    (∀ U : Finset X, ∀ F : Finset (Sample ↥U),
      (∀ S ∈ F, k < S.card ∧ ∃ h ∈ H, agrees (fun u : U => h u) S) →
      ∃ c : Sample ↥U → Sample ↥U × List Bool,
        (∀ S ∈ F, (c S).1 ⊆ S ∧ (c S).1.card + (c S).2.length ≤ k) ∧
        ∀ S ∈ F, ∀ T ∈ F, (∃ x a b, (x, a) ∈ S ∧ (x, b) ∈ T ∧ a ≠ b) → c S ≠ c T) →
    compressible H k

/-- Minimal obstructions for arbitrary vertex lists. Neighbours are distinct
    even for different bit strings on the same retained set. -/
def H2 : Prop :=
  ∀ (I K : Type) [Nonempty K] (L : I → K → Prop) (E : I → I → Prop) (F : Finset I),
    (∀ i j, E i j → E j i) → (∀ i ∈ F, ¬ E i i) →
    (∀ G ⊆ F, G.Nonempty →
      (∀ i ∈ G, ∃ t : {m : K // L i m} ↪ I,
        ∀ m, t m ∈ G ∧ E i (t m) ∧ L (t m) m.val) →
      ∃ c : I → K, (∀ i ∈ G, L i (c i)) ∧ ∀ i ∈ G, ∀ j ∈ G, E i j → c i ≠ c j) →
    ∃ c : I → K, (∀ i ∈ F, L i (c i)) ∧ ∀ i ∈ F, ∀ j ∈ F, E i j → c i ≠ c j

/-- The remaining finite list-colouring question. Each large sample must
    have a matching from its entire message list to conflicting samples. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ (X : Type) [Finite X] (H : Set (X → Bool)) (d : ℕ),
    1 ≤ d → H.Nonempty → (∀ A : Finset X, shatters H A → A.card ≤ d) →
    let k := C * d
    let L := fun (S : Sample X) (m : Sample X × List Bool) =>
      m.1 ⊆ S ∧ m.1.card + m.2.length ≤ k
    let E := fun S T : Sample X => ∃ x a b, (x, a) ∈ S ∧ (x, b) ∈ T ∧ a ≠ b
    ∀ F : Finset (Sample X), F.Nonempty →
      (∀ S ∈ F, k < S.card ∧ ∃ h ∈ H, agrees h S) →
      (∀ S ∈ F, ∃ t : {m : Sample X × List Bool // L S m} ↪ Sample X,
        ∀ m, t m ∈ F ∧ E S (t m) ∧ L (t m) m.val) →
      ∃ c : Sample X → Sample X × List Bool,
        (∀ S ∈ F, L S (c S)) ∧ ∀ S ∈ F, ∀ T ∈ F, E S T → c S ≠ c T

private lemma restrict_vc {X : Type} (H : Set (X → Bool)) (d : ℕ)
    (bound : ∀ A : Finset X, shatters H A → A.card ≤ d) (U : Finset X) :
    ∀ A : Finset ↥U,
      shatters ((fun h : X → Bool => fun u : U => h u) '' H) A → A.card ≤ d := by
  classical
  intro A hA
  let e : ↥U ↪ X := Function.Embedding.subtype _
  rw [← Finset.card_map e]
  apply bound
  intro b
  obtain ⟨_, ⟨h, hh, rfl⟩, hb⟩ := hA (fun u => b u)
  refine ⟨h, hh, ?_⟩
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  exact hb u hu

theorem main : H1 → H2 → H3 → OMA.R_g_linear_sample_compression_R1.H2 := by
  classical
  rintro lift shrink ⟨C, solve⟩
  refine ⟨C, ?_⟩
  intro X H d hd ne bound
  apply lift
  intro U F hF
  let A := (fun h : X → Bool => fun u : U => h u) '' H
  let L := fun (S : Sample ↥U) (m : Sample ↥U × List Bool) =>
    m.1 ⊆ S ∧ m.1.card + m.2.length ≤ C * d
  let E := fun S T : Sample ↥U => ∃ x a b, (x, a) ∈ S ∧ (x, b) ∈ T ∧ a ≠ b
  apply shrink _ _ L E F
  · rintro S T ⟨x, a, b, ha, hb, h⟩
    exact ⟨x, b, a, hb, ha, h.symm⟩
  · rintro S hS ⟨x, a, b, ha, hb, h⟩
    obtain ⟨f, _, hf⟩ := (hF S hS).2
    exact h ((hf _ ha).symm.trans (hf _ hb))
  · intro G sub active dense
    apply solve ↥U A d hd (ne.image _) (restrict_vc H d bound U) G active _ dense
    intro S hS
    obtain ⟨big, f, hf, fit⟩ := hF S (sub hS)
    exact ⟨big, _, ⟨f, hf, rfl⟩, fit⟩

end OMA.R_g_linear_sample_compression_R1_H2_R1
