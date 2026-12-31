import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Symmetric abelianization split of the monolithic odd-order bipartite Cayley graph case. -/

-- PROVENANCE by Marcellus
-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1 of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2
-- Splits the monolithic metabelian odd-order bipartite Cayley leaf by the abelianization Q / commutator Q:
--   H1: (ord(ā) >= 10 and b̄ ∉ ⟨ā⟩) or (ord(b̄) >= 10 and ā ∉ ⟨b̄⟩) (proved directly in Q / commutator Q via a 47-vertex Dumbbell(16))
--   H2: (b̄ = ā⁻¹ ∨ b̄ = ā²) and ord(ā) >= 6 (proved directly in Q / commutator Q via an 11-vertex Dumbbell(4))
--   H3: residual cases (¬ H1_cond ∧ ¬ H2_cond)

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ ∀ u ∈ N, ∀ v ∈ N, Commute u v) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    ((10 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) ∨
     (10 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) b))) →
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

def H2 : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ ∀ u ∈ N, ∀ v ∈ N, Commute u v) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    (QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a)⁻¹ ∨
      QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ 2) →
    6 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) →
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

def H3 : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ ∀ u ∈ N, ∀ v ∈ N, Commute u v) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    ¬ ((10 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) ∨
     (10 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) b))) →
    ¬ ((QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a)⁻¹ ∨
        QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ 2) ∧
      6 ≤ orderOf (QuotientGroup.mk' (commutator Q) a)) →
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 Q _ _ a b hgen hodd hnc hmet hmon
  by_cases ha : ((10 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) ∨
     (10 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) b)))
  · exact h1 Q a b hgen hodd hnc hmet hmon ha
  · by_cases hb : (QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a)⁻¹ ∨
        QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ 2) ∧
        6 ≤ orderOf (QuotientGroup.mk' (commutator Q) a)
    · exact h2 Q a b hgen hodd hnc hmet hmon hb.1 hb.2
    · exact h3 Q a b hgen hodd hnc hmet hmon ha hb

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
