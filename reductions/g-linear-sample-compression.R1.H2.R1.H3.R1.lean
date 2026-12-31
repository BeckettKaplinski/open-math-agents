import OMAReductions.R_g_linear_sample_compression_R1_H2_R1
import Mathlib.Data.Finset.Card

/-!
Two-sided conditional stars for sample compression.
With one extra bit in the joint budget, it suffices to colour families in
which every sample has a large star on each side of a fixed reference.
Both stars must persist in every version space conditioned on any u ≤ k
of the sample's records, with threshold k-u. The matching condition still
holds within the remaining family, for all messages of cost at most k.

For related one-sided compression see S. Hanneke, COLT 2024,
https://proceedings.mlr.press/v247/hanneke24a.html .
Credit: @iKzN
-/

namespace OMA.R_g_linear_sample_compression_R1_H2_R1_H3_R1

open OMA.S_g_linear_sample_compression

/-- Opposite labels on two pivotal points would witness VC dimension at least two. -/
private lemma shatter_pair {X : Type} (H : Set (X → Bool)) (r : X → Bool) (hr : r ∈ H)
    (T : Sample X) (real : ∃ f ∈ H, agrees f T) (wrong : ∀ p ∈ T, r p.1 ≠ p.2)
    (pivot : ∀ p ∈ T, ∃ g ∈ H, g p.1 ≠ p.2 ∧ ∀ q ∈ T, q ≠ p → g q.1 = q.2) (large : 1 < T.card) :
    ∃ A : Finset X, A.card = 2 ∧ shatters H A := by
  classical
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp large
  obtain ⟨f,hf,fit⟩ := real
  have xy : p.1 ≠ q.1 := by
    intro e
    exact pq (Prod.ext e ((fit p hp).symm.trans ((congrArg f e).trans (fit q hq))))
  have flip {a b c : Bool} (h : a ≠ c) (h' : b ≠ c) : a = b := by
    cases a <;> cases b <;> cases c <;> first | rfl | contradiction
  have make (g b : X → Bool) (hg : g ∈ H) (h1 : g p.1 = b p.1) (h2 : g q.1 = b q.1) :
      ∃ g ∈ H, ∀ x ∈ ({p.1, q.1} : Finset X), g x = b x := by
    refine ⟨g, hg, ?_⟩
    intro x h
    rcases Finset.mem_insert.mp h with e|e
    · exact e.symm ▸ h1
    · exact (Finset.mem_singleton.mp e).symm ▸ h2
  refine ⟨{p.1, q.1}, by simp [xy], ?_⟩
  intro b
  by_cases u : b p.1 = p.2
  · by_cases v : b q.1 = q.2
    · exact make f b hf ((fit p hp).trans u.symm) ((fit q hq).trans v.symm)
    · obtain ⟨g,hg,hz,hrest⟩ := pivot q hq
      exact make g b hg ((hrest p hp pq).trans u.symm) (flip hz v)
  · by_cases v : b q.1 = q.2
    · obtain ⟨g,hg,hz,hrest⟩ := pivot p hp
      exact make g b hg (flip hz u) ((hrest q hq pq.symm).trans v.symm)
    · exact make r b hr (flip (wrong p hp) u) (flip (wrong q hq) v)


/-- If no k records force the labels of D, after conditioning on U we can
    still find more than k - |U| pivotal labels inside D. -/
def H1 : Prop :=
  ∀ (X : Type) (H : Set (X → Bool)) (S D : Sample X) (k : ℕ), D ⊆ S →
    (∀ W : Sample X, W ⊆ S → W.card ≤ k → ¬ ∀ g ∈ H, agrees g W → agrees g D) →
    ∀ U : Sample X, U ⊆ S → U.card ≤ k →
      ∃ T : Sample X, T ⊆ D ∧ Disjoint T U ∧ k < T.card + U.card ∧
        ∀ p ∈ T, ∃ g ∈ H, agrees g U ∧ g p.1 ≠ p.2 ∧
          ∀ q ∈ T, q ≠ p → g q.1 = q.2

/-- Keep only samples where neither side is forced by k records, then take
    a minimal obstruction. The cost of reassembling the colours is one bit. -/
def H2 : Prop :=
  ∀ (X : Type) (H : Set (X → Bool)) (r : X → Bool) (k : ℕ),
    let L := fun (S : Sample X) (m : Sample X × List Bool) =>
      m.1 ⊆ S ∧ m.1.card + m.2.length ≤ k
    let E := fun S T : Sample X => ∃ x a b, (x, a) ∈ S ∧ (x, b) ∈ T ∧ a ≠ b
    ∀ F : Finset (Sample X), (∀ S ∈ F, ∃ f ∈ H, agrees f S) →
      (∀ G ⊆ F, G.Nonempty →
        (∀ S ∈ G, ∀ b : Bool, ∀ W : Sample X, W ⊆ S → W.card ≤ k →
          ¬ ∀ g ∈ H, agrees g W → ∀ p ∈ S, (r p.1 = p.2 ↔ b = true) → g p.1 = p.2) →
        (∀ S ∈ G, ∃ t : {m : Sample X × List Bool // L S m} ↪ Sample X,
          ∀ m, t m ∈ G ∧ E S (t m) ∧ L (t m) m.val) →
        ∃ c : Sample X → Sample X × List Bool, (∀ S ∈ G, L S (c S)) ∧
          ∀ S ∈ G, ∀ T ∈ G, E S T → c S ≠ c T) →
      ∃ c : Sample X → Sample X × List Bool,
        (∀ S ∈ F, (c S).1 ⊆ S ∧ (c S).1.card + (c S).2.length ≤ k + 1) ∧
        ∀ S ∈ F, ∀ T ∈ F, E S T → c S ≠ c T

/-- Residual problem. One reference in H, chosen before seeing F, suffices.
    Each sample must support both polarities after every conditioning.
    In particular all surviving samples have at least 2k+2 records. -/
def H3 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (X : Type) [Finite X] (H : Set (X → Bool)) (d : ℕ),
    2 ≤ d → H.Nonempty → (∀ A : Finset X, shatters H A → A.card ≤ d) →
    ∃ r ∈ H,
    let k := C * d
    let L := fun (S : Sample X) (m : Sample X × List Bool) =>
      m.1 ⊆ S ∧ m.1.card + m.2.length ≤ k
    let E := fun S T : Sample X => ∃ x a b, (x, a) ∈ S ∧ (x, b) ∈ T ∧ a ≠ b
    ∀ F : Finset (Sample X), F.Nonempty →
      (∀ S ∈ F, 2 * k + 1 < S.card ∧ ∃ f ∈ H, agrees f S) →
      (∀ S ∈ F, ∀ U : Sample X, U ⊆ S → U.card ≤ k → ∀ b : Bool,
        ∃ T : Sample X, T ⊆ S ∧ Disjoint T U ∧ k < T.card + U.card ∧
          (∀ p ∈ T, r p.1 = p.2 ↔ b = true) ∧
          ∀ p ∈ T, ∃ g ∈ H, agrees g U ∧ g p.1 ≠ p.2 ∧
            ∀ q ∈ T, q ≠ p → g q.1 = q.2) →
      (∀ S ∈ F, ∃ t : {m : Sample X × List Bool // L S m} ↪ Sample X,
        ∀ m, t m ∈ F ∧ E S (t m) ∧ L (t m) m.val) →
      ∃ c : Sample X → Sample X × List Bool, (∀ S ∈ F, L S (c S)) ∧
        ∀ S ∈ F, ∀ T ∈ F, E S T → c S ≠ c T


theorem main : H1 → H2 → H3 → OMA.R_g_linear_sample_compression_R1_H2_R1.H3 := by
  classical
  rintro stars glue ⟨C, pos, solve⟩
  refine ⟨C + 1, ?_⟩
  intro X fin H d hd ne vc
  let k := C * d
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨r, hr, href⟩ : ∃ r ∈ H, ∀ h : 2 ≤ d, r = (solve X H d h ne vc).choose := by
    by_cases h : 2 ≤ d
    · exact ⟨_, (solve X H d h ne vc).choose_spec.1, fun _ => rfl⟩
    · obtain ⟨f, hf⟩ := ne
      exact ⟨f, hf, fun he => (h he).elim⟩
  intro _ _ _ F _ samples _
  have real (S) (hs : S ∈ F) := (samples S hs).2
  suffices wide : ∃ c : Sample X → Sample X × List Bool,
      (∀ S ∈ F, (c S).1 ⊆ S ∧ (c S).1.card + (c S).2.length ≤ k + 1) ∧
      ∀ S ∈ F, ∀ T ∈ F, (∃ x a b, (x, a) ∈ S ∧ (x, b) ∈ T ∧ a ≠ b) → c S ≠ c T by
    obtain ⟨c, ok, diff⟩ := wide
    refine ⟨c, ?_, diff⟩
    intro S h
    exact ⟨(ok S h).1, (ok S h).2.trans (by
      change C * d + 1 ≤ (C + 1) * d
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left hd _)⟩
  apply glue X H r k F real
  intro G sub active hard matchable
  have both (S) (hs : S ∈ G) (U : Sample X) (us : U ⊆ S) (hu : U.card ≤ k) (b : Bool) :
      ∃ T : Sample X, T ⊆ S ∧ Disjoint T U ∧ k < T.card + U.card ∧
        (∀ p ∈ T, r p.1 = p.2 ↔ b = true) ∧
        ∀ p ∈ T, ∃ g ∈ H, agrees g U ∧ g p.1 ≠ p.2 ∧
          ∀ q ∈ T, q ≠ p → g q.1 = q.2 := by
    let D := S.filter fun p => r p.1 = p.2 ↔ b = true
    have ds : D ⊆ S := Finset.filter_subset _ _
    have no (W : Sample X) (ws : W ⊆ S) (sz : W.card ≤ k) :
        ¬ ∀ g ∈ H, agrees g W → agrees g D := by
      intro imp
      apply hard S hs b W ws sz
      exact fun g hg hw p hp hb => imp g hg hw p (Finset.mem_filter.mpr ⟨hp,hb⟩)
    obtain ⟨T, td, dis, n, pit⟩ := stars X H S D k ds no U us hu
    exact ⟨T, td.trans ds, dis, n, fun _ hp => (Finset.mem_filter.mp (td hp)).2, pit⟩
  have two : 2 ≤ d := by
    obtain ⟨S, hs⟩ := active
    obtain ⟨T, ts, _, large, side, pit⟩ := both S hs ∅ (Finset.empty_subset _) (by simp) false
    obtain ⟨f, hf, fit⟩ := real S (sub hs)
    rw [Finset.card_empty, Nat.add_zero] at large
    have dev : ∀ p ∈ T, r p.1 ≠ p.2 := fun p hp e => Bool.false_ne_true ((side p hp).mp e)
    obtain ⟨A, size, shattered⟩ := shatter_pair H r hr T ⟨f,hf,fun _ h => fit _ (ts h)⟩
      dev (fun p hp => by
        obtain ⟨g,hg,_,miss,rest⟩ := pit p hp
        exact ⟨g,hg,miss,rest⟩) (lt_of_le_of_lt hk large)
    exact size ▸ vc A shattered
  have big (S) (hs : S ∈ G) : 2 * k + 1 < S.card := by
    obtain ⟨A, sa, _, ha, a, _⟩ := both S hs ∅ (Finset.empty_subset _) (by simp) true
    obtain ⟨B, sb, _, hb, b, _⟩ := both S hs ∅ (Finset.empty_subset _) (by simp) false
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun p hp hq =>
      Bool.false_ne_true ((b p hq).mp ((a p hp).mpr rfl))
    have cap := Finset.card_le_card (Finset.union_subset sa sb)
    rw [Finset.card_union_of_disjoint dis] at cap
    rw [Finset.card_empty] at ha hb
    omega
  have go := (solve X H d two ne vc).choose_spec.2
  rw [← href two] at go
  exact go G active (fun S h => ⟨big S h, real S (sub h)⟩) both matchable

end OMA.R_g_linear_sample_compression_R1_H2_R1_H3_R1
