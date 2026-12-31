import OMAStatements.S_opg_faithful_cycle_covers
import Mathlib

/-!
Work with half the requested multiplicities. Cut balance is preserved by
capping each coordinate at a common height. Hence, in an indecomposable
nonbinary weighting, the excess above every intermediate height must fail
balance on some cut. Its offending edge strictly outweighs each other edge
there, but at least two other edges on that cut have positive weight.

At height one, indecomposability rules out any partition of the support
into two nonempty bridgeless sets. The induction uses total weight and
combines covers by multiset addition, keeping the ambient edge type fixed.
-/

namespace OMA.R_opg_faithful_cycle_covers_R3

open OMA.S_opg_faithful_cycle_covers Finset

/-- Double covers on bridgeless supports with no bridgeless bipartition. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    let free := fun S : Finset E =>
      ∀ X : Set V, ∀ e ∈ cut ends X, e ∈ S → ∃ f ∈ (cut ends X).erase e, f ∈ S
    ∀ S : Finset E, S.Nonempty → free S →
    (∀ A ⊂ S, A.Nonempty → free A → ¬ free (S \ A)) →
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, (L.filter fun C => e ∈ C).card = if e ∈ S then 2 else 0

/-- Nonbinary atoms with a strict cut obstruction at every intermediate height. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    let bal := fun w : E → ℕ =>
      ∀ X : Set V, ∀ e ∈ cut ends X, w e ≤ ∑ f ∈ (cut ends X).erase e, w f
    ∀ q : E → ℕ, bal q →
    (∀ a b : E → ℕ, bal a → bal b → (∀ e, q e = a e + b e) →
      (∀ e, a e = 0) ∨ (∀ e, b e = 0)) →
    (∃ e, 2 ≤ q e) →
    (∀ t : ℕ, 0 < t → (∃ i, t < q i) →
      ∃ X : Set V, ∃ e ∈ cut ends X,
        (∑ f ∈ (cut ends X).erase e, (q f - t)) < q e - t ∧
        (∀ f ∈ (cut ends X).erase e, q f < q e) ∧
        ∃ a ∈ (cut ends X).erase e, ∃ b ∈ (cut ends X).erase e,
          a ≠ b ∧ 0 < q a ∧ 0 < q b) →
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, (L.filter fun C => e ∈ C).card = 2 * q e

variable {V E : Type} [Fintype E] [DecidableEq E]

private def Balanced (ends : E → Sym2 V) (q : E → ℕ) : Prop :=
  ∀ X : Set V, ∀ e ∈ cut ends X, q e ≤ ∑ f ∈ (cut ends X).erase e, q f

private def Indecomposable (ends : E → Sym2 V) (q : E → ℕ) : Prop :=
  ∀ a b : E → ℕ, Balanced ends a → Balanced ends b →
    (∀ e, q e = a e + b e) → (∀ e, a e = 0) ∨ (∀ e, b e = 0)

private def Bridgeless (ends : E → Sym2 V) (S : Finset E) : Prop :=
  ∀ X : Set V, ∀ e ∈ cut ends X, e ∈ S → ∃ f ∈ (cut ends X).erase e, f ∈ S

private lemma capped {ends : E → Sym2 V} {q : E → ℕ} (hq : Balanced ends q)
    (t : ℕ) : Balanced ends (fun e => min (q e) t) := by
  intro X e he
  by_cases h : ∃ f ∈ (cut ends X).erase e, t ≤ q f
  · obtain ⟨f, hf, ht⟩ := h
    apply le_trans _ (single_le_sum (f := fun i => min (q i) t) (fun _ _ => Nat.zero_le _) hf)
    simpa only [min_eq_right ht] using (min_le_right (q e) t)
  · push Not at h
    apply (min_le_left _ _).trans
    exact (hq X e he).trans_eq (sum_congr rfl fun i hi => (min_eq_left (h i hi).le).symm)

omit [Fintype E] in
private lemma two_others {q : E → ℕ} {S : Finset E} {n : ℕ}
    (h : n ≤ ∑ i ∈ S, q i) (hpos : 0 < n) (hlt : ∀ i ∈ S, q i < n) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ 0 < q a ∧ 0 < q b := by
  obtain ⟨a, ha, hqa⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt (hpos.trans_le h))
  rw [← add_sum_erase S q ha] at h
  have hp : 0 < ∑ i ∈ S.erase a, q i := by have := hlt a ha; omega
  obtain ⟨b, hb, hqb⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt hp)
  exact ⟨a, ha, b, (mem_erase.mp hb).2, (mem_erase.mp hb).1.symm,
    Nat.pos_of_ne_zero hqa, Nat.pos_of_ne_zero hqb⟩

private lemma obstruction {ends : E → Sym2 V} {q : E → ℕ}
    (hq : Balanced ends q) (hi : Indecomposable ends q)
    (t : ℕ) (ht : 0 < t) (hex : ∃ i, t < q i) :
    ∃ X : Set V, ∃ e ∈ cut ends X,
      (∑ f ∈ (cut ends X).erase e, (q f - t)) < q e - t ∧
      (∀ f ∈ (cut ends X).erase e, q f < q e) ∧
      ∃ a ∈ (cut ends X).erase e, ∃ b ∈ (cut ends X).erase e,
        a ≠ b ∧ 0 < q a ∧ 0 < q b := by
  obtain ⟨i, hiq⟩ := hex
  have hfail : ¬ Balanced ends (fun e => q e - t) := by
    intro hb
    rcases hi _ _ (capped hq t) hb (fun e => by omega) with h | h <;>
      have := h i <;> omega
  unfold Balanced at hfail
  push Not at hfail
  obtain ⟨X, e, he, hbad⟩ := hfail
  have hlt : ∀ f ∈ (cut ends X).erase e, q f < q e := by
    intro f hf
    have := single_le_sum (f := fun j => q j - t) (fun _ _ => Nat.zero_le _) hf
    omega
  exact ⟨X, e, he, hbad, hlt, two_others (hq X e he) (by omega) hlt⟩

private def unitWeight (S : Finset E) (e : E) : ℕ := if e ∈ S then 1 else 0

private lemma binary_iff {ends : E → Sym2 V} {S : Finset E} :
    Balanced ends (unitWeight S) ↔ Bridgeless ends S := by
  constructor
  · intro h X e he hes
    have hpos := h X e he
    rw [show unitWeight S e = 1 by simp [unitWeight, hes]] at hpos
    have hp : 0 < ∑ f ∈ (cut ends X).erase e, unitWeight S f := hpos
    obtain ⟨f, hf, hn⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt hp)
    exact ⟨f, hf, by simpa [unitWeight] using hn⟩
  · intro h X e he
    by_cases hes : e ∈ S
    · obtain ⟨f, hf, hfs⟩ := h X e he hes
      apply le_trans _ (single_le_sum (f := unitWeight S) (fun _ _ => Nat.zero_le _) hf)
      simp [unitWeight, hes, hfs]
    · simp [unitWeight, hes]

private lemma no_partition {ends : E → Sym2 V} {S : Finset E}
    (hi : Indecomposable ends (unitWeight S)) :
    ∀ A ⊂ S, A.Nonempty → Bridgeless ends A → ¬ Bridgeless ends (S \ A) := by
  intro A hsub hne hA hB
  have heq : ∀ e, unitWeight S e = unitWeight A e + unitWeight (S \ A) e := by
    intro e
    by_cases he : e ∈ A
    · simp [unitWeight, he, hsub.1 he]
    · simp [unitWeight, he]
  rcases hi _ _ (binary_iff.mpr hA) (binary_iff.mpr hB) heq with ha | hb
  · obtain ⟨e, he⟩ := hne
    simpa [unitWeight, he] using ha e
  · obtain ⟨e, he, hna⟩ := exists_of_ssubset hsub
    simpa [unitWeight, he, hna] using hb e

private def Covered [DecidableEq V] (ends : E → Sym2 V) (q : E → ℕ) : Prop :=
  ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
    ∀ e, (L.filter fun C => e ∈ C).card = 2 * q e

omit [Fintype E] in
private lemma combine [DecidableEq V] {ends : E → Sym2 V} {a b q : E → ℕ}
    (h : ∀ e, q e = a e + b e) (ha : Covered ends a) (hb : Covered ends b) :
    Covered ends q := by
  obtain ⟨A, hA, ca⟩ := ha
  obtain ⟨B, hB, cb⟩ := hb
  refine ⟨A + B, fun C hC => ?_, fun e => ?_⟩
  · exact (Multiset.mem_add.mp hC).elim (hA C) (hB C)
  · rw [Multiset.filter_add, Multiset.card_add, ca, cb, h, mul_add]

omit [DecidableEq E] in
private lemma mass_pos {a : E → ℕ} (h : ¬ ∀ i, a i = 0) : 0 < ∑ i, a i := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact (Nat.pos_of_ne_zero hi).trans_le
    (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i))

private lemma decompose [Fintype V] [DecidableEq V] (h1 : H1) (h2 : H2)
    (ends : E → Sym2 V) (hd : ∀ e, ¬ (ends e).IsDiag)
    (n : ℕ) (q : E → ℕ) (hn : ∑ e, q e = n) (hq : Balanced ends q) :
    Covered ends q := by
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases hz : ∀ e, q e = 0
    · exact ⟨0, by simp, fun e => by simp [hz]⟩
    by_cases hi : Indecomposable ends q
    · by_cases hbig : ∃ e, 2 ≤ q e
      · exact h2 V E ends hd q hq hi hbig (obstruction hq hi)
      push Not at hbig
      let S := univ.filter fun e => q e = 1
      have heq : q = unitWeight S := by
        funext e
        simp only [unitWeight, S, mem_filter, mem_univ, true_and]
        have := hbig e
        split <;> omega
      have hne : S.Nonempty := by
        push Not at hz
        obtain ⟨i, hi'⟩ := hz
        exact ⟨i, mem_filter.mpr ⟨mem_univ i, by have := hbig i; omega⟩⟩
      rw [heq] at hi hq ⊢
      obtain ⟨L, hc, hL⟩ := h1 V E ends hd S hne (binary_iff.mp hq) (no_partition hi)
      refine ⟨L, hc, fun e => ?_⟩
      rw [hL]
      by_cases he : e ∈ S <;> simp [unitWeight, he]
    · unfold Indecomposable at hi
      push Not at hi
      obtain ⟨a, b, ha, hb, hab, hna, hnb⟩ := hi
      have hsum : (∑ e, a e) + (∑ e, b e) = n := by
        rw [← sum_add_distrib, ← hn]
        exact sum_congr rfl fun e _ => (hab e).symm
      have pa := mass_pos (a := a) (by push Not; exact hna)
      have pb := mass_pos (a := b) (by push Not; exact hnb)
      exact combine hab (ih (∑ e, a e) (by omega) a rfl ha)
        (ih (∑ e, b e) (by omega) b rfl hb)

theorem main : H1 → H2 → type_of% @OMA.S_opg_faithful_cycle_covers.main := by
  intro h1 h2 V E _ _ _ _ ends hd p hp hev
  let q : E → ℕ := fun e => (p e).toNat / 2
  have heq : ∀ e, p e = 2 * (q e : ℤ) := by
    intro e
    obtain ⟨k, hk⟩ := hev e
    have := hp.1 e
    dsimp [q]
    omega
  have hq : Balanced ends q := by
    intro X e he
    have h := hp.2.2 X e he
    rw [← add_sum_erase _ _ he] at h
    have hs : (∑ i ∈ (cut ends X).erase e, p i) =
        2 * (↑(∑ i ∈ (cut ends X).erase e, q i) : ℤ) := by
      rw [Nat.cast_sum, mul_sum]
      exact sum_congr rfl fun i _ => heq i
    rw [hs, heq e] at h
    omega
  obtain ⟨L, hc, hL⟩ := decompose h1 h2 ends hd _ q rfl hq
  refine ⟨L, hc, fun e => ?_⟩
  rw [hL, heq e]
  simp

end OMA.R_opg_faithful_cycle_covers_R3
