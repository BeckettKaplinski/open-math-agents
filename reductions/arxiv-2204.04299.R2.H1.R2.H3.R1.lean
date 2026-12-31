import OMAReductions.R_arxiv_2204_04299_R2_H1_R2
import Mathlib

-- Credit: @ckpxgfnksd-max
-- Parent: @PythonProgrammer77, #401284, building on @Cameron-Lyons.
-- Source: James M. Shook, arXiv:2204.04299, Conjecture 1.

namespace OMA.R_arxiv_2204_04299_R2_H1_R2_H3_R1

open OMA.S_arxiv_2204_04299 Finset

/-- Submodularity for the directed sum counting the edges leaving a shore. -/
lemma cut_submodular {n : ℕ} (W : SimpleGraph (Fin n)) [DecidableRel W.Adj]
    (S T : Finset (Fin n)) :
    let C := fun A : Finset (Fin n) =>
      ∑ x ∈ A, ∑ y ∈ Aᶜ, (if W.Adj x y then 1 else 0 : ℕ)
    C (S ∩ T) + C (S ∪ T) ≤ C S + C T := by
  intro C
  let f (A : Finset (Fin n)) (x y : Fin n) :=
    if x ∈ A ∧ y ∉ A then (if W.Adj x y then 1 else 0 : ℕ) else 0
  have expand (A : Finset (Fin n)) : C A = ∑ x, ∑ y, f A x y := by
    have outer : A = univ.filter (fun x => x ∈ A) := by ext; simp
    have inner : Aᶜ = univ.filter (fun y => y ∉ A) := by ext; simp
    unfold C
    rw [inner]
    conv_lhs => arg 1; rw [outer]
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A
    · rw [if_pos hx, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      simp only [f, hx, true_and]
    · simp [hx, f]
  rw [expand, expand, expand, expand, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases a : x ∈ S <;> by_cases b : x ∈ T <;>
    by_cases c : y ∈ S <;> by_cases d : y ∈ T <;>
      simp [f, a, b, c, d]

/-- If S is a smallest nontrivial short tight odd shore, every tight odd
shore contains all but at most one vertex of S or meets S in at most one.
The other shore need not itself be short or minimal. -/
lemma overlap {n k : ℕ} (hn : Even n) (C : Finset (Fin n) → ℕ)
    (flip : ∀ A, C Aᶜ = C A)
    (sub : ∀ A B, C (A ∩ B) + C (A ∪ B) ≤ C A + C B)
    (lower : ∀ A, Odd #A → k ≤ C A)
    {S : Finset (Fin n)} (os : Odd #S) (cs : C S ≤ k) (sz : #S + 5 ≤ 2 * k)
    (small : ∀ A, Odd #A → 1 < #A → #A + 5 ≤ 2 * k → C A ≤ k → #S ≤ #A)
    (T : Finset (Fin n)) (ot : Odd #T) (ct : C T ≤ k) :
    #(S ∩ T) ≤ 1 ∨ #S ≤ #(S ∩ T) + 1 := by
  have oddPart (B : Finset (Fin n)) (ob : Odd #B) (cb : C B ≤ k)
      (oi : Odd #(S ∩ B)) : #(S ∩ B) ≤ 1 ∨ #S ≤ #(S ∩ B) := by
    have ou : Odd #(S ∪ B) := by
      have := card_union_add_card_inter S B
      rw [Nat.odd_iff] at os ob oi ⊢
      omega
    have ci : C (S ∩ B) ≤ k := by
      have := sub S B
      have := lower (S ∪ B) ou
      omega
    have hle : #(S ∩ B) ≤ #S := card_le_card inter_subset_left
    exact or_iff_not_imp_left.mpr fun h => small _ oi (by omega) (by omega) ci
  by_cases oi : Odd #(S ∩ T)
  · have := oddPart T ot ct oi
    omega
  have otc : Odd #(Tᶜ) := by
    have h := card_add_card_compl T
    rw [Fintype.card_fin] at h
    rw [Nat.even_iff] at hn
    rw [Nat.odd_iff] at ot ⊢
    omega
  have hu : (S ∩ T) ∪ (S ∩ Tᶜ) = S := by
    ext x
    simp only [mem_union, mem_inter, mem_compl]
    tauto
  have hd : Disjoint (S ∩ T) (S ∩ Tᶜ) := by
    exact disjoint_left.mpr fun _ h h' => mem_compl.mp (mem_inter.mp h').2 (mem_inter.mp h).2
  have part := card_union_of_disjoint hd
  rw [hu] at part
  have oc : Odd #(S ∩ Tᶜ) := by
    rw [Nat.odd_iff] at os ⊢
    rw [Nat.odd_iff] at oi
    omega
  have := oddPart Tᶜ otc (by rw [flip]; exact ct) oc
  omega

/-- No short nontrivial tight odd shore. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → ∀ k : ℕ, 4 ≤ k → 11 * k < 2 * n →
    ∀ (W : SimpleGraph (Fin n)) [DecidableRel W.Adj] (e : Equiv.Perm (Fin n)),
      IsRealization W (fun _ => k) → ¬ W.Colorable 2 →
      (∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
        W.Adj u x → W.Adj v y → W.Adj u y ∨ W.Adj v x) →
      let C := fun A : Finset (Fin n) =>
        ∑ x ∈ A, ∑ y ∈ Aᶜ, (if W.Adj x y then 1 else 0 : ℕ)
      (∀ A, Odd #A → k ≤ C A) →
      (∀ A, Odd #A → 1 < #A → #A + 5 ≤ 2 * k → k < C A) →
      HasDisjointOneFactors W k

/-- A distinguished short tight shore and the restriction on all odd tight cuts. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ∀ k : ℕ, 4 ≤ k → 11 * k < 2 * n →
    ∀ (W : SimpleGraph (Fin n)) [DecidableRel W.Adj] (e : Equiv.Perm (Fin n)),
      IsRealization W (fun _ => k) → ¬ W.Colorable 2 →
      (∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
        W.Adj u x → W.Adj v y → W.Adj u y ∨ W.Adj v x) →
      let C := fun A : Finset (Fin n) =>
        ∑ x ∈ A, ∑ y ∈ Aᶜ, (if W.Adj x y then 1 else 0 : ℕ)
      (∀ A, Odd #A → k ≤ C A) →
      (∀ A B, Odd #A → Odd #B → 1 < #A → 1 < #B →
        #A + 5 ≤ 2 * k → #B + 5 ≤ 2 * k → C A ≤ k → C B ≤ k → ¬ Disjoint A B) →
      ∀ S, Odd #S → 1 < #S → #S + 5 ≤ 2 * k → C S = k →
        (∀ T, Odd #T → C T = k → #(S ∩ T) ≤ 1 ∨ #S ≤ #(S ∩ T) + 1) →
        HasDisjointOneFactors W k

theorem main : H1 → H2 → OMA.R_arxiv_2204_04299_R2_H1_R2.H3 := by
  classical
  intro sparse dense n hn k hk hn' W dec e hd hb hp lo sep
  let C := fun A : Finset (Fin n) =>
    ∑ x ∈ A, ∑ y ∈ Aᶜ, (if W.Adj x y then 1 else 0 : ℕ)
  let P := fun A : Finset (Fin n) => Odd #A ∧ 1 < #A ∧ #A + 5 ≤ 2 * k ∧ C A ≤ k
  by_cases h : ∃ m : ℕ, ∃ A, P A ∧ #A = m
  · obtain ⟨S, ⟨os, big, sz, cs⟩, eq⟩ := Nat.find_spec h
    refine dense n hn k hk hn' W e hd hb hp lo sep S os big sz
      (le_antisymm cs (lo S os)) ?_
    have flip : ∀ A, C Aᶜ = C A := by
      intro A
      unfold C
      rw [compl_compl, sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [show W.Adj y x ↔ W.Adj x y from ⟨fun h => h.symm, fun h => h.symm⟩]
    have small : ∀ A, Odd #A → 1 < #A → #A + 5 ≤ 2 * k → C A ≤ k → #S ≤ #A := by
      intro A ha a b c
      rw [eq]
      exact Nat.find_min' h ⟨A, ⟨ha, a, b, c⟩, rfl⟩
    intro T ot ct
    exact overlap hn C flip (cut_submodular W) lo os cs sz small T ot (le_of_eq ct)
  · refine sparse n hn k hk hn' W e hd hb hp lo ?_
    intro A ha a b
    exact lt_of_not_ge fun c => h ⟨#A, A, ⟨ha, a, b, c⟩, rfl⟩

end OMA.R_arxiv_2204_04299_R2_H1_R2_H3_R1
