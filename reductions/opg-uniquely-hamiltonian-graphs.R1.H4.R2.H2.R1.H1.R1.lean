import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2_H2_R1
import Mathlib

/-!
# Counting cycle neighbours with few chords into an independent set

Credit: @ckpxgfnksd-max
Source: https://www.openproblemgarden.org/op/uniquely_hamiltonian_graphs
Statement by @lzvxck. We use the protected-arc rankings in @minimumnz's
even-order step opg-uniquely-hamiltonian-graphs.R1.H4.R2.H2.R1.H1.

For every cycle-independent set E and t < |E|, more than t/2 of its
cycle neighbours have at most t chords into E. This is a restriction on
the entire distribution of chord counts.
-/

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2_H2_R1_H1_R1

open Finset

/-- Rotate a surviving vertex to zero. A least positive label forces
a cycle neighbour whose entire chord row misses the surviving set. -/
lemma missing_row {n : ℕ} [NeZero n] (hn : 2 < n) (K : Fin n → Finset (Fin n))
    (ranked : (∀ (q : Fin n) (S : Finset (Fin n)), 0 ∈ S →
      (∀ i ∈ S, ∀ j ∈ S, j ≠ i+1 ∧ i ≠ j+1) →
      ∀ m : ℕ, 2 ≤ m → m < n → (∀ i : Fin n, 0 < i.val → i.val < m → i ∉ S) →
        ∃ d : Fin n → ℕ, 0 < d 0 ∧ (∀ z, d z ≤ S.card) ∧
          ∀ z ∈ S, 0 < d z → ∃ y : Fin n, m ≤ y.val ∧ (z = y-1 ∨ z = y+1) ∧
            ∀ w ∈ S, w+q ∈ K (y+q) → 0 < d w ∧ d w < d z))
    (S : Finset (Fin n)) (ne : S.Nonempty)
    (ind : ∀ i ∈ S, ∀ j ∈ S, j ≠ i+1 ∧ i ≠ j+1) :
    ∃ y : Fin n, (y-1 ∈ S ∨ y+1 ∈ S) ∧ ∀ x ∈ S, x ∉ K y := by
  obtain ⟨q,hq⟩ := ne
  let B := univ.filter fun i : Fin n => i+q ∈ S
  have mem (i : Fin n) : i ∈ B ↔ i+q ∈ S := by simp [B]
  have zero : 0 ∈ B := (mem 0).mpr (by simpa using hq)
  have sep : ∀ i ∈ B, ∀ j ∈ B, j ≠ i+1 ∧ i ≠ j+1 := by
    intro i hi j hj
    obtain ⟨a,b⟩ := ind _ ((mem i).mp hi) _ ((mem j).mp hj)
    exact ⟨fun h => a (by rw [h]; abel), fun h => b (by rw [h]; abel)⟩
  have gap : ∀ i : Fin n, 0 < i.val → i.val < 2 → i ∉ B := by
    intro i h1 h2 hi
    have one : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
    exact (sep 0 zero i hi).1 (by rw [zero_add]; apply Fin.ext; omega)
  obtain ⟨d,h0,_,step⟩ := ranked q B zero sep 2 le_rfl hn gap
  have ne' : (B.filter fun i => 0 < d i).Nonempty :=
    ⟨0, mem_filter.mpr ⟨zero,h0⟩⟩
  obtain ⟨z,hz,low⟩ := exists_min_image _ d ne'
  obtain ⟨zb,zd⟩ := mem_filter.mp hz
  obtain ⟨y,_,adj,smaller⟩ := step z zb zd
  refine ⟨y+q, ?_, ?_⟩
  · have hs := (mem z).mp zb
    rcases adj with h|h
    · left
      rwa [show y+q-1 = z+q by rw [h]; abel]
    · right
      rwa [show y+q+1 = z+q by rw [h]; abel]
  · intro x hx hit
    have hb : x-q ∈ B := (mem _).mpr (by simpa using hx)
    obtain ⟨hp,lt⟩ := smaller (x-q) hb (by simpa using hit)
    exact (Nat.not_lt_of_ge (low _ (mem_filter.mpr ⟨hb,hp⟩))) lt

/-- Delete both cycle neighbours of every qualifying row. If at most t
vertices were deleted, the surviving set forces a further qualifying row. -/
lemma row_count {n : ℕ} [NeZero n] (hn : 2 < n) (K : Fin n → Finset (Fin n))
    (ranked : (∀ (q : Fin n) (S : Finset (Fin n)), 0 ∈ S →
      (∀ i ∈ S, ∀ j ∈ S, j ≠ i+1 ∧ i ≠ j+1) →
      ∀ m : ℕ, 2 ≤ m → m < n → (∀ i : Fin n, 0 < i.val → i.val < m → i ∉ S) →
        ∃ d : Fin n → ℕ, 0 < d 0 ∧ (∀ z, d z ≤ S.card) ∧
          ∀ z ∈ S, 0 < d z → ∃ y : Fin n, m ≤ y.val ∧ (z = y-1 ∨ z = y+1) ∧
            ∀ w ∈ S, w+q ∈ K (y+q) → 0 < d w ∧ d w < d z)) :
    ∀ (E : Finset (Fin n)), (∀ i ∈ E, ∀ j ∈ E, j ≠ i+1 ∧ i ≠ j+1) →
      ∀ t : ℕ, t < E.card →
        t < 2 * (univ.filter fun y : Fin n =>
          (y-1 ∈ E ∨ y+1 ∈ E) ∧ (K y ∩ E).card ≤ t).card := by
  intro E ind t ht
  let L := univ.filter fun y : Fin n =>
    (y-1 ∈ E ∨ y+1 ∈ E) ∧ (K y ∩ E).card ≤ t
  change t < 2 * L.card
  by_contra! h
  let D := L.image (fun y => y-1) ∪ L.image (fun y => y+1)
  have small : D.card ≤ t := calc
    D.card ≤ (L.image (fun y => y-1)).card + (L.image (fun y => y+1)).card :=
      card_union_le _ _
    _ ≤ L.card + L.card := Nat.add_le_add card_image_le card_image_le
    _ ≤ t := by omega
  have ne : (E \ D).Nonempty := by
    by_contra hempty
    have sub : E ⊆ D := fun x hx => by
      by_contra hn'
      exact hempty ⟨x, mem_sdiff.mpr ⟨hx,hn'⟩⟩
    exact (not_le_of_gt ht) ((card_le_card sub).trans small)
  have sub : E \ D ⊆ E := fun _ h => (mem_sdiff.mp h).1
  obtain ⟨y,adj,miss⟩ := missing_row hn K ranked (E \ D) ne
    (fun i hi j hj => ind i (sub hi) j (sub hj))
  have few : K y ∩ E ⊆ D := by
    intro i hi
    obtain ⟨ik,ie⟩ := mem_inter.mp hi
    by_contra idel
    exact miss i (mem_sdiff.mpr ⟨ie,idel⟩) ik
  have yl : y ∈ L := mem_filter.mpr
    ⟨mem_univ _, adj.imp (fun h => sub h) (fun h => sub h), (card_le_card few).trans small⟩
  rcases adj with left|right
  · exact (mem_sdiff.mp left).2 (mem_union.mpr (Or.inl (mem_image.mpr ⟨y,yl,rfl⟩)))
  · exact (mem_sdiff.mp right).2 (mem_union.mpr (Or.inr (mem_image.mpr ⟨y,yl,rfl⟩)))

/-- Four chords per vertex, with the additional row-count restriction. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : ℕ), k = 4 →
    n % 2 = 0 → 4*k+4 ≤ n →
    ∀ K : Fin n → Finset (Fin n), (∀ i, (K i).card = k) →
      (∀ i, i ∉ K i) → (∀ i, i+1 ∉ K i) → (∀ i j, j ∈ K i → i ∈ K j) →
      (∀ i, ∀ j ∈ K i, j+1 ∉ K (i+1)) →
      (∀ (q : Fin n) (m : ℕ), 1 ≤ m → m+1 < n →
      ∃ U : Finset (Fin n), U.card % 2 = 1 ∧ (∀ i ∈ U, m < i.val) ∧
        ∀ i ∈ U, ∀ j : Fin n, (j = 0 ∨ m ≤ j.val) → j+q ∈ K (i+q) → j ∈ U) →
      (∀ (q : Fin n) (S : Finset (Fin n)), 0 ∈ S →
      (∀ i ∈ S, ∀ j ∈ S, j ≠ i+1 ∧ i ≠ j+1) →
      ∀ m : ℕ, 2 ≤ m → m < n → (∀ i : Fin n, 0 < i.val → i.val < m → i ∉ S) →
        ∃ d : Fin n → ℕ, 0 < d 0 ∧ (∀ z, d z ≤ S.card) ∧
          ∀ z ∈ S, 0 < d z → ∃ y : Fin n, m ≤ y.val ∧ (z = y-1 ∨ z = y+1) ∧
            ∀ w ∈ S, w+q ∈ K (y+q) → 0 < d w ∧ d w < d z) →
      (∀ (E : Finset (Fin n)), (∀ i ∈ E, ∀ j ∈ E, j ≠ i+1 ∧ i ≠ j+1) →
      ∀ t : ℕ, t < E.card →
        t < 2 * (univ.filter fun y : Fin n =>
          (y-1 ∈ E ∨ y+1 ∈ E) ∧ (K y ∩ E).card ≤ t).card) →
      let edge := fun q x y : Fin n => y = x+1 ∨ x = y+1 ∨ y+q ∈ K (x+q)
      ∃ (q : Fin n) (p : Fin n → Fin n), Function.Injective p ∧ p 0 = 0 ∧ p 1 = 1 ∧
        (∀ i, edge q (p i) (p (i+1))) ∧ ∃ i, p i ≠ i

/-- The remaining even chord degrees. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : ℕ), Even k → 6 ≤ k → k ≤ 14 →
    n % 2 = 0 → 4*k+4 ≤ n →
    ∀ K : Fin n → Finset (Fin n), (∀ i, (K i).card = k) →
      (∀ i, i ∉ K i) → (∀ i, i+1 ∉ K i) → (∀ i j, j ∈ K i → i ∈ K j) →
      (∀ i, ∀ j ∈ K i, j+1 ∉ K (i+1)) →
      (∀ (q : Fin n) (m : ℕ), 1 ≤ m → m+1 < n →
      ∃ U : Finset (Fin n), U.card % 2 = 1 ∧ (∀ i ∈ U, m < i.val) ∧
        ∀ i ∈ U, ∀ j : Fin n, (j = 0 ∨ m ≤ j.val) → j+q ∈ K (i+q) → j ∈ U) →
      (∀ (q : Fin n) (S : Finset (Fin n)), 0 ∈ S →
      (∀ i ∈ S, ∀ j ∈ S, j ≠ i+1 ∧ i ≠ j+1) →
      ∀ m : ℕ, 2 ≤ m → m < n → (∀ i : Fin n, 0 < i.val → i.val < m → i ∉ S) →
        ∃ d : Fin n → ℕ, 0 < d 0 ∧ (∀ z, d z ≤ S.card) ∧
          ∀ z ∈ S, 0 < d z → ∃ y : Fin n, m ≤ y.val ∧ (z = y-1 ∨ z = y+1) ∧
            ∀ w ∈ S, w+q ∈ K (y+q) → 0 < d w ∧ d w < d z) →
      (∀ (E : Finset (Fin n)), (∀ i ∈ E, ∀ j ∈ E, j ≠ i+1 ∧ i ≠ j+1) →
      ∀ t : ℕ, t < E.card →
        t < 2 * (univ.filter fun y : Fin n =>
          (y-1 ∈ E ∨ y+1 ∈ E) ∧ (K y ∩ E).card ≤ t).card) →
      let edge := fun q x y : Fin n => y = x+1 ∨ x = y+1 ∨ y+q ∈ K (x+q)
      ∃ (q : Fin n) (p : Fin n → Fin n), Function.Injective p ∧ p 0 = 0 ∧ p 1 = 1 ∧
        (∀ i, edge q (p i) (p (i+1))) ∧ ∃ i, p i ≠ i

theorem main : H1 → H2 → OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2_H2_R1.H1 := by
  intro four more n inst k even lo hi ev size K rows loop red sym shift cuts ranked
  have count := row_count (by omega : 2 < n) K ranked
  by_cases h : k = 4
  · exact four n k h ev size K rows loop red sym shift cuts ranked count
  · have six : 6 ≤ k := by rw [Nat.even_iff] at even; omega
    exact more n k even six hi ev size K rows loop red sym shift cuts ranked count

end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2_H2_R1_H1_R1
