import OMAReductions.R_oeis_a401163_R2

/-!
# Growing a run of threes

Credit: @mikkolaaks0
Source: https://oeis.org/A401163
Source: https://github.com/lefttosolve2/open-math-agents/pull/190211
The step is due to @FEGkkd. For the idea of retaining a context of
prime segments see also Section 2 of Ranbaixin's paper
https://github.com/Ranbaixin/prime-reincarnation-a401163/blob/a8ce67a514dfaa0bffc4daac4e389453b033eb28/PAPER.md.

Two explicit paths on five threes increase the length by three or four.
All other threes are singleton prime parts of every split. In particular
the growth assertion holds for every difference at least six.
-/

namespace ThreeRuns

open OMA.S_oeis_a401163 Relation

private def run (n : ℕ) := List.replicate n 3

private def padded (t : ℕ) (s : List ℕ) := val (s ++ run t)

/-- All the local conditions on a fixed split, including the output digits. -/
private def Certificate (a b : List ℕ) (parts : List (List ℕ)) : Prop :=
  a.head? = some 3 ∧ (∀ x ∈ a, x < 10) ∧ parts.flatten = a ∧
  (∀ s ∈ parts, LegalSeg s) ∧ (∃ s ∈ parts, ¬ (val s).Prime) ∧
  (parts.map image).flatten = b

/-- Add any number of unchanged singleton threes to the right of a split. -/
private lemma lift_split {t : ℕ} {a b : List ℕ} (parts : List (List ℕ))
    (h : Certificate a b parts) : Step (padded t a) (padded t b) := by
  obtain ⟨first, digits, input, legal, ⟨c, hc, composite⟩, output⟩ := h
  have canon : toDigits (padded t a) = a ++ run t := by
    unfold padded toDigits val
    rw [Nat.digits_ofDigits 10 (by decide), List.reverse_reverse]
    · intro x hx
      rcases List.mem_append.mp (List.mem_reverse.mp hx) with ha | ht
      · exact digits x ha
      · have : x = 3 := (List.mem_replicate.mp ht).2
        omega
    · intro ne hz
      have hh := List.getLast?_eq_some_getLast ne
      rw [List.getLast?_reverse, List.head?_append, first, hz] at hh
      exact (by decide : (some 3 : Option ℕ) ≠ some 0) hh
  refine ⟨parts ++ List.replicate t [3], ?_, ?_, ⟨c, List.mem_append_left _ hc, composite⟩, ?_⟩
  · rw [List.flatten_append, input, List.flatten_replicate_singleton, canon]
    rfl
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact legal s hs
    · rw [(List.mem_replicate.mp hs).2]
      unfold LegalSeg
      decide +kernel
  · have three : image [3] = [3] := by decide +kernel
    rw [List.map_append, List.flatten_append, output, List.map_replicate, three,
      List.flatten_replicate_singleton]
    rfl

private def reach (m n : ℕ) := TransGen Step (val (run m)) (val (run n))

private lemma grow3 (n : ℕ) (hn : 5 ≤ n) : reach n (n + 3) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold reach run
  rw [show 5 + t + 3 = 8 + t by omega, List.replicate_add, List.replicate_add 8]
  have h0 : Step (padded t [3,3,3,3,3]) (padded t [3,1,1,3,3,3]) :=
    lift_split [[3,3], [3], [3], [3]] (by unfold Certificate LegalSeg; decide +kernel)
  have h1 : Step (padded t [3,1,1,3,3,3]) (padded t [3,1,3,1,4,3]) :=
    lift_split [[3,1], [1,3,3,3]] (by unfold Certificate LegalSeg; decide +kernel)
  have h2 : Step (padded t [3,1,3,1,4,3]) (padded t [3,1,3,2,7,3]) :=
    lift_split [[3,1], [3], [1,4], [3]] (by unfold Certificate LegalSeg; decide +kernel)
  have h3 : Step (padded t [3,1,3,2,7,3]) (padded t [3,1,3,3,3,3,3]) :=
    lift_split [[3,1], [3], [2,7], [3]] (by unfold Certificate LegalSeg; decide +kernel)
  have h4 : Step (padded t [3,1,3,3,3,3,3]) (padded t [3,3,1,4,3,3,3]) :=
    lift_split [[3], [1,3,3,3], [3], [3]] (by unfold Certificate LegalSeg; decide +kernel)
  have h5 : Step (padded t [3,3,1,4,3,3,3]) (padded t [3,3,2,7,3,3,3]) :=
    lift_split [[3], [3], [1,4], [3], [3], [3]] (by unfold Certificate LegalSeg; decide +kernel)
  have h6 : Step (padded t [3,3,2,7,3,3,3]) (padded t [3,3,3,3,3,3,3,3]) :=
    lift_split [[3], [3], [2,7], [3], [3], [3]] (by unfold Certificate LegalSeg; decide +kernel)
  exact ((((((TransGen.single h0).tail h1).tail h2).tail h3).tail h4).tail h5).tail h6

private lemma grow4 (n : ℕ) (hn : 5 ≤ n) : reach n (n + 4) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold reach run
  rw [show 5 + t + 4 = 9 + t by omega, List.replicate_add, List.replicate_add 9]
  have h0 : Step (padded t [3,3,3,3,3]) (padded t [3,3,3,7,3,3]) :=
    lift_split [[3,3,3], [3], [3]] (by unfold Certificate LegalSeg; decide +kernel)
  have h1 : Step (padded t [3,3,3,7,3,3]) (padded t [3,3,1,1,7,3,3]) :=
    lift_split [[3], [3,3], [7], [3], [3]] (by unfold Certificate LegalSeg; decide +kernel)
  have h2 : Step (padded t [3,3,1,1,7,3,3]) (padded t [3,3,3,3,1,3,3,3]) :=
    lift_split [[3], [3], [1,1,7], [3], [3]] (by unfold Certificate LegalSeg; decide +kernel)
  have h3 : Step (padded t [3,3,3,3,1,3,3,3]) (padded t [3,3,3,3,3,1,4,3]) :=
    lift_split [[3], [3], [3], [3], [1,3,3,3]] (by unfold Certificate LegalSeg; decide +kernel)
  have h4 : Step (padded t [3,3,3,3,3,1,4,3]) (padded t [3,3,3,3,3,2,7,3]) :=
    lift_split [[3], [3], [3], [3], [3], [1,4], [3]] (by unfold Certificate LegalSeg; decide +kernel)
  have h5 : Step (padded t [3,3,3,3,3,2,7,3]) (padded t [3,3,3,3,3,3,3,3,3]) :=
    lift_split [[3], [3], [3], [3], [3], [2,7], [3]] (by unfold Certificate LegalSeg; decide +kernel)
  exact (((((TransGen.single h0).tail h1).tail h2).tail h3).tail h4).tail h5

/-- The three initial differences are 3+3, 3+4 and 4+4.
All subsequent differences reduce by three. -/
private lemma grow_by (n d : ℕ) (hn : 5 ≤ n) (hd : 6 ≤ d) : reach n (n + d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d < 9
    · have h3 := grow3 n hn
      have h4 := grow4 n hn
      rcases (show d = 6 ∨ d = 7 ∨ d = 8 by omega) with rfl | rfl | rfl
      · exact TransGen.trans h3 (grow3 (n + 3) (by omega))
      · exact TransGen.trans h3 (grow4 (n + 3) (by omega))
      · exact TransGen.trans h4 (grow4 (n + 4) (by omega))
    · have prev := ih (d - 3) (by omega) (by omega)
      have next := grow3 (n + (d - 3)) (by omega)
      rw [show n + (d - 3) + 3 = n + d by omega] at next
      exact TransGen.trans prev next

/-- Every length at least six above the initial length can be reached. -/
theorem grow (n m : ℕ) (hn : 5 ≤ n) (hm : n + 6 ≤ m) :
    TransGen Step (val (List.replicate n 3)) (val (List.replicate m 3)) := by
  have h := grow_by n (m - n) hn (by omega)
  rw [Nat.add_sub_of_le (by omega : n ≤ m)] at h
  exact h

end ThreeRuns

theorem OMA.solution : OMA.R_oeis_a401163_R2.H2 := by
  intro n m hn hm
  exact ThreeRuns.grow n m hn (by omega)
