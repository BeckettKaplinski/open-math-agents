import OMAReductions.R_oeis_a266118_R1_H3_R2

-- Source: A266117 by Antti Karttunen, https://oeis.org/A266117
-- Parent reduction oeis-a266118.R1 by @eltociear.
-- The least-unused rule gives an injection from visited neighbors
-- of any missed value to their strictly smaller successors.

open Finset OMA.S_oeis_a266118

private lemma missing_absent (m : ℕ) (missing : ¬ ∃ i ≥ 1, a i = m) (j : ℕ) :
    m ∉ terms j := by
  intro hin
  apply missing
  induction j with
  | zero =>
    simp [terms] at hin
    exact ⟨1,by omega,hin.symm⟩
  | succ j ih =>
    rw [terms] at hin
    rcases List.mem_cons.mp hin with h | h
    · exact ⟨j+2,by omega,h.symm⟩
    exact ih h

private lemma footprint (m : ℕ) (hm : 0 < m) (missing : ¬ ∃ i ≥ 1, a i = m)
    (V : Finset ℕ) (hu : ∀ x ∈ V, (∃ i ≥ 1, a i = x) ∧ Good (x*m)) :
    V.card ≤ m := by
  have pick (x : ℕ) (hx : x ∈ V) :
      ∃ j : ℕ, a (j+1) = x ∧ a (j+2) < m ∧ a (j+2) ∉ terms j := by
    obtain ⟨⟨i,hi,heq⟩,hgood⟩ := hu x hx
    let j := i-1
    have he : a (j+1) = x := by simpa [j,Nat.sub_add_cancel hi] using heq
    let E := {v : ℕ | 0 < v ∧ v ∉ terms j ∧ Good ((terms j).headD 0 * v)}
    have hel : m ∈ E := by
      refine ⟨hm,missing_absent m missing j,?_⟩
      change (terms j).headD 0 = x at he
      rw [he]
      exact hgood
    have ha : sInf E = a (j+2) := rfl
    have hlt := (Nat.sInf_le hel).lt_of_ne (fun h => missing ⟨j+2,by omega,ha.symm.trans h⟩)
    rw [ha] at hlt
    exact ⟨j,he,hlt,(Nat.sInf_mem ⟨_,hel⟩).2.1⟩
  choose idx first small newval using pick
  have nodup (x y : ℕ) (hx : x ∈ V) (hy : y ∈ V)
      (h : idx x hx < idx y hy) : a (idx x hx+2) ≠ a (idx y hy+2) := by
    intro eq
    apply newval y hy
    rw [← eq]
    have old : ∀ k ≥ idx x hx + 1, a (idx x hx+2) ∈ terms k := by
      intro k hk
      induction k,hk using Nat.le_induction with
      | base => exact List.mem_cons_self
      | succ k _ ih => exact List.mem_cons_of_mem _ ih
    exact old _ h
  let F := fun x => if h : x ∈ V then a (idx x h + 2) else 0
  suffices V.card ≤ (range m).card by simpa using this
  apply card_le_card_of_injOn F
  · intro x hx
    change x ∈ V at hx
    change F x ∈ range m
    rw [mem_range, show F x = a (idx x hx + 2) by simp [F,hx]]
    exact small x hx
  intro x hx y hy he
  change x ∈ V at hx
  change y ∈ V at hy
  simp only [F, dif_pos hx,dif_pos hy] at he
  rcases lt_trichotomy (idx x hx) (idx y hy) with lt | eq | gt
  · exact (nodup x y hx hy lt he).elim
  · rw [← first x hx,← first y hy,eq]
  · exact (nodup y x hy hx gt he.symm).elim

theorem OMA.solution : OMA.R_oeis_a266118_R1_H3_R2.H2 := by
  exact footprint
