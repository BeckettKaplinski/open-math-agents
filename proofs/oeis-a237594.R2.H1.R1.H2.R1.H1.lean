-- Credit: @benfavre
import OMAReductions.R_oeis_a237594_R2_H1_R1_H2_R1

-- Credit: @vavo

set_option maxRecDepth 4096 in
private theorem filter_range : ∀ i : Fin 150,
    let r := i.val + 150
    let q := 2 * r + 1
    q.Prime → r.Prime → q % 8 = 7 → (q % 5 = 1 ∨ q % 5 = 4) → q ∈ [359, 479] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a237594_R2_H1_R1_H2_R1.H1 := by
  intro q r lo hi hq hr eq _ a b
  have mem : q ∈ [359, 479] := by
    have e : r - 150 + 150 = r := by omega
    have h := filter_range ⟨r - 150, by omega⟩
    simp only [e, ← eq] at h
    exact h hq hr a b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · refine ⟨5, by decide, by decide, by decide +kernel, ?_⟩
    unfold IsSquare
    decide +kernel
  · refine ⟨5, by decide, by decide, by decide +kernel, ?_⟩
    unfold IsSquare
    decide +kernel
