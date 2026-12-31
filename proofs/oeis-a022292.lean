import OMAStatements.S_oeis_a022292

open OMA.S_oeis_a022292 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a022292.main) := by
  intro h
  have r (n : ℕ) : runStart (fun _ => 0) n = 0 := by
    induction n <;> simp [runStart, *]
  obtain ⟨n, h1, h2⟩ := Set.Infinite.nonempty (h (fun _ => 0) (by simp [IsKolakoski, r])).1
  simp at h2
  omega
