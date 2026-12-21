import OMAReductions.R_mo_334474_R1

-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every n in range, witnesses
-- can be found using just 15 exponent tuples. Search the smaller square first, then take a square root.

set_option maxRecDepth 5000 in
theorem OMA.solution : OMA.R_mo_334474_R1.H1 := by
  have h : ∀ n ≤ 1000, 1 < n →
      ∃ p ∈ [(0,0,0,0),(1,1,1,0),(1,0,2,0),(0,1,0,0),(2,0,3,0),
             (0,1,0,1),(2,0,2,0),(0,0,1,0),(3,0,3,0),(0,0,2,0),
             (1,0,1,0),(2,1,3,0),(0,0,2,1),(3,0,4,0),(4,0,4,0)],
      ∃ x ≤ 22, let u := (2 ^ p.1 * 3 ^ p.2.1) ^ 2
                let v := (2 ^ p.2.2.1 * 5 ^ p.2.2.2) ^ 2
                let y := (n - u - v - x ^ 2).sqrt
                n = x ^ 2 + y ^ 2 + u + v := by decide +kernel
  intro n a b
  obtain ⟨p, _, x, _, e⟩ := h n b a
  exact ⟨x, _, p.1, p.2.1, p.2.2.1, p.2.2.2, e⟩
