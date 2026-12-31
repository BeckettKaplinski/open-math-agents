import OMAReductions.R_mo_362954_R2
import Mathlib

-- Target step: mo-362954.R2.H1 (OMA.R_mo_362954_R2.H1)
theorem OMA.solution : OMA.R_mo_362954_R2.H1 := by
  unfold OMA.R_mo_362954_R2.H1
  rintro n G hc tr ⟨v, a0, b0, hv⟩
  -- vertex transitivity spreads the degree bound to every vertex
  have deg : ∀ x : Fin n, ∃ a b : Fin n, ∀ z, G.Adj x z → z = a ∨ z = b := by
    intro x
    obtain ⟨σ, hσ, -⟩ := tr v v x x (by simp) (by simp)
    refine ⟨σ a0, σ b0, fun z hz => ?_⟩
    have e : σ.symm x = v := by rw [← hσ]; simp
    have h1 : G.Adj v (σ.symm z) := by
      have h := σ.symm.map_adj_iff.mpr hz
      rwa [e] at h
    rcases hv _ h1 with h | h
    · exact Or.inl (by simpa using congrArg σ h)
    · exact Or.inr (by simpa using congrArg σ h)
  -- induction on the common distance
  have key : ∀ i : ℕ, ∀ a b c d : Fin n, G.dist a b = i → G.dist c d = i →
      ∃ σ : G ≃g G, σ a = c ∧ σ b = d := by
    intro i
    induction i with
    | zero =>
      intro a b c d h1 h2
      exact tr a b c d (by omega) (h1.trans h2.symm)
    | succ i ih =>
      intro a b c d h1 h2
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        exact tr a b c d (by omega) (h1.trans h2.symm)
      obtain ⟨p, hbp, hp⟩ := OMA.R_mo_362954_R2.before hc h1
      obtain ⟨q, hdq, hq⟩ := OMA.R_mo_362954_R2.before hc h2
      obtain ⟨q', hqq', hq'⟩ := OMA.R_mo_362954_R2.before hc (a := c) (b := q) (i := i - 1) (by omega)
      obtain ⟨σ, hσa, hσp⟩ := ih a p c q hp hq
      refine ⟨σ, hσa, ?_⟩
      have hadj : G.Adj q (σ b) := by
        have h := σ.map_adj_iff.mpr hbp.symm
        rwa [hσp] at h
      have hdist : G.dist c (σ b) = i + 1 := by
        have h := OMA.R_mo_362954_R2.preserve hc σ a b
        rw [hσa] at h
        omega
      obtain ⟨x, y, hxy⟩ := deg q
      have e1 := hxy _ hqq'
      have e2 := hxy _ hdq.symm
      have e3 := hxy _ hadj
      have n1 : q' ≠ d := by
        intro h
        rw [h] at hq'
        omega
      have n2 : q' ≠ σ b := by
        intro h
        rw [h] at hq'
        omega
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
        first
          | exact e3.trans e2.symm
          | exact absurd (e1.trans e2.symm) n1
          | exact absurd (e1.trans e3.symm) n2
  exact fun a b c d h => key _ a b c d h rfl
