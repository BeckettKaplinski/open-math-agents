import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1
import Mathlib

private lemma exists_prime_within_61 (p : ℕ) (hp : p ≤ 300) :
    ∃ t : ℕ, p < t ∧ t < p + 62 ∧ t.Prime := by
  by_cases h1 : p < 2
  · exact ⟨2, by omega, by omega, by norm_num⟩
  by_cases h2 : p < 61
  · exact ⟨61, by omega, by omega, by norm_num⟩
  by_cases h3 : p < 113
  · exact ⟨113, by omega, by omega, by norm_num⟩
  by_cases h4 : p < 173
  · exact ⟨173, by omega, by omega, by norm_num⟩
  by_cases h5 : p < 233
  · exact ⟨233, by omega, by omega, by norm_num⟩
  by_cases h6 : p < 293
  · exact ⟨293, by omega, by omega, by norm_num⟩
  exact ⟨307, by omega, by omega, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro p q hp300 _ _ hgap r _ hq
  obtain ⟨t, ht1, ht2, ht_prime⟩ := exists_prime_within_61 p hp300
  exact absurd ht_prime (hgap t ht1 (by omega))
