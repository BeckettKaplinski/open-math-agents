import OMAStatements.S_oeis_a268135

namespace OMA.S_oeis_a268135

/-- If the low block fits in `l` places, its digits add independently of
the higher block. -/
private theorem sumBlocks {l low high : ℕ} (h : (Nat.digits 10 low).length ≤ l) (hp : 0 < high) :
    digitSum (low + 10 ^ l * high) = digitSum low + digitSum high := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
  have heq := Nat.digits_append_zeroes_append_digits (b := 10) (k := z) (n := low) (by decide) hp
  simpa [digitSum] using congrArg List.sum heq.symm

private theorem family (k : ℕ) :
    ∃ n ∈ {n ∈ properTerms | ¬ 10 ∣ n}, k < n := by
  have L {m} (h : (Nat.digits 10 m).length ≤ 12) : (Nat.digits 10 m).length ≤ 12 + k := by omega
  have : 10 ∣ 10 ^ (12 + k) := dvd_pow_self 10 (by omega)
  have : 12 + k < 10 ^ (12 + k) := Nat.lt_pow_self (by decide)
  refine ⟨448999 + 10 ^ (12 + k) * 448999, ⟨⟨by positivity, ?_, ?_⟩, by omega⟩, by omega⟩
  all_goals
    rw [show (448999 + 10 ^ (12 + k) * 448999) ^ 2 = 201600102001 + 10 ^ (12 + k) *
      (403200204002 + 10 ^ (12 + k) * 201600102001) by ring,
      sumBlocks (L (by decide +kernel)) (by positivity), sumBlocks (L (by decide +kernel)) (by decide),
      sumBlocks (L (by decide +kernel)) (by decide)]
    decide +kernel

end OMA.S_oeis_a268135

open OMA.S_oeis_a268135 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268135.main := by
  have hinf := Set.infinite_of_forall_exists_gt family
  exact ⟨hinf.mono (fun _ h => h.1), hinf⟩
