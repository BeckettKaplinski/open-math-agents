import OMAStatements.S_oeis_a261931_c2

namespace A261931Proof

open OMA.S_oeis_a261931_c2

/- 两个满足递推的序列在每一步都有相同的历史，因而最小元相同。 -/
private theorem sameCandidates {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ i ≤ 2 * n, a i = b i) : candidates a n = candidates b n := by
  have hadm (x : ℕ) : admissible a n x ↔ admissible b n x := by
    unfold admissible
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  ext x
  simp only [candidates, shortCandidates, Set.mem_union, Set.mem_ofPred_eq, hadm,
    h (2 * n) le_rfl, h (2 * n - 1) (Nat.sub_le _ _)]

private theorem uniqueness {a b : ℕ → ℕ} (ha : IsA261931 a) (hb : IsA261931 b) :
    a = b := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hsmall : i < 2
    · interval_cases i
      · exact ha.1.trans hb.1.symm
      · exact ha.2.1.trans hb.2.1.symm
    let n := i / 2
    have hn : 1 ≤ n := by omega
    obtain ⟨ea, oa⟩ := ha.2.2 n hn
    obtain ⟨eb, ob⟩ := hb.2.2 n hn
    by_cases he : i = 2 * n
    · rw [he, ea, eb]
    have ho : i = 2 * n + 1 := by omega
    have hprev : ∀ j ≤ 2 * n, a j = b j := fun j hj => ih j (by omega)
    rw [sameCandidates hprev] at oa
    rw [ho]
    exact oa.unique ob

/- 用通式构造解。下文独立验证它在每一步取得完整候选集的最小值。 -/
private def seq (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i % 2 = 0 then 3 * i - 2 else
  if i = 1 then 2 else if i = 3 then 8 else if i = 5 then 20 else
  if i % 6 = 5 then 2 * (i - 4) else i - 2

private theorem evenTerm (n : ℕ) (hn : 1 ≤ n) : seq (2 * n) = 6 * n - 2 := by
  unfold seq
  split_ifs <;> omega

private theorem oddTerms (t : ℕ) (ht : 1 ≤ t) :
    seq (6 * t + 1) = 6 * t - 1 ∧ seq (6 * t + 3) = 6 * t + 1 ∧
    seq (6 * t + 5) = 12 * t + 2 := by
  have h2 (r : ℕ) : (6 * t + r) % 2 = r % 2 := by
    rw [Nat.add_mod, Nat.mul_mod]
    norm_num
  have h6 (r : ℕ) : (6 * t + r) % 6 = r % 6 := by
    rw [Nat.add_mod, Nat.mul_mod]
    norm_num
  have tail (i : ℕ) (hi : 7 ≤ i) (ho : i % 2 = 1) :
      seq i = if i % 6 = 5 then 2 * (i - 4) else i - 2 := by
    simp [seq, ho, show i ≠ 0 by omega, show i ≠ 1 by omega,
      show i ≠ 3 by omega, show i ≠ 5 by omega]
  rw [tail (6 * t + 1) (by omega) (by rw [h2]),
      tail (6 * t + 3) (by omega) (by rw [h2]),
      tail (6 * t + 5) (by omega) (by rw [h2])]
  norm_num [h6] <;> omega

private theorem blocks (n : ℕ) (hn : 3 ≤ n) :
    ∃ t : ℕ, 1 ≤ t ∧ (n = 3 * t ∨ n = 3 * t + 1 ∨ n = 3 * t + 2) := by
  exact ⟨n / 3, by omega, by omega⟩

/- 对每个出现的值恢复其下标。前六项中的 1、2、8、20 单独处理。 -/
private def idx (m : ℕ) : ℕ :=
  if m = 1 then 0 else if m = 2 then 1 else if m = 8 then 3 else if m = 20 then 5 else
  if m % 6 = 4 then (m + 2) / 3 else if m % 2 = 0 then m / 2 + 4 else m + 2

private theorem inverseAndRange (i : ℕ) :
    idx (seq i) = i ∧ 0 < seq i ∧ seq i % 3 ≠ 0 ∧
      ¬ ∃ s : ℕ, 2 ≤ s ∧ seq i = 12 * s + 8 := by
  by_cases hsmall : i ≤ 5
  · interval_cases i <;> norm_num [seq, idx] <;> omega
  by_cases he : i % 2 = 0
  · obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, 1 ≤ n ∧ i = 2 * n := ⟨i / 2, by omega, by omega⟩
    rw [evenTerm n hn]
    unfold idx
    split_ifs <;> omega
  obtain ⟨t, ht, h⟩ := blocks (i / 2) (by omega)
  obtain ⟨h₁, h₃, h₅⟩ := oddTerms t ht
  have hi : i = 6 * t + 1 ∨ i = 6 * t + 3 ∨ i = 6 * t + 5 := by omega
  rcases hi with rfl | rfl | rfl
  · rw [h₁]
    unfold idx
    split_ifs <;> omega
  · rw [h₃]
    unfold idx
    split_ifs <;> omega
  · rw [h₅]
    unfold idx
    split_ifs <;> omega

private theorem injective : Function.Injective seq :=
  Function.LeftInverse.injective (g := idx) (fun i => (inverseAndRange i).1)

private theorem collatz (m : ℕ) (hm : 5 ≤ m) (ho : m % 2 = 1) (h3 : m % 3 ≠ 0) :
    seq (m + 2) = m ∧ seq (m + 1) = 3 * m + 1 := by
  constructor
  · obtain ⟨t, ht, h⟩ := blocks ((m + 1) / 2) (by omega)
    have hi : m + 2 = 6 * t + 1 ∨ m + 2 = 6 * t + 3 := by omega
    rcases hi with h₁ | h₃
    · rw [h₁, (oddTerms t ht).1]
      omega
    · rw [h₃, (oddTerms t ht).2.1]
      omega
  · rw [show m + 1 = 2 * ((m + 1) / 2) by omega, evenTerm _ (by omega)]
    omega

private theorem range_iff (m : ℕ) : (∃ i, seq i = m) ↔
    0 < m ∧ m % 3 ≠ 0 ∧ ¬ ∃ s : ℕ, 2 ≤ s ∧ m = 12 * s + 8 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact (inverseAndRange i).2
  rintro ⟨hm, h3, h8⟩
  by_cases ho : m % 2 = 1
  · by_cases h : m < 5
    · have : m = 1 := by omega
      subst m
      exact ⟨0, rfl⟩
    exact ⟨m + 2, (collatz m (by omega) ho h3).1⟩
  by_cases h4 : m % 6 = 4
  · refine ⟨2 * (m / 6 + 1), ?_⟩
    rw [evenTerm _ (by omega)]
    omega
  let t := m / 12
  have rem : m = 12 * t + 2 ∨ m = 12 * t + 8 := by
    have hd : m = 12 * t + m % 12 := by omega
    generalize hr : m % 12 = r at hd
    have hr' : r < 12 := hr ▸ Nat.mod_lt _ (by decide)
    interval_cases r <;> omega
  rcases rem with h | h
  · by_cases ht : t = 0
    · exact ⟨1, (show seq 1 = 2 from rfl).trans (by omega)⟩
    exact ⟨6 * t + 5, (oddTerms t (by omega)).2.2.trans h.symm⟩
  · have ht : t < 2 := by
      by_contra! hge
      exact h8 ⟨t, hge, h⟩
    rcases (show m = 8 ∨ m = 20 by omega) with rfl | rfl
    · exact ⟨3, rfl⟩
    · exact ⟨5, rfl⟩

/- 单射性保证新项从未出现过。所有余 4 的数都已分配给正偶数下标。 -/
private theorem oddAdmissible (n : ℕ) : admissible seq n (seq (2 * n + 1)) := by
  refine ⟨(inverseAndRange _).2.2.1, ?_, ?_⟩
  · intro h4
    let k := seq (2 * n + 1) / 6 + 1
    have h : seq (2 * k) = seq (2 * n + 1) := by
      rw [evenTerm k (by omega)]
      omega
    have := injective h
    omega
  · intro i hi h
    have := injective h
    omega

/- 每组三步中，前两步取 (a(2n)-1)/3，第三步该数被 3 整除，
   因而取前一奇数项的两倍。三步均无需用到 2a(2n)。 -/
private theorem comparisons (n : ℕ) (hn : 3 ≤ n) :
    let u := (seq (2 * n) - 1) / 3
    let v := 2 * seq (2 * n - 1)
    let w := seq (2 * n + 1)
    (w = u ∨ w = v) ∧ (w ≤ u ∨ u % 3 = 0) ∧ w ≤ v ∧ w ≤ 2 * seq (2 * n) := by
  dsimp only
  rw [evenTerm n (by omega)]
  obtain ⟨t, ht, h⟩ := blocks n hn
  obtain ⟨h₁, h₃, h₅⟩ := oddTerms t ht
  rcases h with rfl | rfl | rfl
  · have prev : 6 * t ≤ seq (6 * t - 1) := by
      by_cases h : t = 1
      · subst t
        decide
      rw [show 6 * t - 1 = 6 * (t - 1) + 5 by omega, (oddTerms (t - 1) (by omega)).2.2]
      omega
    rw [show 2 * (3 * t) = 6 * t by omega, h₁]
    omega
  · rw [show 2 * (3 * t + 1) + 1 = 6 * t + 3 by omega, h₃,
        show 2 * (3 * t + 1) - 1 = 6 * t + 1 by omega, h₁]
    omega
  · rw [show 2 * (3 * t + 2) + 1 = 6 * t + 5 by omega, h₅,
        show 2 * (3 * t + 2) - 1 = 6 * t + 3 by omega, h₃]
    omega

private theorem shortMin (n : ℕ) (hn : 3 ≤ n) :
    IsLeast (shortCandidates seq n) (seq (2 * n + 1)) := by
  obtain ⟨choice, hu, hv, -⟩ := comparisons n hn
  refine ⟨⟨oddAdmissible n, choice⟩, ?_⟩
  rintro x ⟨hx, rfl | rfl⟩
  · exact hu.resolve_right hx.1
  · exact hv

private theorem fullMin (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (candidates seq n) (seq (2 * n + 1)) := by
  by_cases h : 3 ≤ n
  · have hs := shortMin n h
    refine ⟨Or.inl hs.1, ?_⟩
    rintro x (hx | ⟨_, rfl⟩)
    · exact hs.2 hx
    · exact (comparisons n h).2.2.2
  -- 最初两步分别由 2a(2) 和 2a(4) 给出最小值。
  interval_cases n
  · refine ⟨Or.inr ⟨oddAdmissible 1, rfl⟩, ?_⟩
    rintro x (⟨hx, rfl | rfl⟩ | ⟨_, rfl⟩)
    · exact (hx.2.2 0 (by decide) rfl).elim
    · exact (hx.2.1 rfl).elim
    · exact le_rfl
  · refine ⟨Or.inr ⟨oddAdmissible 2, rfl⟩, ?_⟩
    rintro x (⟨hx, rfl | rfl⟩ | ⟨_, rfl⟩)
    · exact (hx.1 rfl).elim
    · exact (hx.2.1 rfl).elim
    · exact le_rfl

private theorem satisfies : IsA261931 seq :=
  ⟨rfl, rfl, fun n hn => ⟨evenTerm n hn, fullMin n hn⟩⟩

end A261931Proof

open A261931Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a261931_c2.main :=
  ⟨A261931Proof.seq, satisfies, fun _ hb => uniqueness hb satisfies, oddTerms,
   injective, range_iff, shortMin, collatz⟩
