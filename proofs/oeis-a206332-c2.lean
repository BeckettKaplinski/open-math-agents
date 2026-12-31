import OMAStatements.S_oeis_a206332_c2

open OMA.S_oeis_a206332_c2

private def hit (m : ℕ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ A092754 n = m

private theorem a_step (n d : ℕ) (hn : 1 ≤ n) (hd : d < 2) :
    A092754 (2*n+d) = 2*A092754 n+1+d := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2*n+d = k+2 := ⟨2*n+d-2, by omega⟩
  rw [hk, A092754]
  rw [← hk]
  have hdiv : (2*n+d)/2 = n := by omega
  have hmod : (2*n+d)%2 = d := by omega
  rw [hdiv, hmod]
  interval_cases d <;> simp <;> omega

private theorem a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < A092754 n := by
  by_cases h : n = 1
  · subst n
    rw [A092754]
    omega
  · have he : n = 2*(n/2)+n%2 := by omega
    calc
      0 < 2*A092754 (n/2)+1+n%2 := by omega
      _ = A092754 n := by rw [← a_step (n/2) (n%2) (by omega) (by omega), ← he]

private theorem hit_step (m d : ℕ) (hm : 0 < m) (hd : d < 2) :
    hit (2*m+1+d) ↔ hit m := by
  constructor
  · rintro ⟨n, hn, he⟩
    have hn2 : n ≠ 1 := by
      intro h
      subst n
      have h1 : A092754 1 = 1 := by rw [A092754]
      omega
    have hn' : 1 ≤ n/2 := by omega
    have h : A092754 n = 2*A092754 (n/2)+1+n%2 := by
      rw [← a_step (n/2) (n%2) hn' (by omega), show 2*(n/2)+n%2 = n by omega]
    exact ⟨n/2, hn', by omega⟩
  · rintro ⟨n, hn, he⟩
    exact ⟨2*n+d, by omega, by rw [a_step n d hn hd, he]⟩

private theorem hit_two : ¬ hit 2 := by
  rintro ⟨n, hn, he⟩
  by_cases h : n = 1
  · subst n
    rw [A092754] at he
    omega
  · have hn' : 1 ≤ n/2 := by omega
    have h : A092754 n = 2*A092754 (n/2)+1+n%2 := by
      rw [← a_step (n/2) (n%2) hn' (by omega), show 2*(n/2)+n%2 = n by omega]
    have := a_pos (n/2) hn'
    omega

private theorem word_step (m d : ℕ) (hm : 0 < m) (hd : d < 2) :
    (word (2*m+1+d)).head? = (word m).head? := by
  have hnum : 2*m+1+d+1 = 2*(m+1)+d := by omega
  unfold word
  rw [hnum, Nat.digits_eq_cons_digits_div (by omega : 1 < (2 : ℕ)) (by omega : 2*(m+1)+d ≠ 0)]
  rw [show (2*(m+1)+d)/2 = m+1 by omega]
  simp only [List.reverse_cons]
  have hlen : 1 < ((Nat.digits 2 (m+1)).reverse).length := by
    rw [List.length_reverse, Nat.lt_digits_length_iff (by omega : 1 < (2 : ℕ))]
    simp
    omega
  generalize hh : (Nat.digits 2 (m+1)).reverse = l at hlen ⊢
  cases l with
  | nil => simp at hlen
  | cons a l =>
    cases l with
    | nil => simp at hlen
    | cons b l => rfl

private theorem head_iff (m : ℕ) (hm : 0 < m) :
    (word m).head? = some 1 ↔ ¬ hit m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m
      have hw : (word 1).head? = some 0 := by decide
      have hh : hit 1 := ⟨1, by omega, by rw [A092754]⟩
      simp [hw, hh]
    by_cases h2 : m = 2
    · subst m
      have hw : (word 2).head? = some 1 := by decide
      simp [hw, hit_two]
    let k := (m-1)/2
    let d := (m-1)%2
    have hk : 0 < k := by dsimp [k]; omega
    have hkm : k < m := by dsimp [k]; omega
    have hd : d < 2 := by dsimp [d]; omega
    have he : 2*k+1+d = m := by dsimp [k, d]; omega
    rw [← he, word_step k d hk hd, hit_step k d hk hd]
    exact ih k hkm hk

theorem OMA.solution : type_of% @OMA.S_oeis_a206332_c2.main := by
  ext m
  change (0 < m ∧ ∀ n : ℕ, 1 ≤ n → A092754 n ≠ m) ↔
    (0 < m ∧ (word m).head? = some 1)
  constructor
  · rintro ⟨hm, ha⟩
    exact ⟨hm, (head_iff m hm).2 (by rintro ⟨n, hn, he⟩; exact ha n hn he)⟩
  · rintro ⟨hm, hw⟩
    exact ⟨hm, fun n hn he => (head_iff m hm).1 hw ⟨n, hn, he⟩⟩
