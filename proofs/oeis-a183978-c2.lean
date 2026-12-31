import OMAStatements.S_oeis_a183978_c2

open OMA.S_oeis_a183978_c2

namespace OMA.Count183978

private abbrev Row := Fin 2 → Bool
private def wt (r : Row) : ℕ := (r 0).toNat + (r 1).toNat
private def row (b c : Bool) : Row := Fin.cases b (fun _ => c)
private theorem row0 (b c : Bool) : row b c 0 = b := rfl
private theorem row1 (b c : Bool) : row b c 1 = c := rfl
private theorem mixed (b : Bool) : wt (row b (!b)) = 1 := by cases b <;> rfl
private theorem solid (b : Bool) : wt (row b b) ≠ 1 := by cases b <;> decide
private theorem row_form (r : Row) :
    r = row (r 0) (if wt r = 1 then !(r 0) else r 0) := by
  funext i
  fin_cases i
  · rfl
  · change r 1 = if wt r = 1 then !(r 0) else r 0
    cases h₀ : r 0 <;> cases h₁ : r 1 <;> simp [wt, h₀, h₁]

private def Uniform (k : ℕ) :=
  {f : Fin (k + 1) → Row // ∀ i j, wt (f i) = wt (f j)}

private def uniformEquiv (k : ℕ) : Uniform k ≃ Bool ⊕ (Fin (k + 1) → Bool) where
  toFun f := if wt (f.val 0) = 1 then Sum.inr (fun i => f.val i 0)
    else Sum.inl (f.val 0 0)
  invFun s := match s with
    | Sum.inl b => ⟨fun _ => row b b, fun _ _ => rfl⟩
    | Sum.inr g => ⟨fun i => row (g i) (!(g i)), fun i j => (mixed _).trans (mixed _).symm⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    have h := f.property i 0
    by_cases h₀ : wt (f.val 0) = 1
    · simpa [h₀, h] using (row_form (f.val i)).symm
    · simp only [h₀, if_false]
      have hi := row_form (f.val i)
      have hz := row_form (f.val 0)
      simp only [h, h₀, if_false] at hi
      simp only [h₀, if_false] at hz
      rw [hi]
      have hb : f.val i 0 = f.val 0 0 := by
        revert h
        rw [hi, hz]
        cases (f.val i 0) <;> cases (f.val 0 0) <;> decide
      rw [hb]
  right_inv s := by
    cases s <;> simp [mixed, solid, row0]

private def ev (n : ℕ) (i : Fin ((n + 1) / 2 + 1)) : Fin (n + 2) :=
  ⟨2 * i.val, by omega⟩
private def od (n : ℕ) (i : Fin (n / 2 + 1)) : Fin (n + 2) :=
  ⟨2 * i.val + 1, by omega⟩
private def half (n : ℕ) (i : Fin (n + 2)) :
    Fin ((n + 1) / 2 + 1) ⊕ Fin (n / 2 + 1) :=
  if h : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
  else Sum.inr ⟨i.val / 2, by omega⟩
private theorem half_ev (n : ℕ) (i) : half n (ev n i) = Sum.inl i := by
  have h : (ev n i).val % 2 = 0 := by simp [ev]
  simp only [half, h, dite_true]
  congr 1
  apply Fin.ext
  change 2 * i.val / 2 = i.val
  omega
private theorem half_od (n : ℕ) (i) : half n (od n i) = Sum.inr i := by
  have h : (od n i).val % 2 ≠ 0 := by change (2 * i.val + 1) % 2 ≠ 0; omega
  simp only [half, h, dite_false]
  congr 1
  apply Fin.ext
  change (2 * i.val + 1) / 2 = i.val
  omega

private theorem sum_eq (n : ℕ) (A : Fin (n + 2) → Row) (i : Fin (n + 1)) (j : Fin 1) :
    subblockSum A i j = wt (A i.castSucc) + wt (A i.succ) := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  have h₀ : (0 : Fin 1).castSucc = (0 : Fin 2) := by decide
  have h₁ : (0 : Fin 1).succ = (1 : Fin 2) := by decide
  simp only [subblockSum, wt, h₀, h₁, Nat.add_assoc]

private theorem parity (n : ℕ) (A : Fin (n + 2) → Row) (h : isValid (n + 1) A)
    (k : ℕ) (hk : k < n + 2) :
    wt (A ⟨k, hk⟩) = wt (A ⟨k % 2, by omega⟩) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 2
    · congr 2
      exact Fin.ext (Nat.mod_eq_of_lt hsmall).symm
    · obtain ⟨s, hs⟩ := h
      have h₀ := hs ⟨k - 2, by omega⟩ 0
      have h₁ := hs ⟨k - 1, by omega⟩ 0
      rw [sum_eq] at h₀ h₁
      have e₀ : (⟨k - 2, by omega⟩ : Fin (n + 1)).succ = ⟨k - 1, by omega⟩ :=
        Fin.ext (by change k - 2 + 1 = k - 1; omega)
      have e₁ : (⟨k - 1, by omega⟩ : Fin (n + 1)).succ = ⟨k, hk⟩ :=
        Fin.ext (by change k - 1 + 1 = k; omega)
      rw [e₀] at h₀
      rw [e₁] at h₁
      change wt (A ⟨k - 2, by omega⟩) + wt (A ⟨k - 1, by omega⟩) = s at h₀
      change wt (A ⟨k - 1, by omega⟩) + wt (A ⟨k, hk⟩) = s at h₁
      have hh := ih (k - 2) (by omega) (by omega)
      have he : (⟨(k - 2) % 2, by omega⟩ : Fin (n + 2)) = ⟨k % 2, by omega⟩ :=
        Fin.ext (by change (k - 2) % 2 = k % 2; omega)
      rw [he] at hh
      omega

private def split (n : ℕ) :
    {A : Fin (n + 2) → Row // isValid (n + 1) A} ≃
      Uniform ((n + 1) / 2) × Uniform (n / 2) where
  toFun A :=
    (⟨fun i => A.val (ev n i), by
        intro i j
        have base (i : Fin ((n + 1) / 2 + 1)) :
            wt (A.val (ev n i)) = wt (A.val ⟨0, by omega⟩) := by
          refine (parity n A.val A.property (ev n i).val (ev n i).isLt).trans ?_
          exact congrArg (wt ∘ A.val) (Fin.ext (by change (2 * i.val) % 2 = 0; omega))
        exact (base i).trans (base j).symm⟩,
     ⟨fun i => A.val (od n i), by
        intro i j
        have base (i : Fin (n / 2 + 1)) :
            wt (A.val (od n i)) = wt (A.val ⟨1, by omega⟩) := by
          refine (parity n A.val A.property (od n i).val (od n i).isLt).trans ?_
          exact congrArg (wt ∘ A.val) (Fin.ext (by change (2 * i.val + 1) % 2 = 1; omega))
        exact (base i).trans (base j).symm⟩)
  invFun U :=
    ⟨fun i => (half n i).elim U.1.val U.2.val, by
      refine ⟨wt (U.1.val 0) + wt (U.2.val 0), fun i j => ?_⟩
      rw [sum_eq]
      have hs (a : Fin (n + 2)) :
          wt ((half n a).elim U.1.val U.2.val) =
            if a.val % 2 = 0 then wt (U.1.val 0) else wt (U.2.val 0) := by
        unfold half
        split
        · exact U.1.property _ 0
        · exact U.2.property _ 0
      rw [hs, hs]
      change (if i.val % 2 = 0 then _ else _) +
        (if (i.val + 1) % 2 = 0 then _ else _) = _
      split <;> split <;> omega⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    change (half n i).elim (fun j => A.val (ev n j)) (fun j => A.val (od n j)) = A.val i
    unfold half
    split
    · apply congrArg A.val
      apply Fin.ext
      change 2 * (i.val / 2) = i.val
      omega
    · apply congrArg A.val
      apply Fin.ext
      change 2 * (i.val / 2) + 1 = i.val
      omega
  right_inv U := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change (half n (ev n i)).elim U.1.val U.2.val = U.1.val i
      rw [half_ev]
      rfl
    · apply Subtype.ext
      funext i
      change (half n (od n i)).elim U.1.val U.2.val = U.2.val i
      rw [half_od]
      rfl

private theorem uniform_card (k : ℕ) : Nat.card (Uniform k) = 2 * (2 ^ k + 1) := by
  rw [Nat.card_congr (uniformEquiv k)]
  simp [Nat.card_eq_fintype_card, pow_succ]
  ring

private theorem round_floor (n : ℕ) : ⌊(n : ℚ) / 2⌋₊ = n / 2 := by
  have hl : 2 * (n / 2) ≤ n := by omega
  have hu : n < 2 * (n / 2 + 1) := by omega
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).2 (by
      push_cast
      linarith [show (2 : ℚ) * (↑(n / 2) : ℚ) + 2 > n by exact_mod_cast hu]))
  · apply Nat.le_floor
    linarith [show (2 : ℚ) * (↑(n / 2) : ℚ) ≤ n by exact_mod_cast hl]

private theorem round_ceil (n : ℕ) : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := by
  have hu : n ≤ 2 * ((n + 1) / 2) := by omega
  apply le_antisymm
  · apply Nat.ceil_le.2
    linarith [show (n : ℚ) ≤ 2 * (↑((n + 1) / 2) : ℚ) by exact_mod_cast hu]
  · have hh := Nat.le_ceil ((n : ℚ) / 2)
    have hn : n ≤ 2 * ⌈(n : ℚ) / 2⌉₊ := by
      exact_mod_cast (show (n : ℚ) ≤ 2 * (↑⌈(n : ℚ) / 2⌉₊ : ℚ) by linarith)
    omega

end OMA.Count183978

open OMA.Count183978

theorem OMA.solution : type_of% @OMA.S_oeis_a183978_c2.main := by
  intro n
  unfold a
  rw [Nat.card_congr (split n), Nat.card_prod, uniform_card, uniform_card, round_floor, round_ceil]
  have h (x y : ℕ) : (2 * x) * (2 * y) = (x * y) * 4 := by ring
  rw [h]
  omega
