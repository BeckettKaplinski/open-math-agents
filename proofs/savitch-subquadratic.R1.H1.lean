import OMAReductions.R_savitch_subquadratic_R1

-- Credit: @charlesbreeze with OpenAI GPT-6 (proof and Lean formalization).
-- Credit: @nlhoahiep (statement and machine model), @mcmorrod-web (reduction, with Gemini).
-- Source: https://lefttosolve.com/cs/p/savitch-subquadratic
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/422275
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25cb0c55baac785c20d1cce5b3a76e3ed55f5ca1/reductions/savitch-subquadratic.R1.lean
-- Background from the statement: W. J. Savitch (JCSS 1970), J. Cook and I. Mertz (STOC 2024).

open OMA.S_savitch_subquadratic

namespace SavitchEncoding

private lemma decode (m : ℕ) : m.bits.foldr Nat.bit 0 = m := by
  induction m using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h, List.foldr_cons, ih]

private def frame (l u : List Bool) : List Bool :=
  l.flatMap (fun b => [true,b]) ++ (false :: false :: u)

private lemma parse (l r u v : List Bool) :
    frame l u = frame r v → l = r ∧ u = v := by
  induction l generalizing r with
  | nil => cases r <;> simp [frame]
  | cons a l ih =>
    cases r with
    | nil => simp [frame]
    | cons b r =>
      change (true :: a :: frame l u) = (true :: b :: frame r v) → _
      intro h
      obtain ⟨hab,ht⟩ := List.cons.inj (List.cons.inj h).2
      obtain ⟨hl,hu⟩ := ih r ht
      exact ⟨by rw [hab,hl],hu⟩

private lemma readCode (m n : ℕ) (u v : List Bool) (h : code m ++ u = code n ++ v) :
    m = n ∧ u = v := by
  simp only [code, List.append_assoc] at h
  obtain ⟨hb,hu⟩ := parse m.bits n.bits u v h
  exact ⟨by simpa only [decode] using congrArg (fun l : List Bool => l.foldr Nat.bit 0) hb,hu⟩

-- The two adjacency matrices can have different contents but their rows have the same width.
private lemma skipRows {n : ℕ} (a b : Fin n → Fin n → Bool)
    (l : List (Fin n)) (u v : List Bool)
    (h : (l.flatMap fun i => (List.finRange n).map (a i)) ++ u =
         (l.flatMap fun i => (List.finRange n).map (b i)) ++ v) : u = v := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    exact ih (List.append_inj_right h (by simp))

private lemma unique {q : ℕ} (M : Machine q) (x : List Bool) (t s : ℕ) (c : Config q)
    (r u : Bool × ℕ) (hr : M.run x t c = some r) (hu : M.run x s c = some u) :
    r = u := by
  induction t generalizing s c r u with
  | zero => simp [Machine.run] at hr
  | succ t ih =>
    cases s with
    | zero => simp [Machine.run] at hu
    | succ s =>
      cases e : M.step x c with
      | inl b =>
        rw [Machine.run, e] at hr hu
        exact Option.some.inj (hr.symm.trans hu)
      | inr d =>
        simp only [Machine.run, e, Option.map_eq_some_iff] at hr hu
        obtain ⟨v,hv,rfl⟩ := hr
        obtain ⟨w,hw,rfl⟩ := hu
        rw [ih s d v w hv hw]

-- Starting at any head position costs at most one extra cell per transition.
private lemma bound {q : ℕ} (M : Machine q) (x : List Bool) (t : ℕ) (c : Config q)
    (r : Bool × ℕ) (hr : M.run x t c = some r) : r.2 ≤ c.workHead + t := by
  induction t generalizing c r with
  | zero => simp [Machine.run] at hr
  | succ t ih =>
    cases e : M.step x c with
    | inl b =>
      simp only [Machine.run, e, Option.some.injEq] at hr
      subst r
      exact Nat.le_add_right _ _
    | inr d =>
      have hstep : d.workHead ≤ c.workHead + 1 := by
        unfold Machine.step at e
        split at e
        · contradiction
        · rename_i s b mi mw h
          cases Sum.inr.inj e
          cases mw <;> simp [Move.apply]
          omega
      simp only [Machine.run, e, Option.map_eq_some_iff] at hr
      obtain ⟨v,hv,rfl⟩ := hr
      exact max_le (Nat.le_add_right _ _) ((ih d v hv).trans (by omega))

end SavitchEncoding

open SavitchEncoding

theorem OMA.solution : OMA.R_savitch_subquadratic_R1.H1 := by
  refine ⟨readCode, ?_, @SavitchEncoding.unique, ?_, ?_⟩
  · intro n a s t n' a' s' t' h
    simp only [encode, List.append_assoc] at h
    obtain ⟨rfl,h⟩ := readCode _ _ _ _ h
    obtain ⟨hs,ht⟩ := readCode _ _ _ _ (skipRows a a' (List.finRange _) _ _ h)
    have ht' : code t ++ [] = code t' ++ [] := by simpa using ht
    exact ⟨rfl,hs,(readCode _ _ _ _ ht').1⟩
  · intro q M x t b m h
    simpa [Machine.init] using bound M x t M.init (b,m) h
  · intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    exact ⟨k,hk.le⟩
