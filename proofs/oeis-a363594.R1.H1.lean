import OMAReductions.R_oeis_a363594_R1

-- A363594。下方 A359804 的有限状态计算及计数界改编自 @wzwzwz9394
-- 在 lefttosolve2/open-math-agents 的 proofs/oeis-a361504.lean (c4641b68)。
-- 这里只需 2 的选取界和大素数步骤的互素性，无须证明整个排列性质。
namespace ReversePrefix

noncomputable def leastNonDivPrime (x : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ x}

noncomputable def extend (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ leastNonDivPrime (l.getD 1 0 * l.getD 0 0) ∣ m ∧ m ∉ l}

noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => extend (terms k) :: terms k

end ReversePrefix

namespace Replay
inductive R where
  | st (a b c d e f g h i : Nat)
  deriving DecidableEq
noncomputable def adv3 (c : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add c 3)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 6)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 9)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 12)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 15)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 18)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 21)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 24)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 27)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 30)) (fun _ _ => 0) (Nat.sub (Nat.gcd (Nat.add c 30) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 27) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 24) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 21) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 18) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 15) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 12) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 9) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 6) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 3) 385) 1))
noncomputable def adv5 (d e f : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add d 5)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 10)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 15)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 20)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 25)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 30)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 35)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 40)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 45)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 50)) (fun _ _ => 0) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 50) 7) (Nat.sub (Nat.add d 50) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 50) 11) (Nat.sub (Nat.add d 50) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 45) 7) (Nat.sub (Nat.add d 45) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 45) 11) (Nat.sub (Nat.add d 45) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 40) 7) (Nat.sub (Nat.add d 40) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 40) 11) (Nat.sub (Nat.add d 40) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 35) 7) (Nat.sub (Nat.add d 35) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 35) 11) (Nat.sub (Nat.add d 35) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 30) 7) (Nat.sub (Nat.add d 30) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 30) 11) (Nat.sub (Nat.add d 30) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 25) 7) (Nat.sub (Nat.add d 25) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 25) 11) (Nat.sub (Nat.add d 25) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 20) 7) (Nat.sub (Nat.add d 20) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 20) 11) (Nat.sub (Nat.add d 20) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 15) 7) (Nat.sub (Nat.add d 15) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 15) 11) (Nat.sub (Nat.add d 15) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 10) 7) (Nat.sub (Nat.add d 10) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 10) 11) (Nat.sub (Nat.add d 10) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 5) 7) (Nat.sub (Nat.add d 5) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 5) 11) (Nat.sub (Nat.add d 5) f)))))
noncomputable def adv7 (d e f : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add e 7)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 14)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 21)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 28)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 35)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 42)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 49)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 56)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 63)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 70)) (fun _ _ => 0) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 70) 5) (Nat.sub (Nat.add e 70) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 70) 11) (Nat.sub (Nat.add e 70) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 63) 5) (Nat.sub (Nat.add e 63) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 63) 11) (Nat.sub (Nat.add e 63) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 56) 5) (Nat.sub (Nat.add e 56) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 56) 11) (Nat.sub (Nat.add e 56) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 49) 5) (Nat.sub (Nat.add e 49) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 49) 11) (Nat.sub (Nat.add e 49) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 42) 5) (Nat.sub (Nat.add e 42) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 42) 11) (Nat.sub (Nat.add e 42) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 35) 5) (Nat.sub (Nat.add e 35) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 35) 11) (Nat.sub (Nat.add e 35) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 28) 5) (Nat.sub (Nat.add e 28) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 28) 11) (Nat.sub (Nat.add e 28) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 21) 5) (Nat.sub (Nat.add e 21) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 21) 11) (Nat.sub (Nat.add e 21) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 14) 5) (Nat.sub (Nat.add e 14) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 14) 11) (Nat.sub (Nat.add e 14) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 7) 5) (Nat.sub (Nat.add e 7) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 7) 11) (Nat.sub (Nat.add e 7) f)))))
noncomputable def adv11 (d e f : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add f 11)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 22)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 33)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 44)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 55)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 66)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 77)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 88)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 99)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 110)) (fun _ _ => 0) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 110) 5) (Nat.sub (Nat.add f 110) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 110) 7) (Nat.sub (Nat.add f 110) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 99) 5) (Nat.sub (Nat.add f 99) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 99) 7) (Nat.sub (Nat.add f 99) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 88) 5) (Nat.sub (Nat.add f 88) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 88) 7) (Nat.sub (Nat.add f 88) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 77) 5) (Nat.sub (Nat.add f 77) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 77) 7) (Nat.sub (Nat.add f 77) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 66) 5) (Nat.sub (Nat.add f 66) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 66) 7) (Nat.sub (Nat.add f 66) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 55) 5) (Nat.sub (Nat.add f 55) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 55) 7) (Nat.sub (Nat.add f 55) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 44) 5) (Nat.sub (Nat.add f 44) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 44) 7) (Nat.sub (Nat.add f 44) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 33) 5) (Nat.sub (Nat.add f 33) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 33) 7) (Nat.sub (Nat.add f 33) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 22) 5) (Nat.sub (Nat.add f 22) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 22) 7) (Nat.sub (Nat.add f 22) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 11) 5) (Nat.sub (Nat.add f 11) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 11) 7) (Nat.sub (Nat.add f 11) e)))))
noncomputable def adv13 (g : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add g 13)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 26)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 39)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 52)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 65)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 78)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 91)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 104)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 117)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 130)) (fun _ _ => 0) (Nat.sub (Nat.gcd (Nat.add g 130) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 117) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 104) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 91) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 78) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 65) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 52) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 39) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 26) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 13) 1155) 1))
noncomputable def step (s : R) : R :=
 R.rec (motive := fun _ => R) (fun a b c d e f g h i =>
   let t := Nat.mul a b
   (Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) (R.st b 1 c d e f g h (Nat.add i 1)) (fun _ _ => let u := adv13 g; R.st b u c d e f u h i) (Nat.mod t 13))) (fun _ _ => let u := adv11 d e f; R.st b u c d e u g h i) (Nat.mod t 11))) (fun _ _ => let u := adv7 d e f; R.st b u c d u f g h i) (Nat.mod t 7))) (fun _ _ => let u := adv5 d e f; R.st b u c u e f g h i) (Nat.mod t 5))) (fun _ _ => let u := adv3 c; R.st b u u d e f g h i) (Nat.mod t 3))) (fun _ _ => R.st b 2 c d e f g (Nat.add h 1) i) (Nat.mod t 2))) s

noncomputable def run (k : Nat) (s : R) : R :=
 Nat.rec (motive := fun _ => R → R) step (fun _ f x => f (f x)) k s

end Replay

namespace A361504Closure

open ReversePrefix

noncomputable def item : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | i + 2 => ReversePrefix.extend (terms i)

lemma first_pair (i : ℕ) :
    (terms i).getD 1 0 = item i ∧ (terms i).getD 0 0 = item (i + 1) := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    rw [terms]
    exact ⟨ih.2, rfl⟩

lemma chooser_prime (x : ℕ) (hx : 0 < x) : (leastNonDivPrime x).Prime := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (x + 1)
  have h : ¬p ∣ x := fun hd ↦ (Nat.not_le_of_lt hp) (Nat.le_of_dvd hx hd)
  exact (Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬p ∣ x}) ⟨p, hprime, h⟩).1

lemma choose_spec (i : ℕ) (hi : 0 < item i) (hj : 0 < item (i + 1)) :
    0 < item (i + 2) ∧
    leastNonDivPrime ((terms i).getD 1 0 * (terms i).getD 0 0) ∣ item (i + 2) ∧
    item (i + 2) ∉ terms i := by
  let p := leastNonDivPrime ((terms i).getD 1 0 * (terms i).getD 0 0)
  have hp : p.Prime := by
    apply chooser_prime
    rw [(first_pair i).1, (first_pair i).2]
    exact Nat.mul_pos hi hj
  have hgt : (terms i).sum < ((terms i).sum + 1) * p :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hp.pos)
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ p ∣ m ∧ m ∉ terms i})
    ⟨_, Nat.lt_of_le_of_lt (Nat.zero_le _) hgt, dvd_mul_left _ _,
      fun h ↦ hgt.not_ge (List.le_sum_of_mem h)⟩

lemma item_positive (i : ℕ) : 0 < item i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact Nat.zero_lt_succ 0
    | 1 => exact Nat.zero_lt_succ 1
    | j + 2 => exact (choose_spec j (ih j (by omega)) (ih (j + 1) (by omega))).1

lemma mem_terms {x k : ℕ} : x ∈ terms k ↔ ∃ i : ℕ, i < k + 2 ∧ item i = x := by
  induction k with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨0, by decide, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp [item]
  | succ k ih =>
    rw [terms, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k + 2, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases he : i = k + 2
      · subst i
        exact .inl rfl
      · exact .inr ⟨i, by omega, rfl⟩

lemma item_ne {i j : ℕ} (h : i < j) : item i ≠ item j := by
  match j with
  | 0 => omega
  | 1 =>
    have : i = 0 := by omega
    rw [this, item, item]
    decide
  | k + 2 =>
    intro he
    exact (choose_spec k (item_positive k) (item_positive (k + 1))).2.2
      (mem_terms.mpr ⟨i, h, he⟩)

lemma item_injective : Function.Injective item := by
  intro i j h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact (item_ne h' h).elim
  · exact h'
  · exact (item_ne h' h.symm).elim

lemma length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [terms, List.length_cons, ih]

lemma reverse_terms {i k : ℕ} (hi : i < k + 2) : (terms k).reverse.getD i 0 = item i := by
  induction k with
  | zero => interval_cases i <;> rfl
  | succ k ih =>
    rw [terms, List.reverse_cons]
    by_cases h : i < k + 2
    · rw [List.getD_append _ _ _ _ (by simpa [length_terms] using h)]
      exact ih h
    · have he : i = k + 2 := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by simp [length_terms]), List.length_reverse,
        length_terms, Nat.sub_self]
      rfl


lemma st_reverse (k : ℕ) : OMA.S_oeis_a363594.st k = (terms k).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [OMA.S_oeis_a363594.st, ih, terms, List.reverse_cons]
    have h₁ : (terms k).reverse.getD ((terms k).reverse.length - 2) 0 =
        (terms k).getD 1 0 := by
      rw [List.length_reverse, List.getD_reverse _ (by rw [length_terms]; omega),
        show (terms k).length - 1 - ((terms k).length - 2) = 1 by rw [length_terms]; omega]
    have h₀ : (terms k).reverse.getLastD 0 = (terms k).getD 0 0 := by
      cases terms k with
      | nil => rfl
      | cons a l =>
        rw [List.reverse_cons]
        exact List.getLastD_concat (l := l.reverse) (a := 0) (b := a)
    have he : OMA.S_oeis_a363594.next (terms k).reverse = extend (terms k) := by
      simp only [OMA.S_oeis_a363594.next, extend, leastNonDivPrime, h₁, h₀, List.mem_reverse]
    rw [he]

lemma source_item (i : ℕ) : OMA.S_oeis_a363594.b (i + 1) = item i := by
  rw [OMA.S_oeis_a363594.b, st_reverse, Nat.add_sub_cancel]
  exact reverse_terms (by omega)

/-- The next prime after the prefix of length k+2. -/
noncomputable def selected (k : ℕ) : ℕ :=
  leastNonDivPrime ((terms k).getD 1 0 * (terms k).getD 0 0)

/-- Last output selected by p, including the initial 2 as a 2-step. -/
noncomputable def b : ℕ → ℕ → ℕ
  | 0, p => if p = 2 then 2 else 0
  | k + 1, p => if p = selected k then item (k + 2) else b k p

lemma selected_item (k : ℕ) : selected k = leastNonDivPrime (item k * item (k + 1)) := by
  rw [selected, (first_pair k).1, (first_pair k).2]

lemma selected_spec (k : ℕ) :
    (selected k).Prime ∧ ¬selected k ∣ item k * item (k + 1) := by
  rw [selected_item]
  have hpos := Nat.mul_pos (item_positive k) (item_positive (k + 1))
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (item k * item (k + 1) + 1)
  exact Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬p ∣ item k * item (k + 1)})
    ⟨p, hprime, fun hd ↦ (Nat.not_le_of_lt hp) (Nat.le_of_dvd hpos hd)⟩

lemma selected_prime (k : ℕ) : (selected k).Prime := (selected_spec k).1

lemma smaller_dvd {k q : ℕ} (hq : q.Prime) (hlt : q < selected k) :
    q ∣ item k * item (k + 1) := by
  by_contra hn
  rw [selected_item] at hlt
  exact hlt.not_ge (Nat.sInf_le (s := {p : ℕ | p.Prime ∧ ¬p ∣ item k * item (k + 1)}) ⟨hq, hn⟩)

lemma selected_eq_iff {k p : ℕ} (hp : p.Prime) :
    selected k = p ↔ ¬p ∣ item k * item (k + 1) ∧
      ∀ q : ℕ, q.Prime → q < p → q ∣ item k * item (k + 1) := by
  constructor
  · rintro rfl
    exact ⟨(selected_spec k).2, fun _ hq hl ↦ smaller_dvd hq hl⟩
  · rintro ⟨hn, hall⟩
    apply le_antisymm
    · rw [selected_item]
      exact Nat.sInf_le (s := {q : ℕ | q.Prime ∧ ¬q ∣ item k * item (k + 1)}) ⟨hp, hn⟩
    · exact le_of_not_gt fun h ↦ (selected_spec k).2 (hall _ (selected_prime k) h)

lemma selected_dvd (k : ℕ) : selected k ∣ item (k + 2) :=
  (choose_spec k (item_positive k) (item_positive (k + 1))).2.1

lemma next_fresh (k : ℕ) : item (k + 2) ∉ terms k :=
  (choose_spec k (item_positive k) (item_positive (k + 1))).2.2

lemma next_le {k v : ℕ} (hv : 0 < v) (hd : selected k ∣ v) (hf : v ∉ terms k) :
    item (k + 2) ≤ v :=
  Nat.sInf_le (s := {u : ℕ | 0 < u ∧ selected k ∣ u ∧ u ∉ terms k}) ⟨hv, hd, hf⟩

lemma before_next {k v : ℕ} (hv : 0 < v) (hd : selected k ∣ v) (hl : v < item (k + 2)) :
    v ∈ terms k :=
  by_contra fun h ↦ hl.not_ge (next_le hv hd h)

lemma b_zero (p : ℕ) : b 0 p = if p = 2 then 2 else 0 := by rw [b]

lemma b_succ (k p : ℕ) :
    b (k + 1) p = if p = selected k then item (k + 2) else b k p := by rw [b]

lemma b_update {k p : ℕ} (h : selected k = p) : b (k + 1) p = item (k + 2) := by
  rw [b_succ, if_pos h.symm]

lemma b_stays {k p : ℕ} (h : p ≠ selected k) : b (k + 1) p = b k p := by
  rw [b_succ, if_neg h]

lemma b_dvd (k p : ℕ) : p ∣ b k p := by
  induction k with
  | zero =>
    rw [b_zero]
    split
    · subst p
      exact dvd_refl _
    · exact dvd_zero _
  | succ k ih =>
    by_cases he : p = selected k
    · subst p
      rw [b_update rfl]
      exact selected_dvd k
    · rwa [b_stays he]

lemma b_covers {k p x : ℕ} (hx : 0 < x) (hd : p ∣ x) (hl : x ≤ b k p) :
    x ∈ terms k := by
  induction k with
  | zero =>
    rw [b_zero] at hl
    split at hl
    · subst p
      have : x = 2 := by omega
      rw [this, terms]
      simp
    · omega
  | succ k ih =>
    rw [terms, List.mem_cons]
    by_cases he : p = selected k
    · subst p
      rw [b_update rfl] at hl
      rcases hl.eq_or_lt with he | hlt
      · exact .inl he
      · exact .inr (before_next hx hd hlt)
    · rw [b_stays he] at hl
      exact .inr (ih hl)

lemma b_lt_next {k q : ℕ} (hd : q ∣ item (k + 2)) : b k q < item (k + 2) :=
  lt_of_not_ge fun hl ↦ next_fresh k (b_covers (item_positive _) hd hl)

lemma b_lt_updated {k p : ℕ} (h : selected k = p) : b k p < b (k + 1) p := by
  subst p
  rw [b_update rfl]
  exact b_lt_next (selected_dvd k)

lemma b_mono (p : ℕ) : Monotone (fun k ↦ b k p) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases he : p = selected k
  · exact (b_lt_updated he.symm).le
  · exact (b_stays he).ge

/-- Formula (1), with k+2 terms and with the isolated first term made explicit. -/
theorem mem_iff {k x : ℕ} :
    x ∈ terms k ↔ x = 1 ∨ 0 < x ∧ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ x ≤ b k p := by
  constructor
  · induction k with
    | zero =>
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl)
      · exact .inr ⟨by decide, 2, Nat.prime_two, dvd_refl _, by simp [b_zero]⟩
      · exact .inl rfl
    | succ k ih =>
      rw [terms, List.mem_cons]
      rintro (rfl | hm)
      · exact .inr ⟨item_positive (k + 2), selected k, selected_prime k, selected_dvd k,
          (b_update (k := k) rfl).ge⟩
      · rcases ih hm with h | ⟨hx, p, hp, hd, hl⟩
        · exact .inl h
        · exact .inr ⟨hx, p, hp, hd, hl.trans (b_mono p (Nat.le_succ _))⟩
  · rintro (rfl | ⟨hx, p, _, hd, hl⟩)
    · exact mem_terms.mpr ⟨0, by omega, rfl⟩
    · exact b_covers hx hd hl

lemma fresh_iff {k x : ℕ} (hx : 1 < x) :
    x ∉ terms k ↔ ∀ p : ℕ, p.Prime → p ∣ x → b k p < x := by
  constructor
  · intro h p _ hd
    exact lt_of_not_ge fun hl ↦ h (b_covers (by omega) hd hl)
  · intro h hm
    rcases mem_iff.mp hm with he | ⟨_, p, hp, hd, hl⟩
    · omega
    · exact (h p hp hd).not_ge hl

/-- A previous step selected by p. For p = 2 the initial label counts too. -/
def recorded (k p x : ℕ) : Prop :=
  (p = 2 ∧ x = 2) ∨ ∃ i : ℕ, i < k ∧ selected i = p ∧ item (i + 2) = x

lemma recorded_le {k p x : ℕ} (h : recorded k p x) : x ≤ b k p := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, hi, hs, rfl⟩
  · exact le_trans (by simp [b_zero] : 2 ≤ b 0 2) (b_mono 2 (Nat.zero_le _))
  · exact (b_update hs).ge.trans (b_mono p hi)

/-- Number of external steps in the first k+2 terms. -/
noncomputable def outside : ℕ → ℕ
  | 0 => 0
  | k + 1 => outside k + if 13 < selected k then 1 else 0

lemma outside_succ (k : ℕ) :
    outside (k + 1) = outside k + if 13 < selected k then 1 else 0 := by rw [outside]

lemma outside_card (k : ℕ) :
    outside k = ((Finset.range k).filter fun i ↦ 13 < selected i).card := by
  induction k with
  | zero => simp [outside]
  | succ k ih =>
    rw [outside_succ, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : 13 < selected k
    · simp [h, Finset.card_insert_of_notMem]
    · simp [h]

/-- Every preceding external step produced an integer prime to 30030. -/
def rough (k : ℕ) : Prop :=
  ∀ i : ℕ, i < k → 13 < selected i → (item (i + 2)).Coprime 30030

lemma rough_zero : rough 0 := by
  intro i h
  omega

lemma rough_succ {k : ℕ} (h : rough k)
    (hn : 13 < selected k → (item (k + 2)).Coprime 30030) : rough (k + 1) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · exact h i hlt
  · exact hn

lemma next_eq_of_mem {k p v : ℕ} (h : selected k = p) (hv : b k p < v) (hd : p ∣ v)
    (hf : v ∉ terms k) (hc : ∀ x : ℕ, b k p < x → x < v → p ∣ x → x ∈ terms k) :
    item (k + 2) = v := by
  subst p
  refine le_antisymm (next_le (by omega) hd hf) (le_of_not_gt ?_)
  exact fun hl ↦ next_fresh k (hc _ (b_lt_next (selected_dvd k)) hl (selected_dvd k))

lemma next_eq_of_threshold {k p v : ℕ} (h : selected k = p) (hv : b k p < v) (hd : p ∣ v)
    (hf : ∀ q : ℕ, q.Prime → q ∣ v → b k q < v)
    (hc : ∀ x : ℕ, b k p < x → x < v → p ∣ x → x ∈ terms k) :
    item (k + 2) = v := by
  have hp : p.Prime := h ▸ selected_prime k
  have h1 : 1 < v := hp.one_lt.trans_le (Nat.le_of_dvd (by omega) hd)
  exact next_eq_of_mem h hv hd ((fresh_iff h1).mpr hf) hc

lemma next_eq_of_coprime {k p v D : ℕ} (h : selected k = p) (hv : b k p < v) (hd : p ∣ v)
    (hf : v.Coprime D)
    (hc : ∀ x : ℕ, b k p < x → x < v → p ∣ x → ¬x.Coprime D)
    (hhi : ∀ q : ℕ, q.Prime → q ∣ D → v ≤ b k q)
    (hlo : ∀ q : ℕ, q.Prime → ¬q ∣ D → b k q ≤ b k p) : item (k + 2) = v := by
  apply next_eq_of_threshold h hv hd
  · intro q hq hqv
    exact (hlo q hq (hq.coprime_iff_not_dvd.mp (hf.of_dvd_left hqv))).trans_lt hv
  · intro x h₁ h₂ hx
    obtain ⟨q, hq, hqx, hqD⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hc x h₁ h₂ hx)
    exact b_covers (by omega) hqx (h₂.le.trans (hhi q hq hqD))

/-- Availability after accounting for the coupled group of primes. -/
def available (k x : ℕ) : Prop :=
  (5 ∣ x → b k 5 < x) ∧ (7 ∣ x → b k 7 < x) ∧ (11 ∣ x → b k 11 < x)

lemma next_eq_of_coupled {k p v : ℕ} (h : selected k = p) (hv : b k p < v) (hd : p ∣ v)
    (hf : available k v)
    (hc : ∀ x : ℕ, b k p < x → x < v → p ∣ x → ¬available k x)
    (hlo : ∀ q : ℕ, q.Prime → q ≠ 5 → q ≠ 7 → q ≠ 11 → b k q ≤ b k p) :
    item (k + 2) = v := by
  apply next_eq_of_threshold h hv hd
  · intro q hq hqv
    by_cases h5 : q = 5
    · subst q
      exact hf.1 hqv
    by_cases h7 : q = 7
    · subst q
      exact hf.2.1 hqv
    by_cases h11 : q = 11
    · subst q
      exact hf.2.2 hqv
    exact (hlo q hq h5 h7 h11).trans_lt hv
  · intro x h₁ h₂ hx
    by_contra hn
    apply hc x h₁ h₂ hx
    exact ⟨fun h5 ↦ lt_of_not_ge fun hle ↦ hn (b_covers (by omega) h5 hle),
      fun h7 ↦ lt_of_not_ge fun hle ↦ hn (b_covers (by omega) h7 hle),
      fun h11 ↦ lt_of_not_ge fun hle ↦ hn (b_covers (by omega) h11 hle)⟩

lemma next_coprime_of_covered {k D : ℕ}
    (h : ∀ q : ℕ, q.Prime → q ∣ D → item (k + 2) ≤ b k q) :
    (item (k + 2)).Coprime D :=
  Nat.coprime_of_dvd fun q hq hd hqD ↦ (b_lt_next hd).not_ge (h q hq hqD)

end A361504Closure
namespace Replay

noncomputable def seek (f : ℕ → ℕ) (p x j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.rec (motive := fun _ => ℕ) (x+p*j)
      (fun _ _ => seek f p x (j+1) n) (f (x+p*j))

def legal (f : ℕ → ℕ) (p x y : ℕ) : Prop :=
  (∃ i : ℕ, 1 ≤ i ∧ i ≤ 10 ∧ y = x+p*i) ∧ f y = 0 ∧
    (∀ i : ℕ, 1 ≤ i → f (x+p*i) = 0 → y ≤ x+p*i)

lemma seek_good (f : ℕ → ℕ) (p x j n : ℕ)
    (h : ∃ i, j ≤ i ∧ i < j+n ∧ f (x+p*i) = 0) :
    (∃ i : ℕ, j ≤ i ∧ i < j+n ∧ seek f p x j n = x+p*i) ∧
     f (seek f p x j n) = 0 ∧
    (∀ i : ℕ, j ≤ i → f (x+p*i) = 0 → seek f p x j n ≤ x+p*i) := by
  induction n generalizing j with
  | zero => obtain ⟨i,h1,h2,_⟩ := h; omega
  | succ n ih =>
    rw [seek]
    cases he : f (x+p*j) with
    | zero =>
      exact ⟨⟨j, le_rfl, by omega, rfl⟩, he, fun _ hi _ => Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _⟩
    | succ k =>
      obtain ⟨i,h1,h2,hi⟩ := h
      have hij : j ≠ i := by rintro rfl; omega
      obtain ⟨⟨l,hl,hl',heq⟩,h0,hm⟩ := ih (j+1) ⟨i, by omega, by omega, hi⟩
      refine ⟨⟨l,by omega,by omega,heq⟩,h0,fun u hu hz => hm u ?_ hz⟩
      have : j ≠ u := by rintro rfl; omega
      omega

lemma seek_legal (f : ℕ → ℕ) (p x : ℕ) (h : ∃ i, 1 ≤ i ∧ i ≤ 10 ∧ f (x+p*i)=0) :
    legal f p x (seek f p x 1 10) := by
  obtain ⟨i,hi,hu,he⟩ := h
  obtain ⟨⟨l,hl,hl',eq⟩,h0,hm⟩ := seek_good f p x 1 10 ⟨i,hi,by omega,he⟩
  exact ⟨⟨l,hl,by omega,eq⟩,h0,hm⟩

def solo (m y : ℕ) := Nat.sub (Nat.gcd y m) 1
def duo (q r b c y : ℕ) := Nat.add (Nat.sub 1 (Nat.add (Nat.mod y q) (Nat.sub y b)))
       (Nat.sub 1 (Nat.add (Nat.mod y r) (Nat.sub y c)))

lemma wheel (p m x : ℕ) (hm : 0 < m)
    (h : ∀ u : Fin m, ∃ i : Fin 10, Nat.gcd (u.val + p*(i.val+1)) m = 1) :
    ∃ i, 1 ≤ i ∧ i ≤ 10 ∧ Nat.gcd (x+p*i) m=1 := by
  obtain ⟨i,hi⟩ := h ⟨x%m, Nat.mod_lt _ hm⟩
  refine ⟨i.val+1,by omega,by omega,?_⟩
  change Nat.gcd (x%m + p*(i.val+1)) m = 1 at hi
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod, Nat.mod_mod] at hi
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod]
  exact hi


lemma both (q r y b c : ℕ) (hq : 1 < q) (hr : 1 < r) (hy : y.gcd (q*r) = 1) :
    duo q r b c y = 0 := by
  have h1 : y % q ≠ 0 := by
    intro h
    have t := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (dvd_mul_right q r)
    rw [hy] at t
    exact (Nat.not_le_of_lt hq) (Nat.le_of_dvd (by decide) t)
  have h2 : y % r ≠ 0 := by
    intro h
    have t := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (dvd_mul_left r q)
    rw [hy] at t
    exact (Nat.not_le_of_lt hr) (Nat.le_of_dvd (by decide) t)
  unfold duo
  change 1 - (y % q + (y-b)) + (1 - (y % r + (y-c))) = 0
  omega

lemma translate {f g : ℕ → ℕ} {p x y z a : ℕ}
    (hf : legal f p x y) (hg : legal g p (x+a) z) (he : ∀ i, g (i+a) = f i) :
    z = y + a := by
  obtain ⟨⟨i,hi,_,rfl⟩,hfy,hm⟩ := hf
  obtain ⟨⟨j,hj,_,rfl⟩,hgz,hn⟩ := hg
  rw [Nat.add_right_comm,he] at hgz
  have h := hm j hj hgz
  have l := hn i hi (by rw [Nat.add_right_comm,he,hfy])
  omega

lemma modShift (x m a : ℕ) (h : m ∣ a) : (x+a)%m = x%m := by
  obtain ⟨t,rfl⟩ := h
  exact Nat.add_mul_mod_self_left _ _ _

lemma soloShift (m a : ℕ) (h : m ∣ a) (i : ℕ) : solo m (i+a) = solo m i := by
  obtain ⟨t,rfl⟩ := h
  unfold solo
  rw [Nat.gcd_add_mul_left_left]

lemma duoShift (q r b c a : ℕ) (hq : q ∣ a) (hr : r ∣ a) (i : ℕ) :
    duo q r (b+a) (c+a) (i+a) = duo q r b c i := by
  change 1 - ((i+a)%q + (i+a-(b+a))) + (1 - ((i+a)%r+(i+a-(c+a)))) =
    1 - (i%q + (i-b)) + (1 - (i%r+(i-c)))
  rw [modShift i q a hq,modShift i r a hr,Nat.add_sub_add_right,Nat.add_sub_add_right]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv3_legal (c : ℕ) : legal (solo 385) 3 c (adv3 c) := by
  change legal _ _ _ (seek (solo 385) 3 c 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 3 385 c (by decide) (by decide +kernel)
  exact ⟨i,a,b,by simp [solo,h]⟩
theorem adv3_shift (c t : ℕ) :
    adv3 (c + (277*30030)*t) = adv3 c + (277*30030)*t := by
  apply translate (adv3_legal c) (adv3_legal (c + (277*30030)*t))
  exact soloShift 385 _ (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv5_legal (d e f : ℕ) : legal (duo 7 11 e f) 5 d (adv5 d e f) := by
  change legal _ _ _ (seek (duo 7 11 e f) 5 d 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 5 77 d (by decide) (by decide +kernel)
  exact ⟨i,a,b,both 7 11 _ _ _ (by decide) (by decide) h⟩
theorem adv5_shift (d e f t : ℕ) :
    adv5 (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t) = adv5 d e f + (404*30030)*t := by
  apply translate (adv5_legal d e f) (adv5_legal (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t))
  exact duoShift 7 11 _ _ _ (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv7_legal (d e f : ℕ) : legal (duo 5 11 d f) 7 e (adv7 d e f) := by
  change legal _ _ _ (seek (duo 5 11 d f) 7 e 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 7 55 e (by decide) (by decide +kernel)
  exact ⟨i,a,b,both 5 11 _ _ _ (by decide) (by decide) h⟩
theorem adv7_shift (d e f t : ℕ) :
    adv7 (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t) = adv7 d e f + (404*30030)*t := by
  apply translate (adv7_legal d e f) (adv7_legal (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t))
  exact duoShift 5 11 _ _ _ (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv11_legal (d e f : ℕ) : legal (duo 5 7 d e) 11 f (adv11 d e f) := by
  change legal _ _ _ (seek (duo 5 7 d e) 11 f 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 11 35 f (by decide) (by decide +kernel)
  exact ⟨i,a,b,both 5 7 _ _ _ (by decide) (by decide) h⟩
theorem adv11_shift (d e f t : ℕ) :
    adv11 (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t) = adv11 d e f + (404*30030)*t := by
  apply translate (adv11_legal d e f) (adv11_legal (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t))
  exact duoShift 5 7 _ _ _ (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv13_legal (g : ℕ) : legal (solo 1155) 13 g (adv13 g) := by
  change legal _ _ _ (seek (solo 1155) 13 g 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 13 1155 g (by decide) (by decide +kernel)
  exact ⟨i,a,b,by simp [solo,h]⟩
theorem adv13_shift (g t : ℕ) :
    adv13 (g + (226*30030)*t) = adv13 g + (226*30030)*t := by
  apply translate (adv13_legal g) (adv13_legal (g + (226*30030)*t))
  exact soloShift 1155 _ (dvd_mul_of_dvd_left (by decide) _)

end Replay

namespace Replay
inductive Moves (t : ℕ) : R → R → Prop where
  | mk {a b a' b' c d e f g h i : ℕ}
      (ha : a ≡ a' [MOD 30030]) (hb : b ≡ b' [MOD 30030]) :
     Moves t (.st a b c d e f g h i)
       (.st a' b' (c+(277*30030)*t) (d+(404*30030)*t) (e+(404*30030)*t) (f+(404*30030)*t)
         (g+(226*30030)*t) (h+1077541*t) (i+43952*t))

lemma iteR (a b : R) (n : ℕ) :
    Nat.rec (motive := fun _ => R) a (fun _ _ => b) n = if n = 0 then a else b := by
  cases n <;> rfl

theorem step_eq (a b c d e f g h i : ℕ) :
    step (.st a b c d e f g h i) =
      if (a*b)%2 ≠ 0 then R.st b 2 c d e f g (h+1) i
      else if (a*b)%3 ≠ 0 then R.st b (adv3 c) (adv3 c) d e f g h i
      else if (a*b)%5 ≠ 0 then R.st b (adv5 d e f) c (adv5 d e f) e f g h i
      else if (a*b)%7 ≠ 0 then R.st b (adv7 d e f) c d (adv7 d e f) f g h i
      else if (a*b)%11 ≠ 0 then R.st b (adv11 d e f) c d e (adv11 d e f) g h i
      else if (a*b)%13 ≠ 0 then R.st b (adv13 g) c d e f (adv13 g) h i
      else R.st b 1 c d e f g h (i+1) := by
  simp only [step, iteR, Nat.mul_eq, Nat.add_eq, ne_eq, ite_not]
  rfl

lemma residue (x t m : ℕ) (h : 30030 ∣ m) : x ≡ x+m*t [MOD 30030] :=
  (modShift x _ _ (dvd_mul_of_dvd_left h t)).symm

theorem advance {s z : R} {t : ℕ} (hs : Moves t s z) : Moves t (step s) (step z) := by
  rcases hs with @⟨a,b,a',b',c,d,e,f,g,h,i,ha,hb⟩
  have hm (p : ℕ) (hp : p ∣ 30030) : a'*b'%p = a*b%p := ((ha.mul hb).of_dvd hp).symm
  rw [step_eq,step_eq,hm 2 (by decide),hm 3 (by decide),hm 5 (by decide),hm 7 (by decide),
    hm 11 (by decide),hm 13 (by decide)]
  split
  · rw [Nat.add_right_comm h (1077541*t) 1]; exact .mk hb (.refl _)
  split
  · rw [adv3_shift]; exact .mk hb (residue _ _ _ (by decide))
  split
  · rw [adv5_shift]; exact .mk hb (residue _ _ _ (by decide))
  split
  · rw [adv7_shift]; exact .mk hb (residue _ _ _ (by decide))
  split
  · rw [adv11_shift]; exact .mk hb (residue _ _ _ (by decide))
  split
  · rw [adv13_shift]; exact .mk hb (residue _ _ _ (by decide))
  · rw [Nat.add_right_comm i (43952*t) 1]; exact .mk hb (.refl _)

theorem many {t : ℕ} {s z : R} (hs : Moves t s z) (k : ℕ) :
    Moves t (step^[k] s) (step^[k] z) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact advance ih

lemma reflM (s : R) : Moves 0 s s := by
  cases s
  exact .mk (.refl _) (.refl _)

lemma compose {s y z : R} {t u : ℕ} (hs : Moves t s y) (hy : Moves u y z) :
    Moves (t+u) s z := by
  cases hs with
  | mk ha hb =>
    cases hy with
    | mk hc hd =>
      simp only [Nat.add_assoc, ← Nat.mul_add]
      exact .mk (ha.trans hc) (hb.trans hd)

noncomputable def seed := R.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827
theorem repeat_cycle (h : Moves 1 seed (step^[7636173] seed)) (t j : ℕ) :
    Moves t (step^[j] seed) (step^[j+7636173*t] seed) := by
  rw [Function.iterate_add_apply]
  apply many
  induction t with
  | zero => exact reflM _
  | succ t ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply]
    exact compose ih (many h (7636173*t))
end Replay
namespace Replay
def Safe (n : ℕ) : R → Prop
  | .st _ _ c d e f g h i =>
    1020*n < 1000*c ∧ 1000*c < 1200*n ∧ 1450*n < 1000*d ∧ 1000*d < 1620*n ∧
    1450*n < 1000*e ∧ 1000*e < 1620*n ∧ 1450*n < 1000*f ∧ 1000*f < 1620*n ∧
    800*n < 1000*g ∧ 1000*g < 980*n ∧ 192*721*n+5553000 < 1001000*h ∧
    1001000*h+1357000 < 192*770*n ∧ 10000*i < 59*n ∧ (n ≤ 50000 → 10000*i < 58*n)
end Replay
namespace Replay
theorem iter_run (k : ℕ) (s : R) : step^[2^k] s = run k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_two,Function.iterate_add_apply, ih,ih]
    rfl
theorem join {a b c : R} {m n l : ℕ}
    (h : step^[m] a = b) (g : step^[n] b = c) (e : l = n+m) : step^[l] a = c := by
  rw [e, Function.iterate_add_apply,h,g]
theorem bridge {a b : R} {k n : ℕ}
    (h : run k a = b) (e : n = 2^k) : step^[n] a = b := by
  rw [e,iter_run,h]
end Replay
namespace Replay
def rises : R → R → Prop
 | .st _ _ c d e f g h i, .st _ _ C D E F G H I =>
  c ≤ C ∧ d ≤ D ∧ e ≤ E ∧ f ≤ F ∧ g ≤ G ∧ h ≤ H ∧ i ≤ I

lemma rises_trans {a b c : R} (h : rises a b) (g : rises b c) : rises a c := by
  cases a; cases b; cases c
  simp only [rises] at *
  rcases h with ⟨_,_,_,_,_,_,_⟩
  rcases g with ⟨_,_,_,_,_,_,_⟩
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

lemma rise_of_good {p x y : ℕ} {f : ℕ → ℕ} (h : legal f p x y) : x ≤ y := by
  obtain ⟨i,_,_,rfl⟩ := h.1
  omega

lemma rise_step (s : R) : rises s (step s) := by
  cases s with
  | st a b c d e f g h i =>
    have h3 := rise_of_good (adv3_legal c)
    have h5 := rise_of_good (adv5_legal d e f)
    have h7 := rise_of_good (adv7_legal d e f)
    have h11 := rise_of_good (adv11_legal d e f)
    have h13 := rise_of_good (adv13_legal g)
    rw [step_eq]
    repeat' first | split | simp only [rises,le_refl, and_true,h3,h5,h7,h11,h13,Nat.le_succ]

lemma rise_many (s : R) (m : ℕ) : rises s (step^[m] s) := by
  induction m with
  | zero => cases s; simp [rises]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact rises_trans ih (rise_step _)

def guard (n m : ℕ) : R → R → Bool
  | .st _ _ c d e f g h _, .st _ _ C D E F G H I =>
    decide (1020*m < 1000*c ∧ 1000*C < 1200*n ∧ 1450*m < 1000*d ∧ 1000*D < 1620*n ∧
      1450*m < 1000*e ∧ 1000*E < 1620*n ∧ 1450*m < 1000*f ∧ 1000*F < 1620*n ∧
      800*m < 1000*g ∧ 1000*G < 980*n ∧ 192*721*m+5553000 < 1001000*h ∧
      1001000*H+1357000 < 192*770*n ∧ 10000*I < 59*n ∧ (n ≤ 50000 → 10000*I < 58*n))

set_option maxHeartbeats 1000000 in
lemma guard_safe {s u z : R} {n i m : ℕ}
    (lo : n ≤ i) (hi : i ≤ m) (hs : rises s u) (hz : rises u z) (hg : guard n m s z = true) :
    Safe i u := by
  cases s; cases u; cases z
  simp only [guard,decide_eq_true_eq,rises,Safe] at *
  rcases hs with ⟨_,_,_,_,_,_,_⟩
  rcases hz with ⟨_,_,_,_,_,_,_⟩
  rcases hg with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hl⟩
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,fun hh => ?_⟩
  have := hl (by omega)
  omega

structure Span (n m : ℕ) (s z : R) : Prop where
  le : n ≤ m
  eq : step^[m-n] s = z
  safe : ∀ i, n ≤ i → i ≤ m → Safe i (step^[i-n] s)

lemma leaf (n m : ℕ) {k : ℕ} {s z : R}
    (h : run k s = z) (e : n + 2^k = m) (hg : guard n m s z = true) : Span n m s z := by
  have he : step^[m-n] s = z := by rw [show m-n=2^k by rw [← e, Nat.add_sub_cancel_left],iter_run,h]
  refine ⟨e ▸ Nat.le_add_right n (2^k),he,fun i hi hj => guard_safe hi hj (rise_many s _) ?_ hg⟩
  rw [← he,show m-n = m-i+(i-n) by omega, Function.iterate_add_apply]
  exact rise_many _ _

lemma glue {n m l : ℕ} {s z y : R} (a : Span n m s z) (b : Span m l z y) : Span n l s y := by
  have h := a.le
  have k := b.le
  refine ⟨by omega,?_,fun i hi hj => ?_⟩
  · rw [show l-n = l-m+(m-n) by omega,Function.iterate_add_apply,a.eq,b.eq]
  · by_cases hm : i ≤ m
    · exact a.safe i hi hm
    · rw [show i-n = i-m+(m-n) by omega,Function.iterate_add_apply,a.eq]
      exact b.safe i (by omega) hj

set_option maxHeartbeats 1000000 in
lemma safe_move {n t : ℕ} {s z : R} (hs : Safe n s) (hm : Moves t s z) :
    Safe (n+7636173*t) z := by
  cases hm
  simp only [Safe] at *
  rcases hs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hl⟩
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,fun hh => ?_⟩
  have := hl (by omega)
  omega
end Replay
namespace Replay
open A361504Closure
open ReversePrefix

noncomputable def initial := R.st 3523 6385 4332 6385 6384 6347 3523 567 17
end Replay
namespace A361504Closure

open ReversePrefix

structure Bands (k : ℕ) : Prop where
  base : 3998 ≤ k
  two : 721 * (k + 2) < 1000 * b k 2 ∧ 1000 * b k 2 < 770 * (k + 2)
  thirteen : 800 * (k + 2) < 1000 * b k 13 ∧ 1000 * b k 13 < 980 * (k + 2)
  three : 1020 * (k + 2) < 1000 * b k 3 ∧ 1000 * b k 3 < 1200 * (k + 2)
  five : 1450 * (k + 2) < 1000 * b k 5 ∧ 1000 * b k 5 < 1620 * (k + 2)
  seven : 1450 * (k + 2) < 1000 * b k 7 ∧ 1000 * b k 7 < 1620 * (k + 2)
  eleven : 1450 * (k + 2) < 1000 * b k 11 ∧ 1000 * b k 11 < 1620 * (k + 2)
  large : ∀ q : ℕ, q.Prime → 13 < q → 1000 * b k q ≤ 720 * (k + 2)

lemma internal_cases {q : ℕ} (hq : q.Prime) (hs : q ≤ 13) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  interval_cases q <;> first | decide | exact absurd hq (by decide)

lemma prime_factor_W {q : ℕ} (hq : q.Prime) (hd : q ∣ 30030) : q ≤ 13 := by
  rw [show 30030 = 2 * (3 * (5 * (7 * (11 * 13)))) by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h <;>
    exact (Nat.le_of_dvd (by decide) h).trans (by decide)

lemma Bands.minimum {k : ℕ} (H : Bands k) {q : ℕ} (hq : q.Prime) (hs : q ≤ 13) :
    b k 2 ≤ b k q := by
  rcases H with ⟨_, _, _, _, _, _, _, _⟩
  rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma Bands.raised {k : ℕ} (H : Bands k) {q : ℕ} (hq : q.Prime)
    (hs : 13 < q) : b k q ≤ b k 2 := by
  have := H.large q hq hs
  have := H.two
  omega

lemma Bands.step_large {k : ℕ} (H : Bands k) (hu : 1000 * item (k + 2) ≤ 720 * (k + 3)) :
    (item (k + 2)).Coprime 30030 := by
  apply next_coprime_of_covered
  intro q hq hd
  have ht := H.two
  have hb := H.base
  exact le_trans (by omega : item (k + 2) ≤ b k 2) (H.minimum hq (prime_factor_W hq hd))

lemma above_as_offset {k p x : ℕ} (hx : b k p < x) (hd : p ∣ x) :
    ∃ i : ℕ, 1 ≤ i ∧ x = b k p + p * i := by
  obtain ⟨i, hi⟩ := Nat.dvd_sub hd (b_dvd k p)
  have he : x = b k p + p * i := by rw [← hi, Nat.add_sub_of_le hx.le]
  refine ⟨i, ?_, he⟩
  by_contra! hz
  rw [show i = 0 by omega, mul_zero, add_zero] at he
  omega

lemma legal_data {k p v : ℕ} {f : ℕ → ℕ} (hp : p.Prime)
    (ha : Replay.legal f p (b k p) v) :
    b k p < v ∧ p ∣ v ∧ v ≤ b k p + p * 10 ∧
      ∀ x : ℕ, b k p < x → x < v → p ∣ x → f x ≠ 0 := by
  obtain ⟨⟨i, hi, hi', hi''⟩, _, hm⟩ := ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Nat.mul_pos hp.pos hi
    omega
  · rw [hi'']
    exact Nat.dvd_add (b_dvd k p) (Nat.dvd_mul_right _ _)
  · rw [hi'']
    exact Nat.add_le_add_left (Nat.mul_le_mul_left p hi') _
  · intro x hx hlt hd hf
    obtain ⟨j, hj, rfl⟩ := above_as_offset hx hd
    exact hlt.not_ge (hm j hj hf)

lemma solo_zero {m x : ℕ} (hm : 0 < m) : Replay.solo m x = 0 ↔ x.Coprime m := by
  change x.gcd m - 1 = 0 ↔ x.gcd m = 1
  have : 0 < x.gcd m := by rw [Nat.gcd_comm]; exact Nat.gcd_pos_of_pos_left _ hm
  omega

lemma step_solo {k p v D : ℕ} (h : selected k = p) (hD : 0 < D)
    (ha : Replay.legal (Replay.solo D) p (b k p) v)
    (hhi : ∀ q : ℕ, q.Prime → q ∣ D → b k p + p * 10 ≤ b k q)
    (hlo : ∀ q : ℕ, q.Prime → ¬q ∣ D → b k q ≤ b k p) : item (k + 2) = v := by
  have hp : p.Prime := h ▸ selected_prime k
  obtain ⟨hv, hd, hle, hc⟩ := legal_data hp ha
  apply next_eq_of_coprime h hv hd ((solo_zero hD).mp ha.2.1)
  · exact fun x h1 h2 h3 h4 ↦ hc x h1 h2 h3 ((solo_zero hD).mpr h4)
  · exact fun q hq hqD ↦ hle.trans (hhi q hq hqD)
  · exact hlo

lemma duo_zero (q r u v x : ℕ) :
    Replay.duo q r u v x = 0 ↔ (q ∣ x → u < x) ∧ (r ∣ x → v < x) := by
  change 1 - (x % q + (x - u)) + (1 - (x % r + (x - v))) = 0 ↔ _
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  omega

lemma step_duo {k p q r v : ℕ} (h : selected k = p)
    (ha : Replay.legal (Replay.duo q r (b k q) (b k r)) p (b k p) v)
    (hlo : ∀ t : ℕ, t.Prime → t ≠ q → t ≠ r → b k t ≤ b k p) : item (k + 2) = v := by
  have hp : p.Prime := h ▸ selected_prime k
  obtain ⟨hv, hd, _, hc⟩ := legal_data hp ha
  obtain ⟨hq, hr⟩ := (duo_zero _ _ _ _ _).mp ha.2.1
  apply next_eq_of_threshold h hv hd
  · intro t ht htv
    by_cases he : t = q
    · subst t
      exact hq htv
    by_cases he' : t = r
    · subst t
      exact hr htv
    exact (hlo t ht he he').trans_lt hv
  · intro x h1 h2 h3
    by_contra hn
    apply hc x h1 h2 h3
    exact (duo_zero ..).mpr
      ⟨fun hq' ↦ lt_of_not_ge fun hle ↦ hn (b_covers (by omega) hq' hle),
        fun hr' ↦ lt_of_not_ge fun hle ↦ hn (b_covers (by omega) hr' hle)⟩

lemma Bands.step3 {k : ℕ} (H : Bands k) (h : selected k = 3) :
    item (k + 2) = Replay.adv3 (b k 3) := by
  apply step_solo h (by decide : 0 < 385) (Replay.adv3_legal _)
  · intro q hq hd
    have hs := prime_factor_W hq (hd.trans (by decide))
    rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hd (by decide) | omega
  · intro q hq hn
    by_cases hs : q ≤ 13
    · rcases H with ⟨_, _, _, _, _, _, _, _⟩
      rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd (by decide) hn | omega
    · exact (H.raised hq (by omega)).trans (H.minimum (by decide) (by decide))

lemma Bands.step13 {k : ℕ} (H : Bands k) (h : selected k = 13) :
    item (k + 2) = Replay.adv13 (b k 13) := by
  apply step_solo h (by decide : 0 < 1155) (Replay.adv13_legal _)
  · intro q hq hd
    have hs := prime_factor_W hq (hd.trans (by decide))
    rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hd (by decide) | omega
  · intro q hq hn
    by_cases hs : q ≤ 13
    · rcases H with ⟨_, _, _, _, _, _, _, _⟩
      rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd (by decide) hn | omega
    · exact (H.raised hq (by omega)).trans (H.minimum (by decide) (by decide))

lemma Bands.step5 {k : ℕ} (H : Bands k) (h : selected k = 5) :
    item (k + 2) = Replay.adv5 (b k 5) (b k 7) (b k 11) := by
  apply step_duo h (Replay.adv5_legal _ _ _)
  intro q hq h₁ h₂
  by_cases hs : q ≤ 13
  · rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · exact (H.raised hq (by omega)).trans (H.minimum (by decide) (by decide))

lemma Bands.step7 {k : ℕ} (H : Bands k) (h : selected k = 7) :
    item (k + 2) = Replay.adv7 (b k 5) (b k 7) (b k 11) := by
  apply step_duo h (Replay.adv7_legal _ _ _)
  intro q hq h₁ h₂
  by_cases hs : q ≤ 13
  · rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · exact (H.raised hq (by omega)).trans (H.minimum (by decide) (by decide))

lemma Bands.step11 {k : ℕ} (H : Bands k) (h : selected k = 11) :
    item (k + 2) = Replay.adv11 (b k 5) (b k 7) (b k 11) := by
  apply step_duo h (Replay.adv11_legal _ _ _)
  intro q hq h₁ h₂
  by_cases hs : q ≤ 13
  · rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · exact (H.raised hq (by omega)).trans (H.minimum (by decide) (by decide))

end A361504Closure

namespace A361504Closure

lemma gcd_W_two {x : ℕ} : x.gcd 30030 = 2 ↔ 2 ∣ x ∧ x.Coprime 15015 := by
  constructor
  · intro he
    refine ⟨he ▸ Nat.gcd_dvd_left x 30030, ?_⟩
    have h : x.gcd 15015 ∣ x.gcd 30030 :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (by decide))
    rw [he] at h
    apply Nat.eq_one_of_dvd_one
    exact Nat.dvd_gcd h (Nat.gcd_dvd_right x 15015)
  · rintro ⟨⟨y, rfl⟩, hc⟩
    have hy : y.Coprime 15015 := hc.of_dvd_left (dvd_mul_left _ _)
    rw [show 30030 = 2 * 15015 by decide, Nat.gcd_mul_left, hy.gcd_eq_one, mul_one]

def test_prime (q : Fin 3) : ℕ := if q = 0 then 7 else if q = 1 then 11 else 13

lemma distinct_offsets : ∀ i j : Fin 4, ∀ q : Fin 3,
    test_prime q ∣ (30 * i.val - 30 * j.val) →
    test_prime q ∣ (30 * j.val - 30 * i.val) → i = j := by decide

lemma near_two (x : ℕ) : ∃ y : ℕ, x < y ∧ y ≤ x + 120 ∧ 2 ∣ y ∧ y.Coprime 15015 := by
  let z := 30 * ((x + 28) / 30) + 2
  have hz : x < z ∧ z ≤ x + 30 ∧ z % 30 = 2 := by unfold z; omega
  by_contra hn
  have blocked (i : ℕ) (hi : i ≤ 3) :
      7 ∣ z + 30 * i ∨ 11 ∣ z + 30 * i ∨ 13 ∣ z + 30 * i := by
    by_contra! hh
    apply hn
    refine ⟨z + 30 * i, by omega, by omega, by omega, ?_⟩
    apply Nat.coprime_of_dvd
    intro q hq hd hd'
    have hs := prime_factor_W hq (hd'.trans (by decide))
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hd' (by decide) | omega
  have step (i : Fin 4) : ∃ q : Fin 3, test_prime q ∣ z + 30 * i.val := by
    rcases blocked i.val (by omega) with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  choose f hf using step
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hi := hf i
  have hj := hf j
  rw [← he] at hj
  apply hne
  apply distinct_offsets i j (f i)
  · simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hi hj
  · simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hj hi

lemma Bands.two_le_candidate {k x : ℕ} (H : Bands k) (h : selected k = 2)
    (hx : b k 2 < x) (hxg : x.gcd 30030 = 2) : item (k + 2) ≤ x := by
  obtain ⟨hd, hc⟩ := gcd_W_two.mp hxg
  have h1 : 1 < x := Nat.le_of_dvd (by omega) hd
  apply next_le (by omega) (h.symm ▸ hd)
  apply (fresh_iff h1).mpr
  intro q hq hdq
  by_cases hs : q ≤ 13
  · have hn := hq.coprime_iff_not_dvd.mp (hc.of_dvd_left hdq)
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hx | exact absurd (by decide) hn
  · exact (H.raised hq (by omega)).trans_lt hx

lemma Bands.step2 {k : ℕ} (H : Bands k) (h : selected k = 2) :
    b k 2 < item (k + 2) ∧ 2 ∣ item (k + 2) ∧ (item (k + 2)).gcd 30030 = 2 ∧
    ∀ x : ℕ, b k 2 < x → x.gcd 30030 = 2 → item (k + 2) ≤ x := by
  have hd := selected_dvd k
  rw [h] at hd
  refine ⟨b_lt_next hd, hd, gcd_W_two.mpr ⟨hd, ?_⟩, fun x ↦ H.two_le_candidate h⟩
  obtain ⟨y, hy, hl, he⟩ := near_two (b k 2)
  have hle := H.two_le_candidate h hy (gcd_W_two.mpr he)
  apply next_coprime_of_covered
  intro q hq hqd
  have hs := prime_factor_W hq (hqd.trans (by decide))
  rcases H with ⟨_, _, _, _, _, _, _, _⟩
  rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd hqd (by decide) | omega

end A361504Closure

namespace A361504Prefix

open ReversePrefix A361504Closure

structure State where
  x : ℕ
  y : ℕ
  u : ℕ
  c2 : ℕ
  c3 : ℕ
  c5 : ℕ
  c7 : ℕ
  c11 : ℕ
  c13 : ℕ
  c17 : ℕ
  c19 : ℕ
  ext : ℕ
  two : ℕ
  ok : Bool
  deriving DecidableEq

def init : State := ⟨1, 2, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, true⟩

def get (s : State) (p : ℕ) : ℕ :=
  if p = 2 then s.c2 else if p = 3 then s.c3 else if p = 5 then s.c5 else
  if p = 7 then s.c7 else if p = 11 then s.c11 else if p = 13 then s.c13 else
  if p = 17 then s.c17 else if p = 19 then s.c19 else 0

def choose (n : ℕ) : ℕ :=
  if n % 2 ≠ 0 then 2 else if n % 3 ≠ 0 then 3 else if n % 5 ≠ 0 then 5 else
  if n % 7 ≠ 0 then 7 else if n % 11 ≠ 0 then 11 else if n % 13 ≠ 0 then 13 else
  if n % 17 ≠ 0 then 17 else if n % 19 ≠ 0 then 19 else 0

def seek (u p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, z => if u.testBit (z+p) then seek u p n (z+p) else z+p

def put (s : State) (p v : ℕ) : State :=
  ⟨s.y, v, s.u ||| 2 ^ v,
    if p = 2 then v else s.c2, if p = 3 then v else s.c3,
    if p = 5 then v else s.c5, if p = 7 then v else s.c7,
    if p = 11 then v else s.c11, if p = 13 then v else s.c13,
    if p = 17 then v else s.c17, if p = 19 then v else s.c19,
    s.ext + (if 13 < p then 1 else 0), s.two + (if p = 2 then 1 else 0),
    s.ok && decide (p ≠ 0) && decide (v ≠ 0) && decide (p ≤ 13 ∨ Nat.gcd v 30030 = 1)⟩

def step (s : State) : State :=
  let p := choose (s.x*s.y)
  put s p (seek s.u p 16 (get s p))

def run : ℕ → State → State
  | 0, s => s
  | n+1, s => run n (step s)

section

set_option maxHeartbeats 500000 in
lemma small_prime {q : ℕ} (hq : q.Prime) (h : q ≤ 19) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 := by
  interval_cases q <;> norm_num at *

set_option maxHeartbeats 500000 in
lemma choose_correct (k : ℕ) (hn : choose (item k * item (k+1)) ≠ 0) :
    selected k = choose (item k * item (k+1)) ∧ selected k ≤ 19 := by
  let m := item k * item (k+1)
  change choose m ≠ 0 at hn
  change selected k = choose m ∧ _
  unfold choose at hn ⊢
  by_cases h2 : m % 2 ≠ 0
  · rw [if_pos h2]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h2 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h2 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h2] at hn ⊢
  push Not at h2
  by_cases h3 : m % 3 ≠ 0
  · rw [if_pos h3]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h3 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h3 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h3] at hn ⊢
  push Not at h3
  by_cases h5 : m % 5 ≠ 0
  · rw [if_pos h5]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h5 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h5 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h5] at hn ⊢
  push Not at h5
  by_cases h7 : m % 7 ≠ 0
  · rw [if_pos h7]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h7 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h7 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h7] at hn ⊢
  push Not at h7
  by_cases h11 : m % 11 ≠ 0
  · rw [if_pos h11]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h11 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h11 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h11] at hn ⊢
  push Not at h11
  by_cases h13 : m % 13 ≠ 0
  · rw [if_pos h13]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h13 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h13 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h13] at hn ⊢
  push Not at h13
  by_cases h17 : m % 17 ≠ 0
  · rw [if_pos h17]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h17 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h17 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h17] at hn ⊢
  push Not at h17
  by_cases h19 : m % 19 ≠ 0
  · rw [if_pos h19]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h19 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h19 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h19] at hn ⊢
  push Not at h19
  exact (hn rfl).elim

set_option maxHeartbeats 500000 in
lemma get_put (s : State) {p v : ℕ} (hp : p.Prime) (hl : p ≤ 19) (q : ℕ) :
    get (put s p v) q = if q = p then v else get s q := by
  by_cases h2 : q = 2
  · subst q
    simp [get, put, eq_comm]
  by_cases h3 : q = 3
  · subst q
    simp [get, put, eq_comm]
  by_cases h5 : q = 5
  · subst q
    simp [get, put, eq_comm]
  by_cases h7 : q = 7
  · subst q
    simp [get, put, eq_comm]
  by_cases h11 : q = 11
  · subst q
    simp [get, put, eq_comm]
  by_cases h13 : q = 13
  · subst q
    simp [get, put, eq_comm]
  by_cases h17 : q = 17
  · subst q
    simp [get, put, eq_comm]
  by_cases h19 : q = 19
  · subst q
    simp [get, put, eq_comm]
  have hne : q ≠ p := by
    have hh := small_prime hp hl
    omega
  simp [get, hne,h2, h3, h5, h7, h11, h13, h17, h19]

set_option maxHeartbeats 500000 in
lemma seek_correct (u p : ℕ) (hp : 0 < p) (n z : ℕ) (hz : p ∣ z)
    (hn : seek u p n z ≠ 0) :
    z < seek u p n z ∧ p ∣ seek u p n z ∧ u.testBit (seek u p n z) = false ∧
      ∀ x, z < x → x < seek u p n z → p ∣ x → u.testBit x = true := by
  induction n generalizing z with
  | zero => simp [seek] at hn
  | succ n ih =>
    rw [seek] at hn ⊢
    have hnext : p ∣ z + p := dvd_add hz (dvd_refl _)
    have hfirst (x : ℕ) (hx : z < x) (hd : p ∣ x) : z+p ≤ x := by
      have := Nat.le_of_dvd (show 0 < x-z by omega) (Nat.dvd_sub hd hz)
      omega
    split_ifs at hn ⊢
    · next h =>
        obtain ⟨hlt, hd, hf, hr⟩ := ih _ hnext hn
        refine ⟨by omega, hd, hf, ?_⟩
        intro x hx hx' hdiv
        rcases (hfirst x hx hdiv).eq_or_lt with rfl|hgt
        · exact h
        · exact hr _ hgt hx' hdiv
    · next h =>
        refine ⟨by omega, hnext, by simpa using h, ?_⟩
        exact fun x hx hx' hd ↦ (hx'.not_ge (hfirst x hx hd)).elim

def Rep (k : ℕ) (s : State) : Prop :=
  item k = s.x ∧ item (k+1) = s.y ∧ (∀ p, b k p = get s p) ∧
  (∀ v, s.u.testBit v = true ↔ v ∈ terms k) ∧ outside k = s.ext ∧ rough k

def Sound (k : ℕ) (s : State) : Prop := s.ok = true → Rep k s

set_option maxHeartbeats 500000 in
lemma base : Sound 0 init := by
  intro _
  refine ⟨rfl, rfl, ?_, ?_, rfl, rough_zero⟩
  · intro p
    rw [b_zero]
    simp [get, init]
  · intro v
    change (6 : ℕ).testBit v = true ↔ v ∈ terms 0
    rw [show (6 : ℕ) = 2^1 ||| 2^2 by decide, Nat.testBit_or,
      Nat.testBit_two_pow, Nat.testBit_two_pow, terms]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil]
    tauto

set_option maxHeartbeats 500000 in
lemma sound_step {k : ℕ} {s : State} (hs : Sound k s) : Sound (k+1) (step s) := by
  let p := choose (s.x*s.y)
  let v := seek s.u p 16 (get s p)
  change Sound (k+1) (put s p v)
  intro h
  change (s.ok && decide (p ≠ 0) && decide (v ≠ 0) &&
    decide (p ≤ 13 ∨ Nat.gcd v 30030 = 1)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hok, hp⟩, hv⟩, hc⟩ := h
  obtain ⟨hx, hy, hb, hu, ho, hr⟩ := hs hok
  have ⟨he, hl⟩ : selected k = p ∧ selected k ≤ 19 := by
    have hh := choose_correct k (by rw [hx, hy]; exact hp)
    rw [hx,hy] at hh
    exact hh
  have hprime : p.Prime := he ▸ selected_prime k
  obtain ⟨hlt, hd, hf, hcov⟩ := seek_correct s.u p hprime.pos 16 (get s p)
    (by rw [← hb]; exact b_dvd k p) hv
  have hvv : item (k+2) = v := by
    apply next_eq_of_mem he
    · rwa [hb]
    · exact hd
    · intro hm
      exact Bool.false_ne_true (hf.symm.trans ((hu _).mpr hm))
    · intro x h1 h2 h3
      rw [hb] at h1
      exact (hu _).mp (hcov x h1 h2 h3)
  refine ⟨hy, hvv, ?_, ?_, ?_, rough_succ hr ?_⟩
  · intro q
    rw [get_put s hprime (by omega), b_succ, he, hvv, hb]
  · intro z
    change (s.u ||| 2^v).testBit z = true ↔ z ∈ terms (k+1)
    rw [Nat.testBit_or, Nat.testBit_two_pow, terms]
    change _ ↔ z ∈ item (k+2) :: terms k
    simp only [Bool.or_eq_true, decide_eq_true_eq, hu, hvv, List.mem_cons]
    tauto
  · rw [outside_succ, he, ho]
    rfl
  · intro hgt
    rw [hvv]
    exact hc.resolve_left (by omega)

set_option maxHeartbeats 500000 in
lemma sound_run (n k : ℕ) (s : State) (h : Sound k s) : Sound (k+n) (run n s) := by
  induction n generalizing k s with
  | zero => exact h
  | succ n ih =>
    rw [run, show k + (n + 1) = k+1+n by omega]
    exact ih _ _ (sound_step h)
def s130 : State := ⟨210, 220, 0x100629586a5185230c4a94b66badd35dadf77d77d7df75df5f75fffe, 86, 138, 205, 210, 220, 117, 0, 0, 0, 18, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run130 : run 128 init = s130 := by decide +kernel
def s258 : State := ⟨413, 282, 0x24e1994214cc392942b18625885232c4e59a4f3cb66d6cd35ba7bb596fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f75fffe, 184, 282, 410, 413, 407, 208, 0, 0, 0, 38, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run258 : run 128 s130 = s258 := by decide +kernel
def s386 : State := ⟨426, 609, 0x6250852b0d4a30a4618952168c71284391a62508d230c6e96ede59b4b34de792dd2fda6b7c976bacdf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 284, 426, 610, 609, 583, 338, 17, 0, 1, 58, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run386 : run 128 s258 = s386 := by decide +kernel
def s514 : State := ⟨814, 558, 0x408542949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a34b669add25facf3696793ef259adb74d6e97eded9b4b36de7d7dd7fdf7f7dd77ffddf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 362, 558, 810, 826, 814, 442, 17, 0, 1, 74, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run514 : run 128 s386 = s514 := by decide +kernel
def s642 : State := ⟨458, 696, 0x1422d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b11a4f7c9e696cf35fa4bb5966d2cd2f9f4b34b669afd25facf36d67b3ef25dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffddf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 458, 696, 1025, 1036, 1034, 533, 17, 0, 1, 91, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run642 : run 128 s514 = s642 := by decide +kernel
def s770 : State := ⟨1232, 831, 0x10942148c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11ad659f4bb49e7b2cd2d9e7b76976b2cdb59a6f7d9e696cf35fa4bb59e6d6cd2f9f4b3cb77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffddf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 548, 831, 1240, 1232, 1199, 754, 17, 0, 1, 109, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run770 : run 128 s642 = s770 := by decide +kernel
def s898 : State := ⟨1440, 1449, 0x205085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a569add65dacb36b66d3cf259a7b34d6e93ed659f4fb4be7b2cdad9e7b76976b2cdb59a6f7d9e696cf75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffddf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 646, 963, 1440, 1449, 1430, 806, 17, 0, 1, 128, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run898 : run 128 s770 = s898 := by decide +kernel
def s1026 : State := ⟨1640, 1661, 0x281421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac63c96696cdb5ba4bb5d66d2dd279e4b3cb769add65dacbb6b66d3cf359afb34d6e93fd659f4fb4be7b2cdad9e7b76976f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffddf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 722, 1101, 1640, 1659, 1661, 923, 17, 0, 1, 143, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1026 : run 128 s898 = s1026 := by decide +kernel
def s1154 : State := ⟨1242, 1860, 0x205885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e46d9b4b349e79acd2dba6f74977b2eda59acf3c96696cdb5ba4bb5d66d2dd279e4b3cb76dadf65dacbb6b66d3cf359afb34d6e93fd65df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 818, 1242, 1860, 1869, 1859, 962, 289, 0, 2, 161, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1154 : run 128 s1026 = s1154 := by decide +kernel
def s1282 : State := ⟨2070, 2072, 0x152168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461add35dacb769e693cf25da5b35d6e92ed6d9b4b349e79acd2dba6f74977b2eda59acf3c96696cdf5ba4bb5d6ed2dd279e5b3cb76dadf65dacbb6f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 914, 1377, 2070, 2072, 2068, 1066, 289, 0, 2, 178, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1282 : run 128 s1154 = s1282 := by decide +kernel
def s1410 : State := ⟨1524, 2268, 0x5230c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a673c96e97cd35be4bb5966f2cd279e5b36b669add35dacb769e693cf25da5b35d6e92ed6d9b4b349e79acd2dba6f76977b2eda5dacf3c9669ecdf5ba4bb5d6fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1024, 1524, 2270, 2268, 2255, 1157, 323, 0, 3, 199, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1410 : run 128 s1282 = s1410 := by decide +kernel
def s1538 : State := ⟨2470, 1656, 0x4312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b4639b4b3c9f792cd6d9a6b74b76f2cda59a6f3c96e97cd35be4bb5966f2cd279e5b36b669add35dacb769e693cf25da5b35d6eb2ed6d9b4b749e79bcd2dba6f76977b2edf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1126, 1656, 2470, 2464, 2453, 1261, 391, 0, 4, 219, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1538 : run 128 s1410 = s1538 := by decide +kernel
def s1666 : State := ⟨2681, 1226, 0x20c4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718fd25dacb3696697cfa59a5b34d6e92fd679b4b3c9f792cd6d9a6b74b76f2cda59a6f3c96e97cd35be4bb5966f2cd279e5b36b669add35dbcb7e9e693ef25da5b35d6eb2ed6d9b4f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1226, 1794, 2675, 2681, 2662, 1352, 391, 0, 4, 238, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1666 : run 128 s1538 = s1666 := by decide +kernel
def s1794 : State := ⟨2877, 2827, 0x12842918625085a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1d96696cd3dbb4bb5966dacd27be4f34b679afd25dacb3696697cfa59a5b34d6e92fd679b4b3c9f792cd6d9a6b74b76f2cda59a6f3c96e97cd35be4bb5966f2cd27be5b36be69edd35dbcb7e9e7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1324, 1938, 2880, 2877, 2827, 1417, 493, 0, 5, 258, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1794 : run 128 s1666 = s1794 := by decide +kernel
def s1922 : State := ⟨3065, 3066, 0x61894a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4659b5b369e792cd3d9a6b749f6b2cfa5da4f3d96696cd3dbb4bb5966dacd27be4f34b679afd25dacb3696697cfa59a5b34d6e92fd679b4b3c9f792cd6d9a6b74b76f2cda59e6f3c97e97cd35be6bb5966f3dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1436, 2082, 3065, 3066, 3047, 1534, 629, 0, 7, 279, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1922 : run 128 s1794 = s1922 := by decide +kernel
def s2050 : State := ⟨3270, 3269, 0x625085230c4a10a46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a465add25daeb3696e93cf259e5bb4d6eb2ed659b5b369e792cd3d9a6b749f6b2cfa5da4f3d96696cd3dbb4bb5966dacd27be4f34b679afd25dacb36966d7cfa59a5bb4d6e92fd779bcb3c9f792dd6d9a6f74b76f2cda5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1538, 2217, 3270, 3269, 3201, 1742, 629, 0, 7, 298, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2050 : run 128 s1922 = s2050 := by decide +kernel
def s2178 : State := ⟨2358, 3475, 0x8942148c312942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a461cd6696dd37ba4bbd976d2cd679e4b34b66dadd25daeb3696e93cf259e5bb4d6eb2ed659b5b369e792cd3d9a6b749f6b2cfa5da4f3d96696cd3dfb4bb5966dacd67be4f34b6f9afd27dadb36966d7cfa59a5bb4d6e92fd779bcb3c9f7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1622, 2358, 3475, 3479, 3432, 1898, 629, 0, 7, 314, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2178 : run 128 s2050 = s2178 := by decide +kernel
def s2306 : State := ⟨3680, 3689, 0x205085230d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561ab4f349e792ed2d9aeb74976b6cda59a4f3cd6696dd37ba4bbd976d2cd679e4b34b66dadd25daeb3696e93cf259e5bb4d6eb2ed659b5b369e792cd3d9a6b749f6b2cfa5da4f3f96796cd3dfb4bb5966dacd67be4f34b6f9afd27dadb36966d7cfa5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1718, 2493, 3680, 3689, 3652, 1937, 697, 0, 8, 332, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2306 : run 128 s2178 = s2306 := by decide +kernel
def s2434 : State := ⟨3875, 3899, 0x8102849c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618df25dacb3796693cf2d9b5b34d6e9aed65bb4f349e792ed2d9aeb74976b6cda59a4f3cd6696dd37ba4bbd976d2cd679e4b34b66dadd25daeb3696e93cf259e5bb4d6eb2ed659b5b36de7b2cd3d9a6b749f6b3cfadda4f3f96796cd3dfb4bb5966dacd67be4f34b6f9ffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1798, 2634, 3875, 3899, 3883, 2054, 697, 0, 8, 347, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2434 : run 128 s2306 = s2434 := by decide +kernel
def s2562 : State := ⟨2778, 4085, 0x400c091230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e469c966b6cd35ba5bb7966d2cd379e4b74be69adf25dacb3796693cf2d9b5b34d6e9aed65bb4f349e792ed2d9aeb74976b6cda59a4f3cd6696dd37ba4bbd976d2cd679e4b34b66dadd25daeb369ee97cf259f5bbcd6eb2ed659b5b36de7b2cd3d9a6b749f6b3cfadda4f3f96796cd3dfb4bf5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1882, 2778, 4085, 4102, 4114, 2171, 697, 0, 8, 363, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2562 : run 128 s2434 = s2562 := by decide +kernel
def s2690 : State := ⟨2922, 4290, 0x4312852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a4659b4b34be7d2cd2d9a6b7497eb3cda59e4fbc966b6cd35ba5bb7966d2cd379e4b74be69adf25dacb3796693cf2d9b5b34d6e9aed65bb4f349e792ed2d9aeb74976b6cda59a4f3cf6696ddb7be4bbd976d2cd679e6b35b66dadd25faeb369ee97cf259f5bbcd6eb2ed659b5b36de7b2cd3d9a6b75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1996, 2922, 4290, 4284, 4268, 2353, 697, 0, 8, 384, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2690 : run 128 s2562 = s2690 := by decide +kernel
def s2818 : State := ⟨4494, 4490, 0x45a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c95a5dacb36d6693df279a5b3cd7e92ed659b4b34be7d2cd2d9a6b7497eb3cda59e4fbc966b6cd35ba5bb7966d2cd379e4b74be69adf25dacb3796693cf2d9b5b34d6e9aed65bb4f349e792ed3d9aeb74976b6dda59a4f3cf6696ddb7be4bbd976d2cd679e6b35b66dadd25faeb369ee97cf259f5bbcd6ef7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2102, 3048, 4490, 4494, 4488, 2444, 731, 0, 9, 405, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2818 : run 128 s2690 = s2818 := by decide +kernel
def s2946 : State := ⟨4711, 2192, 0x91028469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421ccd35ba4fb5967d2ed279ecb34b669edda5dacb36d6693df279a5b3cd7e92ed659b4b34be7d2cd2d9a6b7497eb3cda59e4fbc966b6cd35ba5bb7966d2cd379e4b74be69adf25dacb3796693cf2d9b5b34d6e9aef65bb4fb49e792ed3d9aeb74976b6dda59a4f3cf6696ddb7be4bbd976d2cd679e6b35b66dadd25fbff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2192, 3174, 4695, 4711, 4708, 2509, 901, 0, 11, 423, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2946 : run 128 s2818 = s2946 := by decide +kernel
def s3074 : State := ⟨4910, 4914, 0x44e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42549e792cf2dda6b75976b2cdad9b4f3c9669ecd35ba4fb5967d2ed279ecb34b669edda5dacb36d6693df279a5b3cd7e92ed659b4b34be7d2cd2d9a6b7497eb3cda59e4fbc966b6cd35ba5bb7966d2cd379e4b74be69adf25dacb3796e93cf2f9b5b34d6edaef65bb4fb49e792ed3d9aeb74976b6dda59a4f3cf6696ddb7be4bbd976d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2278, 3312, 4910, 4914, 4906, 2587, 901, 0, 11, 440, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3074 : run 128 s2946 = s3074 := by decide +kernel
def s3202 : State := ⟨5115, 2384, 0x84391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e199421decbb6966b3cf259a5b36d6e92ed759b4b749e792cf2dda6b75976b2cdad9b4f3c9669ecd35ba4fb5967d2ed279ecb34b669edda5dacb36d6693df279a5b3cd7e92ed659b4b34be7d2cd2d9a6b7497eb3cda59e4fbc966b6cd3dba5bb7967d2cd37de4b74be69adf65dacb3796e93cf2f9b5b34d6edaef65bb4fb49e792ed3d9aeb74976b6ddb5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2384, 3459, 5115, 5103, 5104, 2743, 901, 0, 11, 459, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3202 : run 128 s3074 = s3202 := by decide +kernel
def s3330 : State := ⟨5302, 5310, 0x10246589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a461895296cd75ba4bb5b66d2cd279e6b34b6e9bdd25decbb6966b3cf259a5b36d6e92ed759b4b749e792cf2dda6b75976b2cdad9b4f3c9669ecd35ba4fb5967d2ed279ecb34b669edda5dacb36d6693df279a5b3cdfe96ed659b4b3cbe7d2ed2d9a6b74d7eb3cda59e4ffc966b7cd3dba5bb7967d2cd37de4b74be69adf65dacb3796e93cf2f9b5b34d6edaef65bb4fb49e797fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2458, 3603, 5310, 5320, 5302, 2951, 1003, 0, 12, 474, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3330 : run 128 s3202 = s3330 := by decide +kernel
def s3458 : State := ⟨5522, 3741, 0x40c18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd279e6b34b6e9bdd25decbb6966b3cf259a5b36d6e92ed759b4b749e792cf2dda6b75976b2cdad9b4f3c9669ecd35ba4fb5967d2ed279ecb34b769edda5daeb37d6693df27ba5b3cdfe96ed659b4b3cbe7d2ed2d9a6b74d7eb3cda59e4ffc966b7cd3dba5bb7967d2cd37de4b74be69adf65dacb3796e93cf2f9b5b35d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2536, 3741, 5515, 5530, 5522, 3068, 1037, 0, 13, 489, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3458 : run 128 s3330 = s3458 := by decide +kernel
def s3586 : State := ⟨5730, 5740, 0x1024618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d429dbcb369669bcf25ba5f34d6f92ed659bcb349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd279e6b34b6e9bdd25decbb6966b3cf259a5b36d6e92ed759b4b749e792cf2dda6b75976b2cdad9b4f3c9669edd35ba4fb5b67d2eda79ecb34b769edda5daeb37d6693df27ba5b3cdfe96ed659b4b3cbe7d2ed2d9a6b74d7eb3cda59e4ffc966b7cd3dba5bb7967d2cd37de4b74be69adf65dfdf77d7fd7df7fdf5f75d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f7ffffe, 2614, 3879, 5730, 5740, 5720, 3172, 1037, 19, 14, 506, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3586 : run 128 s3458 = s3586 := by decide +kernel
def s3714 : State := ⟨5930, 5943, 0x810625085231c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a94616cd35ba4bf59e6d2cf27de4b35b669add2ddbcb369669bcf25ba5f34d6f92ed659bcb349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd279e6b34b6e9bdd25decbb6966b3cf259a5b36d6e92ed759b4b749e792cf2dda6bf5976b2cdbd9bcf3c9669edd35ba4fb5b67d2eda79ecb34b769edda5daeb37d6693df27ba5b3cdfe96ed659b4b3cbe7d2ed2d9a6b74d7eb3cda59e4ffc966b7cd3dbb5ff7d77d7dd77df5f75ff7dfdf75dfdf77d7fd7df7fdf5f75d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f7ffffe, 2732, 4017, 5930, 5943, 5896, 3263, 1037, 19, 14, 526, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3714 : run 128 s3586 = s3714 := by decide +kernel
def s3842 : State := ⟨6127, 2836, 0x94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962149ef93cd2d9e6bf4976b2cda59a5f3e96696cd35ba4bf59e6d2cf27de4b35b669add2ddbcb369669bcf25ba5f34d6f92ed659bcb349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd279e6b34b6e9bdd25decbb6966b3cf659a5b36d6e92ed779b5b749e7d2cf2dda6bf5976b2cdbd9bcf3c9669edd35ba4fb5b67d2eda79ecb34b769edda5daeb37d6693df27ba5b3cdfe96ed659b4b3cbe7d2ed2d9a6b75d7ff7ddf5df5ffdd77f7dd7dff5ff7d77d7dd77df5f75ff7dfdf75dfdf77d7fd7df7fdf5f75d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77fffdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f7ffffe, 2836, 4152, 6135, 6132, 6127, 3406, 1139, 19, 15, 545, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3842 : run 128 s3714 = s3842 := by decide +kernel
def s3970 : State := ⟨6292, 4302, 0x85230c4a10b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e46989427dacb3e97693cf659a5b34f6ed2ed659b6b349ef93cd2d9e6bf4976b2cda59a5f3e96696cd35ba4bf59e6d2cf27de4b35b669add2ddbcb369669bcf25ba5f34d6f92ed659bcb349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd279e6b36b6f9bdd25decbb6966bbcf659a5b36d6e92ed779b5b749e7d2cf2dda6bf5976b2cdbd9bcf3c9669edd35ba4fb5b67d2eda79ecb34b769edda5daeb37d6693df27ba5b3cdfe96ed65df5f7dff7d7fd7ddf7f75d7ff7ddf5df5ffdd77f7dd7dff5ff7d77d7dd77df5f75ff7dfdf75dfdf77d7fd7df7fdf5f75d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7fdf5f75dffdfdd7dff7f77d77fffdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f7ffffe, 2918, 4302, 6330, 6335, 6292, 3497, 1241, 19, 17, 563, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3970 : run 128 s3842 = s3970 := by decide +kernel
def s4000 : State := ⟨3523, 6385, 0x3128429186a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10f669add27dacb3e97693cf659a5b34f6ed2ed659b6b349ef93cd2d9e6bf4976b2cda59a5f3e96696cd35ba4bf59e6d2cf27de4b35b669add2ddbcb369669bcf25ba5f34d6f92ed659bcb349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd2f9e6b36b6f9bdd25decbb6966bbcf659a5b36d6e92ed779b5b749e7d2cf2dda6bf5976b2cdbd9bcf3c9669edd35ba4fb5b67d2eda79ecb34b769edda5daeb37d6693df27ba5b3cdfed7fd75df5f7dff7d7fd7ddf7f75d7ff7ddf5df5ffdd77f7dd7dff5ff7d77d7dd77df5f75ff7dfdf75dfdf77d7fd7df7fdf5f75d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7fdf5f75dffdfdd7dff7f77d77fffdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f7ffffe, 2942, 4332, 6385, 6384, 6347, 3523, 1241, 19, 17, 567, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run4000 : run 30 s3970 = s4000 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prefixRep : Rep 3998 s4000 := by
  have h130 := sound_run 128 0 init base
  rw [run130] at h130
  have h258 := sound_run 128 128 s130 h130
  rw [run258] at h258
  have h386 := sound_run 128 256 s258 h258
  rw [run386] at h386
  have h514 := sound_run 128 384 s386 h386
  rw [run514] at h514
  have h642 := sound_run 128 512 s514 h514
  rw [run642] at h642
  have h770 := sound_run 128 640 s642 h642
  rw [run770] at h770
  have h898 := sound_run 128 768 s770 h770
  rw [run898] at h898
  have h1026 := sound_run 128 896 s898 h898
  rw [run1026] at h1026
  have h1154 := sound_run 128 1024 s1026 h1026
  rw [run1154] at h1154
  have h1282 := sound_run 128 1152 s1154 h1154
  rw [run1282] at h1282
  have h1410 := sound_run 128 1280 s1282 h1282
  rw [run1410] at h1410
  have h1538 := sound_run 128 1408 s1410 h1410
  rw [run1538] at h1538
  have h1666 := sound_run 128 1536 s1538 h1538
  rw [run1666] at h1666
  have h1794 := sound_run 128 1664 s1666 h1666
  rw [run1794] at h1794
  have h1922 := sound_run 128 1792 s1794 h1794
  rw [run1922] at h1922
  have h2050 := sound_run 128 1920 s1922 h1922
  rw [run2050] at h2050
  have h2178 := sound_run 128 2048 s2050 h2050
  rw [run2178] at h2178
  have h2306 := sound_run 128 2176 s2178 h2178
  rw [run2306] at h2306
  have h2434 := sound_run 128 2304 s2306 h2306
  rw [run2434] at h2434
  have h2562 := sound_run 128 2432 s2434 h2434
  rw [run2562] at h2562
  have h2690 := sound_run 128 2560 s2562 h2562
  rw [run2690] at h2690
  have h2818 := sound_run 128 2688 s2690 h2690
  rw [run2818] at h2818
  have h2946 := sound_run 128 2816 s2818 h2818
  rw [run2946] at h2946
  have h3074 := sound_run 128 2944 s2946 h2946
  rw [run3074] at h3074
  have h3202 := sound_run 128 3072 s3074 h3074
  rw [run3202] at h3202
  have h3330 := sound_run 128 3200 s3202 h3202
  rw [run3330] at h3330
  have h3458 := sound_run 128 3328 s3330 h3330
  rw [run3458] at h3458
  have h3586 := sound_run 128 3456 s3458 h3458
  rw [run3586] at h3586
  have h3714 := sound_run 128 3584 s3586 h3586
  rw [run3714] at h3714
  have h3842 := sound_run 128 3712 s3714 h3714
  rw [run3842] at h3842
  have h3970 := sound_run 128 3840 s3842 h3842
  rw [run3970] at h3970
  have h4000 := sound_run 30 3968 s3970 h3970
  rw [run4000] at h4000
  exact h4000 rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem initial :
    item 3998 = 3523 ∧ item 3999 = 6385 ∧
    b 3998 2 = 2942 ∧ b 3998 3 = 4332 ∧ b 3998 5 = 6385 ∧
    b 3998 7 = 6384 ∧ b 3998 11 = 6347 ∧ b 3998 13 = 3523 ∧
    b 3998 17 = 1241 ∧ b 3998 19 = 19 ∧
    (∀ p : ℕ, 19 < p → b 3998 p = 0) ∧ outside 3998 = 17 ∧ rough 3998 := by
  obtain ⟨hx, hy, hb, _, ho, hr⟩ := prefixRep
  refine ⟨hx, hy, hb 2, hb 3, hb 5, hb 7, hb 11, hb 13, hb 17, hb 19, ?_, ho, hr⟩
  intro p hp
  rw [hb]
  unfold get
  split_ifs <;> first | rfl | omega

end

end A361504Prefix

namespace A361504Two

open A361504Closure

/-- Number of positive even labels through z having no odd prime factor below 17. -/
def R (z : ℕ) : ℕ :=
  ((Finset.range (z+1)).filter fun i ↦ Nat.gcd i 30030 = 2).card

lemma R_zero : R 0 = 0 := by
  simp [R]

lemma R_succ (z : ℕ) :
    R (z+1) = R z + if Nat.gcd (z+1) 30030 = 2 then 1 else 0 := by
  unfold R
  rw [Finset.range_add_one, Finset.filter_insert]
  split <;> simp_all

def Bound (z r : ℕ) : Prop :=
  192*z ≤ 1001*r + 3359 ∧ 1001*r ≤ 192*z + 3551

structure Check where
  n : ℕ
  r : ℕ
  good : Bool
  deriving DecidableEq

def step (s : Check) : Check :=
  let n := s.n + 1
  let r := s.r + if Nat.gcd n 30030 = 2 then 1 else 0
  ⟨n, r, s.good && decide (192*n ≤ 1001*r+3359) && decide (1001*r ≤ 192*n+3551)⟩

def run : ℕ → Check → Check
  | 0, s => s
  | n+1, s => run n (step s)

def Valid (s : Check) : Prop :=
  s.good = true → R s.n = s.r ∧ ∀ z ≤ s.n, Bound z (R z)

lemma zero_valid : Valid ⟨0, 0, true⟩ := by
  intro _
  refine ⟨R_zero, ?_⟩
  intro z hz
  change z ≤ 0 at hz
  rw [show z = 0 by omega, R_zero]
  exact ⟨by decide, by decide⟩

lemma step_valid {s : Check} (h : Valid s) : Valid (step s) := by
  intro hg
  simp only [step, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨he, hall⟩ := h hg.1.1
  have ht : R (s.n+1) = (step s).r := by rw [R_succ, he]; rfl
  refine ⟨ht, ?_⟩
  intro z hz
  change z ≤ s.n+1 at hz
  rcases Nat.lt_or_eq_of_le hz with hlt|rfl
  · exact hall z (by omega)
  · rw [ht]
    exact ⟨hg.1.2, hg.2⟩

lemma run_valid {s : Check} (h : Valid s) (n : ℕ) : Valid (run n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih (step_valid h)

lemma check {s t : Check} (h : Valid s) (n : ℕ) (he : run n s = t) : Valid t :=
  he ▸ run_valid h n

section

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk192 : Valid ⟨192, 37, true⟩ := check zero_valid 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk384 : Valid ⟨384, 75, true⟩ := check chk192 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk576 : Valid ⟨576, 112, true⟩ := check chk384 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk768 : Valid ⟨768, 149, true⟩ := check chk576 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk960 : Valid ⟨960, 185, true⟩ := check chk768 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk1152 : Valid ⟨1152, 221, true⟩ := check chk960 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk1344 : Valid ⟨1344, 259, true⟩ := check chk1152 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk1536 : Valid ⟨1536, 295, true⟩ := check chk1344 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk1728 : Valid ⟨1728, 332, true⟩ := check chk1536 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk1920 : Valid ⟨1920, 367, true⟩ := check chk1728 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2112 : Valid ⟨2112, 405, true⟩ := check chk1920 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2304 : Valid ⟨2304, 441, true⟩ := check chk2112 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2496 : Valid ⟨2496, 479, true⟩ := check chk2304 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2688 : Valid ⟨2688, 516, true⟩ := check chk2496 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2880 : Valid ⟨2880, 553, true⟩ := check chk2688 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2942 : Valid ⟨2942, 565, true⟩ := check chk2880 62 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk3134 : Valid ⟨3134, 602, true⟩ := check chk2942 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk3326 : Valid ⟨3326, 638, true⟩ := check chk3134 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk3518 : Valid ⟨3518, 676, true⟩ := check chk3326 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk3710 : Valid ⟨3710, 711, true⟩ := check chk3518 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk3902 : Valid ⟨3902, 748, true⟩ := check chk3710 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk4094 : Valid ⟨4094, 785, true⟩ := check chk3902 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk4286 : Valid ⟨4286, 821, true⟩ := check chk4094 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk4478 : Valid ⟨4478, 858, true⟩ := check chk4286 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk4670 : Valid ⟨4670, 893, true⟩ := check chk4478 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk4862 : Valid ⟨4862, 932, true⟩ := check chk4670 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk5054 : Valid ⟨5054, 968, true⟩ := check chk4862 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk5246 : Valid ⟨5246, 1007, true⟩ := check chk5054 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk5438 : Valid ⟨5438, 1044, true⟩ := check chk5246 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk5630 : Valid ⟨5630, 1080, true⟩ := check chk5438 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk5822 : Valid ⟨5822, 1118, true⟩ := check chk5630 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6014 : Valid ⟨6014, 1154, true⟩ := check chk5822 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6206 : Valid ⟨6206, 1190, true⟩ := check chk6014 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6398 : Valid ⟨6398, 1228, true⟩ := check chk6206 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6590 : Valid ⟨6590, 1263, true⟩ := check chk6398 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6782 : Valid ⟨6782, 1301, true⟩ := check chk6590 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6974 : Valid ⟨6974, 1337, true⟩ := check chk6782 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk7166 : Valid ⟨7166, 1375, true⟩ := check chk6974 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk7358 : Valid ⟨7358, 1411, true⟩ := check chk7166 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk7550 : Valid ⟨7550, 1448, true⟩ := check chk7358 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk7742 : Valid ⟨7742, 1486, true⟩ := check chk7550 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk7934 : Valid ⟨7934, 1521, true⟩ := check chk7742 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk8126 : Valid ⟨8126, 1559, true⟩ := check chk7934 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk8318 : Valid ⟨8318, 1595, true⟩ := check chk8126 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk8510 : Valid ⟨8510, 1632, true⟩ := check chk8318 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk8702 : Valid ⟨8702, 1669, true⟩ := check chk8510 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk8894 : Valid ⟨8894, 1705, true⟩ := check chk8702 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk9086 : Valid ⟨9086, 1741, true⟩ := check chk8894 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk9278 : Valid ⟨9278, 1780, true⟩ := check chk9086 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk9470 : Valid ⟨9470, 1816, true⟩ := check chk9278 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk9662 : Valid ⟨9662, 1854, true⟩ := check chk9470 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk9854 : Valid ⟨9854, 1891, true⟩ := check chk9662 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk10046 : Valid ⟨10046, 1928, true⟩ := check chk9854 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk10238 : Valid ⟨10238, 1964, true⟩ := check chk10046 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk10430 : Valid ⟨10430, 1999, true⟩ := check chk10238 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk10622 : Valid ⟨10622, 2037, true⟩ := check chk10430 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk10814 : Valid ⟨10814, 2075, true⟩ := check chk10622 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11006 : Valid ⟨11006, 2111, true⟩ := check chk10814 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11198 : Valid ⟨11198, 2148, true⟩ := check chk11006 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11390 : Valid ⟨11390, 2184, true⟩ := check chk11198 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11582 : Valid ⟨11582, 2221, true⟩ := check chk11390 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11774 : Valid ⟨11774, 2259, true⟩ := check chk11582 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11966 : Valid ⟨11966, 2296, true⟩ := check chk11774 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk12158 : Valid ⟨12158, 2332, true⟩ := check chk11966 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk12350 : Valid ⟨12350, 2370, true⟩ := check chk12158 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk12542 : Valid ⟨12542, 2406, true⟩ := check chk12350 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk12734 : Valid ⟨12734, 2443, true⟩ := check chk12542 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk12926 : Valid ⟨12926, 2478, true⟩ := check chk12734 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk13118 : Valid ⟨13118, 2516, true⟩ := check chk12926 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk13310 : Valid ⟨13310, 2553, true⟩ := check chk13118 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk13502 : Valid ⟨13502, 2591, true⟩ := check chk13310 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk13694 : Valid ⟨13694, 2627, true⟩ := check chk13502 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk13886 : Valid ⟨13886, 2664, true⟩ := check chk13694 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk14078 : Valid ⟨14078, 2703, true⟩ := check chk13886 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk14270 : Valid ⟨14270, 2737, true⟩ := check chk14078 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk14462 : Valid ⟨14462, 2775, true⟩ := check chk14270 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk14654 : Valid ⟨14654, 2811, true⟩ := check chk14462 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk14846 : Valid ⟨14846, 2846, true⟩ := check chk14654 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15038 : Valid ⟨15038, 2884, true⟩ := check chk14846 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15230 : Valid ⟨15230, 2922, true⟩ := check chk15038 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15422 : Valid ⟨15422, 2958, true⟩ := check chk15230 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15614 : Valid ⟨15614, 2994, true⟩ := check chk15422 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15806 : Valid ⟨15806, 3030, true⟩ := check chk15614 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15998 : Valid ⟨15998, 3067, true⟩ := check chk15806 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk16190 : Valid ⟨16190, 3104, true⟩ := check chk15998 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk16382 : Valid ⟨16382, 3142, true⟩ := check chk16190 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk16574 : Valid ⟨16574, 3179, true⟩ := check chk16382 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk16766 : Valid ⟨16766, 3217, true⟩ := check chk16574 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk16958 : Valid ⟨16958, 3254, true⟩ := check chk16766 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk17150 : Valid ⟨17150, 3289, true⟩ := check chk16958 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk17342 : Valid ⟨17342, 3325, true⟩ := check chk17150 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk17534 : Valid ⟨17534, 3362, true⟩ := check chk17342 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk17726 : Valid ⟨17726, 3401, true⟩ := check chk17534 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk17918 : Valid ⟨17918, 3437, true⟩ := check chk17726 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk18110 : Valid ⟨18110, 3473, true⟩ := check chk17918 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk18302 : Valid ⟨18302, 3510, true⟩ := check chk18110 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk18494 : Valid ⟨18494, 3548, true⟩ := check chk18302 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk18686 : Valid ⟨18686, 3584, true⟩ := check chk18494 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk18878 : Valid ⟨18878, 3622, true⟩ := check chk18686 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk19070 : Valid ⟨19070, 3658, true⟩ := check chk18878 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk19262 : Valid ⟨19262, 3696, true⟩ := check chk19070 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk19454 : Valid ⟨19454, 3732, true⟩ := check chk19262 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk19646 : Valid ⟨19646, 3768, true⟩ := check chk19454 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk19838 : Valid ⟨19838, 3807, true⟩ := check chk19646 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20030 : Valid ⟨20030, 3842, true⟩ := check chk19838 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20222 : Valid ⟨20222, 3878, true⟩ := check chk20030 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20414 : Valid ⟨20414, 3916, true⟩ := check chk20222 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20606 : Valid ⟨20606, 3954, true⟩ := check chk20414 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20798 : Valid ⟨20798, 3990, true⟩ := check chk20606 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20990 : Valid ⟨20990, 4026, true⟩ := check chk20798 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk21182 : Valid ⟨21182, 4064, true⟩ := check chk20990 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk21374 : Valid ⟨21374, 4101, true⟩ := check chk21182 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk21566 : Valid ⟨21566, 4137, true⟩ := check chk21374 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk21758 : Valid ⟨21758, 4175, true⟩ := check chk21566 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk21950 : Valid ⟨21950, 4210, true⟩ := check chk21758 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk22142 : Valid ⟨22142, 4249, true⟩ := check chk21950 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk22334 : Valid ⟨22334, 4284, true⟩ := check chk22142 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk22526 : Valid ⟨22526, 4320, true⟩ := check chk22334 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk22718 : Valid ⟨22718, 4359, true⟩ := check chk22526 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk22910 : Valid ⟨22910, 4394, true⟩ := check chk22718 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk23102 : Valid ⟨23102, 4431, true⟩ := check chk22910 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk23294 : Valid ⟨23294, 4469, true⟩ := check chk23102 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk23486 : Valid ⟨23486, 4506, true⟩ := check chk23294 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk23678 : Valid ⟨23678, 4543, true⟩ := check chk23486 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk23870 : Valid ⟨23870, 4579, true⟩ := check chk23678 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk24062 : Valid ⟨24062, 4616, true⟩ := check chk23870 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk24254 : Valid ⟨24254, 4652, true⟩ := check chk24062 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk24446 : Valid ⟨24446, 4690, true⟩ := check chk24254 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk24638 : Valid ⟨24638, 4726, true⟩ := check chk24446 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk24830 : Valid ⟨24830, 4763, true⟩ := check chk24638 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25022 : Valid ⟨25022, 4799, true⟩ := check chk24830 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25214 : Valid ⟨25214, 4837, true⟩ := check chk25022 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25406 : Valid ⟨25406, 4873, true⟩ := check chk25214 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25598 : Valid ⟨25598, 4912, true⟩ := check chk25406 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25790 : Valid ⟨25790, 4947, true⟩ := check chk25598 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25982 : Valid ⟨25982, 4985, true⟩ := check chk25790 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk26174 : Valid ⟨26174, 5021, true⟩ := check chk25982 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk26366 : Valid ⟨26366, 5057, true⟩ := check chk26174 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk26558 : Valid ⟨26558, 5094, true⟩ := check chk26366 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk26750 : Valid ⟨26750, 5131, true⟩ := check chk26558 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk26942 : Valid ⟨26942, 5168, true⟩ := check chk26750 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk27134 : Valid ⟨27134, 5205, true⟩ := check chk26942 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk27326 : Valid ⟨27326, 5241, true⟩ := check chk27134 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk27518 : Valid ⟨27518, 5279, true⟩ := check chk27326 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk27710 : Valid ⟨27710, 5315, true⟩ := check chk27518 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk27902 : Valid ⟨27902, 5352, true⟩ := check chk27710 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk28094 : Valid ⟨28094, 5390, true⟩ := check chk27902 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk28286 : Valid ⟨28286, 5427, true⟩ := check chk28094 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk28478 : Valid ⟨28478, 5462, true⟩ := check chk28286 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk28670 : Valid ⟨28670, 5498, true⟩ := check chk28478 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk28862 : Valid ⟨28862, 5537, true⟩ := check chk28670 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk29054 : Valid ⟨29054, 5573, true⟩ := check chk28862 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk29246 : Valid ⟨29246, 5607, true⟩ := check chk29054 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk29438 : Valid ⟨29438, 5645, true⟩ := check chk29246 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk29630 : Valid ⟨29630, 5681, true⟩ := check chk29438 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk29822 : Valid ⟨29822, 5720, true⟩ := check chk29630 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk30014 : Valid ⟨30014, 5757, true⟩ := check chk29822 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk30030 : Valid ⟨30030, 5760, true⟩ := check chk30014 16 (by decide +kernel)

end

lemma R_initial : R 2942 = 565 := (chk2942 rfl).1

lemma R_period (z : ℕ) : R (z+30030) = R z + 5760 := by
  induction z with
  | zero => rw [zero_add, R_zero, zero_add]; exact (chk30030 rfl).1
  | succ z ih =>
    rw [Nat.succ_add, R_succ, ih, R_succ, Nat.add_right_comm z 30030 1,
      Nat.gcd_add_self_left]
    omega

lemma R_bounds (z : ℕ) :
    192*z ≤ 1001*R z + 3359 ∧ 1001*R z ≤ 192*z + 3551 := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases hl : z ≤ 30030
    · exact (chk30030 rfl).2 z hl
    · have hi := ih (z-30030) (by omega)
      have he := R_period (z-30030)
      rw [Nat.sub_add_cancel (by omega)] at he
      omega

lemma R_jump {z v : ℕ} (hlt : z < v) (hc : Nat.gcd v 30030 = 2)
    (hm : ∀ x : ℕ, z < x → Nat.gcd x 30030 = 2 → v ≤ x) :
    R v = R z + 1 := by
  have hsame (x : ℕ) (h₁ : z ≤ x) (h₂ : x < v) : R x = R z := by
    induction x, h₁ using Nat.le_induction with
    | base => rfl
    | succ x hx ih =>
      rw [R_succ, if_neg (show Nat.gcd (x+1) 30030 ≠ 2 from
        fun h ↦ h₂.not_ge (hm _ (by omega) h)), add_zero]
      exact ih (by omega)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v ≠ 0 by omega)
  rw [R_succ, if_pos hc, hsame w (by omega) (by omega)]

lemma R_same {k : ℕ} (h : selected k ≠ 2) : R (b (k+1) 2) = R (b k 2) := by
  rw [b_stays (Ne.symm h)]

lemma R_band {k h l : ℕ} (he : R (b k 2) + 2 = h)
    (hl : 192*l*(k+2) + 3551000 < 1001000*(h-2))
    (hu : 1001000*(h-2) + 3359000 < 192*770*(k+2)) :
    l*(k+2) < 1000*b k 2 ∧ 1000*b k 2 < 770*(k+2) := by
  have ht := R_bounds (b k 2)
  rw [mul_assoc] at hl
  omega

lemma R_ratio {k h l : ℕ} (he : R (b k 2) + 2 = h)
    (hl : 192*l*(k+2) + 5553000 < 1001000*h)
    (hu : 1001000*h + 1357000 < 192*770*(k+2)) :
    l*(k+2) < 1000*b k 2 ∧ 1000*b k 2 < 770*(k+2) := by
  exact R_band he (by omega) (by omega)

end A361504Two

namespace A361504Two

open A361504Closure

lemma R_step {k : ℕ} (H : Bands k) (h : selected k = 2) :
    R (b (k+1) 2) = R (b k 2) + 1 := by
  obtain ⟨hlt, _, hc, hm⟩ := H.step2 h
  rw [b_update h]
  exact R_jump hlt hc hm

end A361504Two

namespace Replay
open A361504Closure

inductive Fits (k : ℕ) : R → Prop where
  | mk {a z c d e f g h i : ℕ}
      (ha : (item k).gcd 30030 = a.gcd 30030)
      (hz : (item (k + 1)).gcd 30030 = z.gcd 30030)
      (hc : b k 3 = c) (hd : b k 5 = d) (he : b k 7 = e)
      (hf : b k 11 = f) (hg : b k 13 = g)
      (hh : A361504Two.R (b k 2) + 2 = h)
      (hi : outside k = i) (hr : rough k)
      (hl : ∀ q : ℕ, q.Prime → 13 < q → 1000 * b k q ≤ 720 * (k + 2)) :
      Fits k (.st a z c d e f g h i)

lemma fits_initial : Fits 3998 initial := by
  obtain ⟨hx, hy, h2, h3, h5, h7, h11, h13, h17, h19, hother, ho, hr⟩ :=
    A361504Prefix.initial
  refine .mk (congrArg (fun x : ℕ ↦ x.gcd 30030) hx) (congrArg (fun x : ℕ ↦ x.gcd 30030) hy)
    h3 h5 h7 h11 h13 ?_ ho hr ?_
  · rw [h2, A361504Two.R_initial]
  · intro q hq hq13
    by_cases hgt : 19 < q
    · rw [hother q hgt]
      decide
    · have he : q = 17 ∨ q = 19 := by
        have hu : q ≤ 19 := by omega
        interval_cases q <;> first | decide | exact absurd hq (by decide)
      rcases he with rfl | rfl
      · rw [h17]
        decide
      · rw [h19]
        decide

lemma Fits.bands {k : ℕ} {s : R} (h : Fits k s) (hk : 3998 ≤ k) (hs : Safe (k + 2) s) :
    Bands k ∧ rough k ∧ 10000 * outside k < 59 * (k + 2) ∧
      (k + 2 ≤ 50000 → 10000 * outside k < 58 * (k + 2)) := by
  cases h with
  | mk ha hz hc hd he hf hg hh hi hr hl =>
    rw [Safe, ← hc, ← hd, ← he, ← hf, ← hg, ← hi] at hs
    obtain ⟨c₁, c₂, d₁, d₂, e₁, e₂, f₁, f₂, g₁, g₂, h₁, h₂, i₁, i₂⟩ := hs
    exact ⟨⟨hk, A361504Two.R_ratio hh h₁ h₂, ⟨g₁, g₂⟩, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩,
      ⟨e₁, e₂⟩, ⟨f₁, f₂⟩, hl⟩, hr, i₁, i₂⟩

lemma gcd_divisor_test {x y q : ℕ} (h : x.gcd 30030 = y.gcd 30030) (hd : q ∣ 30030) :
    q ∣ y ↔ q ∣ x := by
  constructor
  · intro hy
    have hg := Nat.dvd_gcd hy hd
    rw [← h] at hg
    exact hg.trans (Nat.gcd_dvd_left _ _)
  · intro hx
    have hg := Nat.dvd_gcd hx hd
    rw [h] at hg
    exact hg.trans (Nat.gcd_dvd_left _ _)

lemma matched_test {k a z q : ℕ} (ha : (item k).gcd 30030 = a.gcd 30030)
    (hz : (item (k + 1)).gcd 30030 = z.gcd 30030) (hq : q.Prime) (hd : q ∣ 30030) :
    (a * z) % q ≠ 0 ↔ ¬q ∣ item k * item (k + 1) := by
  rw [ne_eq, ← Nat.dvd_iff_mod_eq_zero, hq.dvd_mul, hq.dvd_mul,
    gcd_divisor_test ha hd, gcd_divisor_test hz hd]

set_option maxHeartbeats 1200000 in
lemma Fits.succ {k : ℕ} {s : R} (h : Fits k s) (H : Bands k)
    (hbig : 13 < selected k → 1000 * item (k + 2) ≤ 720 * (k + 3)) :
    Fits (k + 1) (step s) := by
  cases h with
  | @mk a z c d e f g h i ha hz hc hd he hf hg hh hi hr hl =>
    have hr' : rough (k + 1) := rough_succ hr (fun hgt ↦ H.step_large (hbig hgt))
    have hl' (q : ℕ) (hq : q.Prime) (hgt : 13 < q) :
        1000 * b (k + 1) q ≤ 720 * (k + 1 + 2) := by
      rw [b_succ]
      split
      · next heq => exact hbig (heq ▸ hgt)
      · have := hl q hq hgt
        omega
    have old (q : ℕ) (hq : q.Prime) (hdq : q ∣ 30030) (hlt : q < selected k) :
        ¬(a * z) % q ≠ 0 :=
      fun hn ↦ (matched_test ha hz hq hdq).mp hn (smaller_dvd hq hlt)
    have hit (q : ℕ) (hs : selected k = q) (hdq : q ∣ 30030) : (a * z) % q ≠ 0 := by
      subst q
      exact (matched_test ha hz (selected_prime k) hdq).mpr (selected_spec k).2
    have same (hn : selected k ≠ 2) : A361504Two.R (b (k + 1) 2) + 2 = h := by
      rw [A361504Two.R_same hn, hh]
    have keep (hn : selected k ≤ 13) : outside (k + 1) = i := by
      rw [outside_succ, if_neg (by omega), add_zero, hi]
    rw [step_eq]
    by_cases hsmall : selected k ≤ 13
    · rcases internal_cases (selected_prime k) hsmall with hs | hs | hs | hs | hs | hs
      · rw [if_pos (hit 2 hs (by decide))]
        have ht : A361504Two.R (b (k + 1) 2) + 2 = h + 1 := by
          rw [A361504Two.R_step H hs]
          omega
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ ht (keep hsmall) hr' hl'
        · exact (H.step2 hs).2.2.1.trans (by decide)
        · rw [b_stays (by omega), hc]
        · rw [b_stays (by omega), hd]
        · rw [b_stays (by omega), he]
        · rw [b_stays (by omega), hf]
        · rw [b_stays (by omega), hg]
      · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
            if_pos (hit 3 hs (by decide))]
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) (keep hsmall) hr' hl'
        · rw [H.step3 hs, hc]
        · rw [b_update hs, H.step3 hs, hc]
        · rw [b_stays (by omega), hd]
        · rw [b_stays (by omega), he]
        · rw [b_stays (by omega), hf]
        · rw [b_stays (by omega), hg]
      · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
            if_neg (old 3 (by decide) (by decide) (by omega)),
            if_pos (hit 5 hs (by decide))]
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) (keep hsmall) hr' hl'
        · rw [H.step5 hs, hd, he, hf]
        · rw [b_stays (by omega), hc]
        · rw [b_update hs, H.step5 hs, hd, he, hf]
        · rw [b_stays (by omega), he]
        · rw [b_stays (by omega), hf]
        · rw [b_stays (by omega), hg]
      · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
            if_neg (old 3 (by decide) (by decide) (by omega)),
            if_neg (old 5 (by decide) (by decide) (by omega)),
            if_pos (hit 7 hs (by decide))]
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) (keep hsmall) hr' hl'
        · rw [H.step7 hs, hd, he, hf]
        · rw [b_stays (by omega), hc]
        · rw [b_stays (by omega), hd]
        · rw [b_update hs, H.step7 hs, hd, he, hf]
        · rw [b_stays (by omega), hf]
        · rw [b_stays (by omega), hg]
      · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
            if_neg (old 3 (by decide) (by decide) (by omega)),
            if_neg (old 5 (by decide) (by decide) (by omega)),
            if_neg (old 7 (by decide) (by decide) (by omega)),
            if_pos (hit 11 hs (by decide))]
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) (keep hsmall) hr' hl'
        · rw [H.step11 hs, hd, he, hf]
        · rw [b_stays (by omega), hc]
        · rw [b_stays (by omega), hd]
        · rw [b_stays (by omega), he]
        · rw [b_update hs, H.step11 hs, hd, he, hf]
        · rw [b_stays (by omega), hg]
      · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
            if_neg (old 3 (by decide) (by decide) (by omega)),
            if_neg (old 5 (by decide) (by decide) (by omega)),
            if_neg (old 7 (by decide) (by decide) (by omega)),
            if_neg (old 11 (by decide) (by decide) (by omega)),
            if_pos (hit 13 hs (by decide))]
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) (keep hsmall) hr' hl'
        · rw [H.step13 hs, hg]
        · rw [b_stays (by omega), hc]
        · rw [b_stays (by omega), hd]
        · rw [b_stays (by omega), he]
        · rw [b_stays (by omega), hf]
        · rw [b_update hs, H.step13 hs, hg]
    · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
          if_neg (old 3 (by decide) (by decide) (by omega)),
          if_neg (old 5 (by decide) (by decide) (by omega)),
          if_neg (old 7 (by decide) (by decide) (by omega)),
          if_neg (old 11 (by decide) (by decide) (by omega)),
          if_neg (old 13 (by decide) (by decide) (by omega))]
      have ht : outside (k + 1) = i + 1 := by rw [outside_succ, if_pos (by omega), hi]
      refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) ht hr' hl'
      · exact (H.step_large (hbig (by omega))).gcd_eq_one.trans (by decide)
      · rw [b_stays (by omega), hc]
      · rw [b_stays (by omega), hd]
      · rw [b_stays (by omega), he]
      · rw [b_stays (by omega), hf]
      · rw [b_stays (by omega), hg]

theorem follows_of_bounds (hsafe : ∀ j, Safe (4000 + j) (step^[j] initial))
    (houter : ∀ k, Bands k → rough k → 10000 * outside k < 59 * (k + 2) →
      (k + 2 ≤ 50000 → 10000 * outside k < 58 * (k + 2)) →
      13 < selected k → 1000 * item (k + 2) ≤ 720 * (k + 3)) :
    ∀ j : ℕ, Bands (3998+j) ∧ rough (3998+j) := by
  have safe' (j : ℕ) : Safe (3998 + j + 2) (step^[j] initial) := by
    rw [show 3998 + j + 2 = 4000 + j by omega]
    exact hsafe j
  have fit (j : ℕ) : Fits (3998 + j) (step^[j] initial) := by
    induction j with
    | zero => exact fits_initial
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨H, hr, hi, hi'⟩ := ih.bands (by omega) (safe' j)
      exact ih.succ H (houter _ H hr hi hi')
  intro j
  obtain ⟨hb, hr, _⟩ := (fit j).bands (by omega) (safe' j)
  exact ⟨hb, hr⟩

end Replay

namespace A361504Bounds

open Finset

def P (p : ℕ) : Finset ℕ := (range p).filter Nat.Prime

def V (p : ℕ) : ℕ := ∏ q ∈ P p, q

def F (p : ℕ) : ℕ := ∏ q ∈ P p, (q - 1)

def K (p : ℕ) : ℕ := 2 ^ (P p).card

theorem mem_P {p q : ℕ} : q ∈ P p ↔ q < p ∧ q.Prime := by
  simp [P]

theorem V_pos (p : ℕ) : 0 < V p :=
  prod_pos fun _ h ↦ (mem_P.mp h).2.pos

private theorem step {q p : ℕ} (hq : q.Prime) (h43 : 43 ≤ q) (hgap : p ≤ 2 * q)
    (hset : P p = insert q (P q))
    (ih : V q * (125 * K q * q) ^ 2 < (27 * F q) ^ 2) :
    V p * (125 * K p * p) ^ 2 < (27 * F p) ^ 2 := by
  have hx : q ∉ P q := fun h ↦ (lt_irrefl q) (mem_P.mp h).1
  have hv : V p = q * V q := by unfold V; rw [hset, prod_insert hx]
  have hf : F p = (q - 1) * F q := by unfold F; rw [hset, prod_insert hx]
  have hk : K p = K q * 2 := by unfold K; rw [hset, card_insert_of_notMem hx, pow_succ]
  have hcoef : 16 * q ≤ (q - 1) ^ 2 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h43
    rw [show 43 + z - 1 = 42 + z by omega]
    nlinarith
  rw [hv, hf, hk]
  calc
    _ ≤ q * V q * (125 * (K q * 2) * (2 * q)) ^ 2 := by gcongr
    _ = 16 * q * (V q * (125 * K q * q) ^ 2) := by ring
    _ < 16 * q * (27 * F q) ^ 2 := Nat.mul_lt_mul_of_pos_left ih (by omega)
    _ ≤ (q - 1) ^ 2 * (27 * F q) ^ 2 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem bertrand_bound {p : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) :
    V p * (125 * K p * p) ^ 2 < (27 * F p) ^ 2 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p = 43
    · subst p
      decide +kernel
    have hmem : 43 ∈ P p := mem_P.mpr ⟨by omega, by decide⟩
    have hne : (P p).Nonempty := ⟨43, hmem⟩
    let q := (P p).max' hne
    have hqmem : q ∈ P p := max'_mem _ _
    obtain ⟨hqp, hq⟩ := mem_P.mp hqmem
    have hq43 : 43 ≤ q := le_max' _ _ hmem
    have hgap : p ≤ 2 * q := by
      obtain ⟨r, hr, hqr, hrq⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
      by_contra! hbad
      have rm : r ∈ P p := mem_P.mpr ⟨by omega, hr⟩
      exact hqr.not_ge (le_max' _ _ rm)
    have hset : P p = insert q (P q) := by
      ext r
      rw [mem_insert]
      constructor
      · intro hr
        have hrq : r ≤ q := le_max' _ _ hr
        exact hrq.eq_or_lt.imp_right fun hlt ↦ mem_P.mpr ⟨hlt, (mem_P.mp hr).2⟩
      · rintro (rfl | hr)
        · exact hqmem
        · exact mem_P.mpr ⟨(mem_P.mp hr).1.trans hqp, (mem_P.mp hr).2⟩
    exact step hq hq43 hgap hset (ih q hqp hq hq43)

theorem large_bound {p n e : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hn : 0 < n)
    (hnow : 9 * V p ≤ (5 * n) ^ 2)
    (hlow : 18 * n * F p ≤ 25 * p * V p * (e + K p))
    (hhigh : (3 * e) ^ 2 * V p ≤ (5 * n * K p) ^ 2) : False := by
  have hK : (3 * K p) ^ 2 * V p ≤ (5 * n * K p) ^ 2 := by
    calc
      _ = 9 * V p * K p ^ 2 := by ring
      _ ≤ (5 * n) ^ 2 * K p ^ 2 := Nat.mul_le_mul_right _ hnow
      _ = _ := by ring
  have hsum : (3 * (e + K p)) ^ 2 * V p ≤ (10 * n * K p) ^ 2 := by
    let m := max e (K p)
    have hm : (3 * m) ^ 2 * V p ≤ (5 * n * K p) ^ 2 := by
      rcases le_total e (K p) with h | h
      · simpa [m, max_eq_right h] using hK
      · simpa [m, max_eq_left h] using hhigh
    have hle : e + K p ≤ 2 * m := by unfold m; omega
    calc
      _ ≤ (3 * (2 * m)) ^ 2 * V p := by gcongr
      _ = 4 * ((3 * m) ^ 2 * V p) := by ring
      _ ≤ 4 * (5 * n * K p) ^ 2 := Nat.mul_le_mul_left 4 hm
      _ = _ := by ring
  have hbad : (2 * n) ^ 2 * (27 * F p) ^ 2 ≤
      (2 * n) ^ 2 * (V p * (125 * K p * p) ^ 2) := by
    calc
      _ = (3 * (18 * n * F p)) ^ 2 := by ring
      _ ≤ (3 * (25 * p * V p * (e + K p))) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hlow) 2
      _ = ((3 * (e + K p)) ^ 2 * V p) * ((25 * p) ^ 2 * V p) := by ring
      _ ≤ (10 * n * K p) ^ 2 * ((25 * p) ^ 2 * V p) := Nat.mul_le_mul_right _ hsum
      _ = _ := by ring
  exact (Nat.mul_lt_mul_of_pos_left (bertrand_bound hp h43)
    (show 0 < (2 * n) ^ 2 by positivity)).not_ge hbad

theorem pred_bound {ι : Type*} (S : Finset ι) (u : ι → ℕ) {n D : ℕ}
    (hinj : Set.InjOn u S)
    (hu : ∀ i ∈ S, 0 < u i ∧ 3 * u i ≤ 5 * n ∧ D ∣ u i) :
    3 * S.card * D ≤ 5 * n := by
  have hm : S.card ≤ ((5 * n) / 3) / D := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply Finset.card_le_card_of_injOn u _ hinj
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hu i hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, (Nat.le_div_iff_mul_le (by decide)).mpr
      (by simpa [mul_comm] using h2)⟩, h3⟩
  calc
    3 * S.card * D = 3 * (S.card * D) := by ring
    _ ≤ 3 * (((5 * n / 3) / D) * D) := by gcongr
    _ ≤ 3 * (5 * n / 3) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ 5 * n := Nat.mul_div_le _ _

theorem upper {ι : Type*} {p n : ℕ} (I : Finset ι) (u v : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 3 * u i ≤ 5 * n ∧ 0 < v i ∧ 3 * v i ≤ 5 * n)
    (div : ∀ i ∈ I, V p ∣ u i * v i) :
    (3 * I.card) ^ 2 * V p ≤ (5 * n * K p) ^ 2 := by
  classical
  let f (i : ι) := (P p).filter (fun q ↦ q ∣ u i)
  let count (s : Finset ℕ) := (I.filter fun i ↦ f i = s).card
  have hf : Set.MapsTo f (I : Set ι) ((P p).powerset : Set (Finset ℕ)) :=
    fun i _ ↦ mem_powerset.mpr (filter_subset _ _)
  obtain ⟨s, hs, hmax⟩ := exists_max_image (P p).powerset count
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hs' : s ⊆ P p := mem_powerset.mp hs
  let J := I.filter fun i ↦ f i = s
  have hcard : I.card ≤ K p * J.card := by
    calc
      _ = ∑ t ∈ (P p).powerset, count t := Finset.card_eq_sum_card_fiberwise hf
      _ ≤ ∑ _t ∈ (P p).powerset, count s := sum_le_sum hmax
      _ = K p * J.card := by simp [K, J, count]
  let A := ∏ q ∈ s, q
  let B := ∏ q ∈ P p \ s, q
  have hA : 3 * J.card * A ≤ 5 * n := by
    apply pred_bound J u (ui.mono (show (J : Set ι) ⊆ I from fun _ hi ↦ (mem_filter.mp hi).1))
    intro i hi
    obtain ⟨hI, he⟩ := mem_filter.mp hi
    refine ⟨(bounds i hI).1, (bounds i hI).2.1, ?_⟩
    exact Finset.prod_primes_dvd (u i)
      (fun _ hq ↦ Nat.prime_iff.mp (mem_P.mp (hs' hq)).2)
      (fun q hq ↦ (mem_filter.mp (show q ∈ f i by rw [he]; exact hq)).2)
  have hB : 3 * J.card * B ≤ 5 * n := by
    apply pred_bound J v (vi.mono (show (J : Set ι) ⊆ I from fun _ hi ↦ (mem_filter.mp hi).1))
    intro i hi
    obtain ⟨hI, he⟩ := mem_filter.mp hi
    refine ⟨(bounds i hI).2.2.1, (bounds i hI).2.2.2, ?_⟩
    refine Finset.prod_primes_dvd (v i)
      (fun _ hq ↦ Nat.prime_iff.mp (mem_P.mp (mem_sdiff.mp hq).1).2) ?_
    intro q hq
    obtain ⟨hqP, hqs⟩ := mem_sdiff.mp hq
    have hd : q ∣ V p := dvd_prod_of_mem (fun x ↦ x) hqP
    refine ((mem_P.mp hqP).2.dvd_mul.mp (hd.trans (div i hI))).resolve_left ?_
    intro hqu
    exact hqs (he ▸ show q ∈ f i from mem_filter.mpr ⟨hqP, hqu⟩)
  have hprod : B * A = V p := prod_sdiff hs'
  calc
    _ ≤ (3 * (K p * J.card)) ^ 2 * V p := by gcongr
    _ = (3 * J.card * B) * (3 * J.card * A) * K p ^ 2 := by rw [← hprod]; ring
    _ ≤ (5 * n) * (5 * n) * K p ^ 2 := by gcongr
    _ = _ := by ring

def sift (s : Finset ℕ) (a X : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun x ↦ a ∣ x ∧ ∀ q ∈ s, ¬ q ∣ x

theorem mem_sift {s : Finset ℕ} {a X x : ℕ} :
    x ∈ sift s a X ↔ (0 < x ∧ x ≤ X) ∧ a ∣ x ∧ ∀ q ∈ s, ¬ q ∣ x := by
  simp [sift]

private theorem split_sift {s : Finset ℕ} {q a : ℕ} (h : a.Coprime q) (X : ℕ) :
    (sift s a X).card = (sift s (a * q) X).card + (sift (insert q s) a X).card := by
  have h₁ : (sift s a X).filter (fun x ↦ q ∣ x) = sift s (a * q) X := by
    ext x
    rw [mem_filter, mem_sift, mem_sift]
    exact ⟨fun h' ↦ ⟨h'.1.1, h.mul_dvd_of_dvd_of_dvd h'.1.2.1 h'.2, h'.1.2.2⟩,
      fun h' ↦ ⟨⟨h'.1, (dvd_mul_right a q).trans h'.2.1, h'.2.2⟩,
        (dvd_mul_left q a).trans h'.2.1⟩⟩
  have h₂ : (sift s a X).filter (fun x ↦ ¬ q ∣ x) = sift (insert q s) a X := by
    ext x
    simp only [mem_filter, mem_sift, forall_mem_insert]
    tauto
  rw [← h₁, ← h₂]
  exact (Finset.card_filter_add_card_filter_not (s := sift s a X) (fun x ↦ q ∣ x)).symm

private theorem sieve_step {L R J A C K q : ℕ} (hq : 1 ≤ q) (hj : L = R + J)
    (hl : C ≤ A * (L + K)) (hu : A * L ≤ C + A * K)
    (rl : C ≤ A * q * (R + K)) (ru : A * q * R ≤ C + A * q * K) :
    C * (q - 1) ≤ A * q * (J + 2 * K) ∧
    A * q * J ≤ C * (q - 1) + A * q * (2 * K) := by
  have h₁ := Nat.mul_le_mul_right q hl
  have h₂ := Nat.mul_le_mul_right q hu
  rw [hj] at h₁ h₂
  have h₃ : C * (q - 1) + C = C * q := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
  constructor <;> linarith only [h₁, h₂, h₃, rl, ru]

set_option maxHeartbeats 800000 in
theorem sieve {s : Finset ℕ} {a w : ℕ} (X : ℕ) (hw : 0 < w) (ha : 0 < a)
    (hprime : ∀ q ∈ s, q.Prime) (hcop : ∀ q ∈ s, ¬ q ∣ a) :
    X * (∏ q ∈ s, (q - 1)) ≤
      w * a * (∏ q ∈ s, q) * ((sift s a (X / w)).card + 2 ^ s.card) ∧
    w * a * (∏ q ∈ s, q) * (sift s a (X / w)).card ≤
      X * (∏ q ∈ s, (q - 1)) + w * a * (∏ q ∈ s, q) * 2 ^ s.card := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have hc : (sift ∅ a (X / w)).card = X / (w * a) := by
      simp [sift, Nat.Ioc_filter_dvd_card_eq_div, Nat.div_div_eq_div_mul]
    rw [hc]
    simp only [prod_empty, mul_one, card_empty, pow_zero]
    have h₁ := Nat.mod_lt X (Nat.mul_pos hw ha)
    have h₂ := Nat.mod_add_div X (w * a)
    rw [mul_add, mul_one]
    constructor <;> omega
  | @insert q s hqs ih =>
    have hp := hprime q (mem_insert_self q s)
    have hc : a.Coprime q :=
      (hp.coprime_iff_not_dvd.mpr (hcop q (mem_insert_self q s))).symm
    have hs : ∀ r ∈ s, Nat.Prime r := fun r hr ↦ hprime r (mem_insert_of_mem hr)
    have hn : ∀ r ∈ s, ¬ r ∣ a := fun r hr ↦ hcop r (mem_insert_of_mem hr)
    have hm : ∀ r ∈ s, ¬ r ∣ a * q := by
      intro r hr hd
      have hrq := ((hs r hr).dvd_mul.mp hd).resolve_left (hn r hr)
      have heq := (Nat.prime_dvd_prime_iff_eq (hs r hr) hp).mp hrq
      exact hqs (heq ▸ hr)
    obtain ⟨hl, hu⟩ := ih ha hs hn
    obtain ⟨rl, ru⟩ := ih (Nat.mul_pos ha hp.pos) hs hm
    rw [show w * (a * q) * (∏ r ∈ s, r) = w * a * (∏ r ∈ s, r) * q by ring] at rl ru
    have res := sieve_step hp.pos (split_sift (s := s) hc (X / w)) hl hu rl ru
    rw [prod_insert hqs, prod_insert hqs, card_insert_of_notMem hqs, pow_succ]
    convert res using 2 <;> ring

theorem lower {p r n e : ℕ} (hp : p.Prime) (hr : r ≤ p)
    (hcount : (sift (P r) p (18 * n / 25)).card ≤ e) :
    18 * n * F r ≤ 25 * p * V r * (e + K r) := by
  have hprime : ∀ q ∈ P r, Nat.Prime q := fun _ h ↦ (mem_P.mp h).2
  have hcop : ∀ q ∈ P r, ¬ q ∣ p := by
    intro q h hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq (hprime q h) hp).mp hdiv
    exact ((mem_P.mp h).1.trans_le hr).ne heq
  exact (sieve (18 * n) (show 0 < 25 by decide) hp.pos hprime hcop).1.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcount _))

theorem count_small {ι : Type*} {p r n x : ℕ} (I : Finset ι) (labels : ι → ℕ)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P r, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) (hbig : 18 * n < 25 * x) :
    (sift (P r) p (18 * n / 25)).card ≤ I.card := by
  apply le_trans _ (Finset.card_image_le (s := I) (f := labels))
  apply card_le_card
  intro z hz
  obtain ⟨⟨hpos, hle⟩, hd, hrest⟩ := mem_sift.mp hz
  exact Finset.mem_image.mpr (hit z hpos (by omega) hd hrest)

theorem current {p n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ua : 3 * a ≤ 5 * n) (ub : 3 * b ≤ 5 * n) (hd : V p ∣ a * b) :
    9 * V p ≤ (5 * n) ^ 2 := by
  calc
    _ ≤ 9 * (a * b) := Nat.mul_le_mul_left 9 (Nat.le_of_dvd (Nat.mul_pos ha hb) hd)
    _ = 3 * a * (3 * b) := by ring
    _ ≤ (5 * n) ^ 2 := by rw [sq]; exact Nat.mul_le_mul ua ub

theorem V_dvd_of_le {p x : ℕ}
    (hle : p ≤ ReversePrefix.leastNonDivPrime x) : V p ∣ x := by
  refine Finset.prod_primes_dvd x (fun q hq ↦ Nat.prime_iff.mp (mem_P.mp hq).2) ?_
  intro q hq
  by_contra h
  have hs : ReversePrefix.leastNonDivPrime x ≤ q :=
    Nat.sInf_le (s := {r : ℕ | r.Prime ∧ ¬ r ∣ x}) ⟨(mem_P.mp hq).2, h⟩
  exact (mem_P.mp hq).1.not_ge (hle.trans hs)

theorem large_external {ι : Type*} {p n x a b : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (ua : 3 * a ≤ 5 * n) (ub : 3 * b ≤ 5 * n)
    (hd : V p ∣ a * b) (I : Finset ι) (u v labels : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 3 * u i ≤ 5 * n ∧ 0 < v i ∧ 3 * v i ≤ 5 * n)
    (div : ∀ i ∈ I, V p ∣ u i * v i)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P p, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) : 25 * x ≤ 18 * n := by
  by_contra! hbig
  exact large_bound hp h43 hn (current ha hb ua ub hd)
    (lower hp le_rfl (count_small I labels hit hbig)) (upper I u v ui vi bounds div)


end A361504Bounds

namespace A361504Bounds

open Finset

def rough (W t : ℕ) := (Ioc 0 t).filter fun i ↦ W.gcd i = 1

def C (W t : ℕ) := (rough W t).card

private theorem C_succ (W t : ℕ) :
    C W (t+1) = C W t + if W.gcd (t+1) = 1 then 1 else 0 := by
  have eq : Ioc 0 (t+1) = insert (t+1) (Ioc 0 t) := by
    ext i
    simp only [mem_Ioc, mem_insert]
    omega
  have hm : t+1 ∉ rough W t := by simp [rough]
  unfold C rough
  rw [eq, filter_insert]
  split
  · exact card_insert_of_notMem hm
  · simp

private def scan (W : ℕ) (test : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | l+1, i, c =>
    let z := c + if Nat.gcd W (i+1) = 1 then 1 else 0
    test (i+1) z && scan W test l (i+1) z

private theorem scan_ok (W : ℕ) (test : ℕ → ℕ → Bool) (l i : ℕ)
    (h : scan W test l i (C W i) = true) (t : ℕ) (ht : i < t) (hl : t ≤ i+l) :
    test t (C W t) = true := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    simp only [scan, ← C_succ, Bool.and_eq_true] at h
    by_cases he : t = i + 1
    · subst t
      exact h.1
    · exact ih (i+1) h.2 (by omega) (by omega)

private def wheelTest (i c : ℕ) : Bool :=
  decide (480*i ≤ 2310*c + 5340 ∧ 2310*c ≤ 480*i + 5820 ∧ (i = 2310 → c = 480))

private def test17 (i c : ℕ) : Bool :=
  decide ((100 ≤ i → 187*(i+1) ≤ 1000*c) ∧ (1500 ≤ i → 190*(i+1) ≤ 1000*c))

private def test29 (i c : ℕ) : Bool := decide (99 ≤ i → 150*(i+1) ≤ 1000*c)

private def test31 (i c : ℕ) : Bool := decide (59 ≤ i → 120*(i+1) ≤ 1000*c)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem wheelSmall : scan 2310 wheelTest 2310 0 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem finite17 : scan 30030 test17 3000 0 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem finite29 : scan 223092870 test29 3000 0 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem finite31 : scan 6469693230 test31 3000 0 0 = true := by decide +kernel

private theorem init_scan (W : ℕ) (test : ℕ → ℕ → Bool) (l : ℕ)
    (h : scan W test l 0 0 = true) (t : ℕ) (ht : 0 < t) (hl : t ≤ l) :
    test t (C W t) = true :=
  scan_ok W test l 0 (by simpa [C, rough] using h) t ht (by omega)

set_option maxRecDepth 10000 in
private theorem wheel_period (t : ℕ) : C 2310 (t+2310) = C 2310 t + 480 := by
  induction t with
  | zero =>
    have h := init_scan 2310 wheelTest 2310 wheelSmall 2310 (by decide) le_rfl
    have hh := (of_decide_eq_true h).2.2 rfl
    simpa [show C 2310 0 = 0 by simp [C, rough]] using hh
  | succ t ih =>
    rw [show t+1+2310 = t+2310+1 by omega, C_succ 2310 (t+2310), ih, C_succ 2310 t,
      show t+2310+1 = t+1+2310 by omega]
    have he := Nat.gcd_add_self_right 2310 (t+1)
    split_ifs <;> omega

private theorem wheel_estimate (t : ℕ) :
    480*t ≤ 2310*C 2310 t + 5340 ∧ 2310*C 2310 t ≤ 480*t + 5820 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t = 0
    · subst t; simp [C, rough]
    by_cases ht : t ≤ 2310
    · have hh := init_scan 2310 wheelTest 2310 wheelSmall t (by omega) ht
      unfold wheelTest at hh
      exact ⟨(of_decide_eq_true hh).1, (of_decide_eq_true hh).2.1⟩
    have hsmall := ih (t-2310) (by omega)
    have hw := wheel_period (t-2310)
    rw [Nat.sub_add_cancel (by omega)] at hw
    omega

private theorem C_loss (t W d : ℕ) (hw : 2310 ∣ W) (hd : d.Prime) :
    C W t ≤ C (W*d) t + C 2310 (t/d) := by
  let s := rough W t
  have h₁ : (s.filter fun x ↦ ¬ d ∣ x).card ≤ C (W*d) t := by
    apply card_le_card
    intro x hx
    obtain ⟨hx, hdx⟩ := mem_filter.mp hx
    obtain ⟨hr, hc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hr, Nat.coprime_mul_iff_left.mpr
      ⟨hc, hd.coprime_iff_not_dvd.mpr hdx⟩⟩
  have h₂ : (s.filter fun x ↦ d ∣ x).card ≤ C 2310 (t/d) := by
    apply Finset.card_le_card_of_injOn (fun x ↦ x / d)
    · intro x hx
      obtain ⟨hx, hdx⟩ := mem_filter.mp hx
      obtain ⟨hr, hc⟩ := mem_filter.mp hx
      obtain ⟨hp, hu⟩ := mem_Ioc.mp hr
      have hcp : W.Coprime x := hc
      have hdiv : x / d ∣ x := ⟨d, (Nat.div_mul_cancel hdx).symm⟩
      exact mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hp hdx) hd.pos, Nat.div_le_div_right hu⟩,
          (hcp.of_dvd_left hw).of_dvd_right hdiv⟩
    · intro x hx y hy hxy
      exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
        ((congrArg (fun z ↦ z * d) hxy).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  change s.card ≤ _
  rw [← card_filter_add_card_filter_not (s := s) (fun x ↦ d ∣ x), add_comm]
  exact Nat.add_le_add h₁ h₂

private theorem wheel_sub (t d : ℕ) :
    2310 * C 2310 (t/d) * d ≤ 480*t+5820*d := by
  have h := Nat.mul_le_mul_right d (wheel_estimate (t/d)).2
  linarith only [h, Nat.mul_le_mul_left 480 (Nat.div_mul_le_self t d)]

private theorem lower17_long (t : ℕ) (ht : 3000 ≤ t) :
    190 * (t+1) ≤ 1000 * C 30030 t := by
  have h : C 2310 t ≤ C 30030 t + C 2310 (t/13) :=
    C_loss t 2310 13 (dvd_refl _) (by decide)
  linarith only [ht, h, (wheel_estimate t).1, wheel_sub t 13]

private theorem lower29_long (t : ℕ) (ht : 3000 ≤ t) :
    150 * (t+1) ≤ 1000 * C 223092870 t := by
  have h₁ : C 2310 t ≤ C 30030 t + C 2310 (t/13) :=
    C_loss t 2310 13 (dvd_refl _) (by decide)
  have h₂ : C 30030 t ≤ C 510510 t + C 2310 (t/17) :=
    C_loss t 30030 17 (by decide) (by decide)
  have h₃ : C 510510 t ≤ C 9699690 t + C 2310 (t/19) :=
    C_loss t 510510 19 (by decide) (by decide)
  have h₄ : C 9699690 t ≤ C 223092870 t + C 2310 (t/23) :=
    C_loss t 9699690 23 (by decide) (by decide)
  linarith only [ht, h₁, h₂, h₃, h₄, (wheel_estimate t).1, wheel_sub t 13,
    wheel_sub t 17, wheel_sub t 19, wheel_sub t 23]

theorem wheel17 (t : ℕ) (ht : 100 ≤ t) :
    187 * (t+1) ≤ 1000 * C 30030 t ∧
    (1500 ≤ t → 190 * (t+1) ≤ 1000 * C 30030 t) := by
  rcases le_total t 3000 with h | h
  · have hh := init_scan 30030 test17 3000 finite17 t (by omega) h
    unfold test17 at hh
    exact ⟨(of_decide_eq_true hh).1 ht, (of_decide_eq_true hh).2⟩
  · have := lower17_long t h
    omega

theorem wheel29 (t : ℕ) (ht : 99 ≤ t) : 150 * (t+1) ≤ 1000 * C 223092870 t := by
  rcases le_total t 3000 with h | h
  · have hh := init_scan 223092870 test29 3000 finite29 t (by omega) h
    unfold test29 at hh
    exact of_decide_eq_true hh ht
  · exact lower29_long t h

theorem wheel31 (t : ℕ) (ht : 59 ≤ t) : 120 * (t+1) ≤ 1000 * C 6469693230 t := by
  rcases le_total t 3000 with h | h
  · have hh := init_scan 6469693230 test31 3000 finite31 t (by omega) h
    unfold test31 at hh
    exact of_decide_eq_true hh ht
  · have h₅ : C 223092870 t ≤ C 6469693230 t + C 2310 (t/29) :=
      C_loss t 223092870 29 (by decide) (by decide)
    linarith only [h, h₅, lower29_long t h, wheel_sub t 29]


theorem wheel_count {ι : Type*} {p r n x : ℕ} (hp : p.Prime) (hr : r ≤ p)
    (I : Finset ι) (labels : ι → ℕ)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P r, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) (hbig : 18 * n < 25 * x) :
    C (V r) (18 * n / (25*p)) ≤ I.card := by
  apply le_trans _ (Finset.card_image_le (s := I) (f := labels))
  apply Finset.card_le_card_of_injOn (fun i ↦ p * i)
  · intro i hi
    obtain ⟨hrg,hc⟩ := mem_filter.mp hi
    obtain ⟨hi0, hi1⟩ := mem_Ioc.mp hrg
    have he : 25 * (p*i) ≤ 18*n := by
      have h' := (Nat.le_div_iff_mul_le (show 0 < 25*p by have := hp.pos; omega)).mp hi1
      nlinarith
    have hp0 := Nat.mul_pos hp.pos hi0
    have hcop : Nat.Coprime (V r) i := hc
    apply mem_image.mpr
    refine hit (p * i) hp0 (by omega : p * i < x) (dvd_mul_right p i) ?_
    intro q hq hd
    obtain ⟨hlt,hprime⟩ := mem_P.mp hq
    have hqp : ¬ q ∣ p := fun h ↦ (hlt.trans_le hr).ne
      ((Nat.prime_dvd_prime_iff_eq hprime hp).mp h)
    exact (hprime.coprime_iff_not_dvd.mp ((Nat.coprime_prod_left_iff.mp hcop) q hq))
      ((hprime.dvd_mul.mp hd).resolve_left hqp)
  · exact fun i _ j _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h

theorem pass_to_length {p n e c b : ℕ} (hp : p.Prime) (hpb : p ≤ b) (hc : 0 < c)
    (h : c * (18 * n / (25*p) + 1) ≤ 1000 * e) :
    c * (18*n) < 1000*e*(25*b) := by
  have h₁ := Nat.div_add_mod (18*n) (25*p)
  have h₂ := Nat.mod_lt (18*n) (show 0 < 25*p by have := hp.pos; omega)
  have h₃ : 18*n < (18*n/(25*p)+1)*(25*p) := by nlinarith
  exact (Nat.mul_lt_mul_of_pos_left h₃ (by omega : 0 < c)).trans_le (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul h (Nat.mul_le_mul_left 25 hpb))

theorem length_lb {n p b t : ℕ} (hp : p.Prime) (hpb : p ≤ b)
    (h : t * (25 * b) ≤ 18*n) : t ≤ 18*n/(25*p) := by
  apply (Nat.le_div_iff_mul_le (by have := hp.pos; omega)).mpr
  exact (Nat.mul_le_mul_left t (Nat.mul_le_mul_left 25 hpb)).trans h

theorem value17 : V 17 = 30030 := by decide +kernel
theorem value29 : V 29 = 223092870 := by decide +kernel
theorem value31 : V 31 = 6469693230 := by decide +kernel

theorem external17 {ι : Type*} {p n x : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) (h23 : p ≤ 23)
    (hn : 4001 ≤ n) (I : Finset ι) (labels : ι → ℕ) (bound : 10000*I.card ≤ 59*n)
    (early : n ≤ 50000 → 10000*I.card ≤ 58*n)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P 17, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) : 25*x ≤ 18*n := by
  by_contra! hbig
  have hc := wheel_count hp h17 I labels hit hbig
  rw [value17] at hc
  have hw := wheel17 _ (length_lb (n := n) (t := 100) hp h23 (by omega))
  by_cases he : n ≤ 50000
  · have hl := pass_to_length hp h23 (by decide : 0 < 187)
      (hw.1.trans (Nat.mul_le_mul_left 1000 hc))
    have := early he
    omega
  · have hh := hw.2 (length_lb hp h23 (by omega))
    have hl := pass_to_length hp h23 (by decide : 0 < 190)
      (hh.trans (Nat.mul_le_mul_left 1000 hc))
    omega

end A361504Bounds

namespace A361504Bounds

open Finset

private def check (ds : List ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], a, b => ds.any fun d ↦ (a % d == 0) || (b % d == 0)
  | p :: ps, a, b => check ds ps (a * p) b && check ds ps a (b * p)

def weight (v : ℕ) (ds : List ℕ) : ℕ := (ds.map fun d ↦ v / d).sum

private theorem check_sound {ds ps : List ℕ} {a b x y : ℕ}
    (hp : ∀ q ∈ ps, Nat.Prime q) (h : check ds ps a b = true)
    (hd : ps.prod ∣ x * y) : ∃ d ∈ ds, d ∣ a * x ∨ d ∣ b * y := by
  induction ps generalizing a b x y with
  | nil =>
    simp only [check, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨d, hm, hd | hd⟩ := h
    · exact ⟨d, hm, .inl (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd) _)⟩
    · exact ⟨d, hm, .inr (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd) _)⟩
  | cons p ps ih =>
    have hpr := hp p List.mem_cons_self
    have hs : ∀ q ∈ ps, Nat.Prime q := fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)
    rw [check, Bool.and_eq_true] at h
    rw [List.prod_cons] at hd
    rcases hpr.dvd_mul.mp ((dvd_mul_right p _).trans hd) with hx | hy
    · obtain ⟨z, rfl⟩ := hx
      have hz : ps.prod ∣ z * y :=
        Nat.dvd_of_mul_dvd_mul_left hpr.pos (by simpa only [mul_assoc] using hd)
      simpa only [mul_assoc] using ih hs h.1 hz
    · obtain ⟨z, rfl⟩ := hy
      have hz : ps.prod ∣ x * z :=
        Nat.dvd_of_mul_dvd_mul_left hpr.pos (by simpa only [mul_left_comm x p] using hd)
      simpa only [mul_assoc] using ih hs h.2 hz

private def ds29 : List ℕ :=
  [15015, 15249, 15295, 15470, 16302, 16422, 16445, 17017, 17043, 17290, 17710, 17765, 18354,
   19019, 19635, 19734, 20930, 20995, 21318, 21505, 21945, 22287, 22610, 23023, 23205, 24035,
   24310, 24871, 25194, 25415, 25806, 25935, 26565, 27170, 27370, 28405, 28842, 29393, 30107,
   31395, 33649, 33915, 35581, 36465, 37145, 39767, 40755, 41055, 46189, 52003, 55913, 62491,
   81719, 96577]
private def ps29 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
private theorem prod29 : ps29.prod = 223092870 := by decide +kernel
private theorem prime29 : ∀ q ∈ ps29, Nat.Prime q := by decide +kernel
private theorem divisors29 : ∀ d ∈ ds29, d ∣ 223092870 := by decide +kernel
private theorem mass29 : weight 223092870 ds29 = 496216 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
private theorem check29 : check ds29 ps29 1 1 = true := by decide +kernel

private def ds31 : List ℕ :=
  [81345, 81510, 81719, 82110, 84854, 85085, 85215, 86710, 87087, 88179, 88711, 89726, 90321,
   90915, 91770, 92378, 93670, 95095, 95381, 96135, 96577, 98670, 100282, 100947, 102102, 102718,
   103037, 103530, 104006, 106590, 106743, 107445, 110055, 111435, 111826, 113390, 113883, 114114,
   115115, 115710, 119301, 121394, 121771, 124355, 124410, 124729, 124982, 125970, 126730, 127281,
   129030, 130065, 131138, 134589, 138138, 138567, 139403, 140070, 140505, 140998, 144210, 145145,
   146965, 147407, 149226, 150423, 150535, 152490, 154077, 156009, 157586, 158746, 164749, 167739,
   168245, 170085, 177905, 182091, 187473, 189805, 190095, 196707, 198835, 211497, 212135, 215441,
   224315, 230945, 236379, 238119, 250705, 256795, 260015, 279565, 303485, 312455, 323323, 327845,
   352495, 391391, 393965, 396865, 437437, 493493, 551551]
private def ps31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
private theorem prod31 : ps31.prod = 6469693230 := by decide +kernel
private theorem prime31 : ∀ q ∈ ps31, Nat.Prime q := by decide +kernel
private theorem divisors31 : ∀ d ∈ ds31, d ∣ 6469693230 := by decide +kernel
private theorem mass31 : weight 6469693230 ds31 = 5077958 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
private theorem check31 : check ds31 ps31 1 1 = true := by decide +kernel

private def bucket (ds : List ℕ) (X : ℕ) :=
  (Ioc 0 X).filter fun z ↦ ∃ d ∈ ds, d ∣ z

private theorem multiple_weight {A d X : ℕ} (h : d ∣ A) :
    A * (((Ioc 0 X).filter fun z ↦ d ∣ z).card) ≤ X * (A / d) := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  calc
    _ = (X / d * d) * (A / d) := by
      rw [mul_assoc, Nat.mul_div_cancel' h, mul_comm]
    _ ≤ X * (A / d) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self X d)

private theorem bucket_weight {A : ℕ} (ds : List ℕ) (X : ℕ) (h : ∀ d ∈ ds, d ∣ A) :
    A * (bucket ds X).card ≤ X * weight A ds := by
  induction ds with
  | nil => simp [bucket, weight]
  | cons d ds ih =>
    let S := (Ioc 0 X).filter fun z ↦ d ∣ z
    have he : bucket (d :: ds) X ⊆ S ∪ bucket ds X := by
      intro z hz
      obtain ⟨hr, c, hc, hd⟩ := mem_filter.mp hz
      rcases List.mem_cons.mp hc with rfl | hc
      · exact mem_union_left _ (mem_filter.mpr ⟨hr, hd⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hr, c, hc, hd⟩)
    have hs : A * S.card ≤ X * (A / d) :=
      multiple_weight (h d List.mem_cons_self)
    have hh := ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc)
    calc
      _ ≤ A * (S.card + (bucket ds X).card) :=
        Nat.mul_le_mul_left _ ((card_le_card he).trans (card_union_le _ _))
      _ ≤ X * (A / d) + X * weight A ds := by rw [mul_add]; exact Nat.add_le_add hs hh
      _ = X * weight A (d :: ds) := by simp [weight, mul_add]

private theorem assign {ι : Type*} {A n : ℕ} {ds : List ℕ} (I : Finset ι) (u v : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 50 * u i ≤ 81 * n ∧ 0 < v i ∧ 50 * v i ≤ 81 * n)
    (rep : ∀ i ∈ I, ∀ j ∈ I, u i = v j → 30030 ∣ u i)
    (hd : ∀ d ∈ ds, d ∣ A) (hW : 30030 ∣ A)
    (meet : ∀ i ∈ I, ∃ d ∈ ds, d ∣ u i ∨ d ∣ v i) :
    50 * (A * I.card) ≤ (81 * n) * (weight A ds + A / 30030) := by
  classical
  let X := 81 * n / 50
  let S := bucket ds X
  let J := I.filter fun i ↦ u i ∈ S
  let L := I.filter fun i ↦ ¬ u i ∈ S
  let U := J.image u
  let B := L.image v
  have hJ : Set.InjOn u J := ui.mono fun _ h ↦ (mem_filter.mp h).1
  have hL : Set.InjOn v L := vi.mono fun _ h ↦ (mem_filter.mp h).1
  have size : I.card = (U ∪ B).card + (U ∩ B).card := by
    rw [card_union_add_card_inter]
    change I.card = (J.image u).card + (L.image v).card
    rw [card_image_iff.mpr hJ, card_image_iff.mpr hL]
    exact (card_filter_add_card_filter_not (s := I) (fun i ↦ u i ∈ S)).symm
  have ub {x : ℕ} (h : 50 * x ≤ 81 * n) : x ≤ X :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [mul_comm] using h)
  have hU : U ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hi).2
  have hB : B ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨hi, hno⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := bounds i hi
    obtain ⟨d, hd, hu | hv⟩ := meet i hi
    · exact (hno (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,ub h₂⟩,d,hd,hu⟩)).elim
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₃,ub h₄⟩,d,hd,hv⟩
  have hut : A * (U ∪ B).card ≤ X * weight A ds :=
    (Nat.mul_le_mul_left _ (card_le_card (union_subset hU hB))).trans (bucket_weight ds X hd)
  have hit : A * (U ∩ B).card ≤ X * (A / 30030) := by
    apply le_trans _ (multiple_weight hW)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro z hz
    obtain ⟨hu,hb⟩ := mem_inter.mp hz
    have hr := (mem_filter.mp (hU hu)).1
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, he⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨hr,rep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 he.symm⟩
  rw [size, mul_add]
  calc
    _ ≤ 50 * (X * weight A ds + X * (A / 30030)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hut hit)
    _ = 50 * X * (weight A ds + A / 30030) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

theorem heavy29 {ι : Type*} {n : ℕ} (I : Finset ι) (u v : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 50 * u i ≤ 81 * n ∧ 0 < v i ∧ 50 * v i ≤ 81 * n)
    (div : ∀ i ∈ I, 223092870 ∣ u i * v i)
    (rep : ∀ i ∈ I, ∀ j ∈ I, u i = v j → 30030 ∣ u i) :
    50 * (223092870 * I.card) ≤ (81 * n) * 503645 := by
  have hit (i : ι) (hi : i ∈ I) : ∃ d ∈ ds29, d ∣ u i ∨ d ∣ v i := by
    have h : ps29.prod ∣ u i * v i := prod29 ▸ div i hi
    simpa only [one_mul] using check_sound prime29 check29 h
  have h := assign I u v ui vi bounds rep divisors29 (by decide) hit
  rw [mass29] at h
  exact h

theorem heavy31 {ι : Type*} {n : ℕ} (I : Finset ι) (u v : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 50 * u i ≤ 81 * n ∧ 0 < v i ∧ 50 * v i ≤ 81 * n)
    (div : ∀ i ∈ I, 6469693230 ∣ u i * v i)
    (rep : ∀ i ∈ I, ∀ j ∈ I, u i = v j → 30030 ∣ u i) :
    50 * (6469693230 * I.card) ≤ (81 * n) * 5293399 := by
  have hit (i : ι) (hi : i ∈ I) : ∃ d ∈ ds31, d ∣ u i ∨ d ∣ v i := by
    have h : ps31.prod ∣ u i * v i := prod31 ▸ div i hi
    simpa only [one_mul] using check_sound prime31 check31 h
  have h := assign I u v ui vi bounds rep divisors31 (by decide) hit
  rw [mass31] at h
  exact h

end A361504Bounds

namespace A361504Closure

open ReversePrefix A361504Bounds

/-- Previous steps whose required prime is at least r. -/
noncomputable def E (k r : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun i ↦ r ≤ selected i

lemma mem_E {k r i : ℕ} : i ∈ E k r ↔ i < k ∧ r ≤ selected i := by simp [E]

lemma E_le_outside (k : ℕ) : (E k 17).card ≤ outside k := by
  rw [outside_card]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, hl⟩ := mem_E.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by omega⟩

lemma E_hit (k : ℕ) {r : ℕ} (hp : 17 ≤ selected k)
    (z : ℕ) (hz : 0 < z) (hlt : z < item (k+2)) (hd : selected k ∣ z)
    (havoid : ∀ q ∈ P r, ¬ q ∣ z) :
    ∃ i ∈ E k r, item (i+2) = z := by
  obtain ⟨j, hj, he⟩ := mem_terms.mp (before_next hz hd hlt)
  have h17 := hp.trans (Nat.le_of_dvd hz hd)
  match j with
  | 0 => simp [item] at he; omega
  | 1 => simp [item] at he; omega
  | i+2 =>
    refine ⟨i, mem_E.mpr ⟨by omega, ?_⟩, he⟩
    by_contra! h
    exact havoid (selected i) (mem_P.mpr ⟨h, selected_prime i⟩) (he ▸ selected_dvd i)

lemma E_div {i k r : ℕ} (h : i ∈ E k r) : V r ∣ item i * item (i+1) := by
  apply V_dvd_of_le
  rw [← selected_item]
  exact (mem_E.mp h).2

lemma E_shift_inj (k r : ℕ) : Set.InjOn (fun i : ℕ ↦ item (i+1)) (E k r) := by
  intro i _ j _ h
  exact Nat.succ.inj (item_injective h)

lemma E_repeat {k r : ℕ} (hr : 17 ≤ r) (h : rough k)
    (i : ℕ) (hi : i ∈ E k r) (j : ℕ) (hj : j ∈ E k r)
    (he : item i = item (j+1)) : 30030 ∣ item i := by
  have hdiv : V 17 ∣ item i * item (i+1) := by
    apply V_dvd_of_le
    rw [← selected_item]
    exact hr.trans (mem_E.mp hi).2
  rw [show V 17 = 30030 by decide +kernel] at hdiv
  have hc := h j (mem_E.mp hj).1 (lt_of_lt_of_le (by decide : 13 < 17)
    (hr.trans (mem_E.mp hj).2))
  rw [item_injective he] at hdiv ⊢
  exact hc.symm.dvd_of_dvd_mul_right hdiv

lemma Bands.prime_cap {k : ℕ} (H : Bands k) (p : ℕ) (hp : p.Prime) :
    50*b k p ≤ 81*(k+2) := by
  by_cases h : p ≤ 13
  · rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hp h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have := H.large p hp (by omega)
    omega

lemma Bands.history {k : ℕ} (H : Bands k) (j : ℕ) (hj : j < k+2) :
    50*item j ≤ 81*(k+3) := by
  match j with
  | 0 => rw [item]; omega
  | 1 => rw [item]; omega
  | i+2 =>
    have hb : item (i+2) ≤ b k (selected i) :=
      recorded_le (.inr ⟨i, by omega, rfl, rfl⟩)
    have he := H.prime_cap _ (selected_prime i)
    omega

lemma E_bounds {k r : ℕ} (H : Bands k) (i : ℕ) (hi : i ∈ E k r) :
    0 < item i ∧ 50*item i ≤ 81*(k+3) ∧ 0 < item (i+1) ∧ 50*item (i+1) ≤ 81*(k+3) := by
  have := (mem_E.mp hi).1
  exact ⟨item_positive _, H.history i (by omega), item_positive _, H.history _ (by omega)⟩

lemma external_big {k : ℕ} (H : Bands k) (h : 43 ≤ selected k) :
    25*item (k+2) ≤ 18*(k+3) := by
  have h₁ := H.history k (by omega)
  have h₂ := H.history (k+1) (by omega)
  apply large_external (selected_prime k) h (by omega) (item_positive k)
    (item_positive (k+1)) (by omega) (by omega) _ (E k (selected k)) item
    (fun i ↦ item (i+1)) (fun i ↦ item (i+2)) item_injective.injOn
    (E_shift_inj _ _) _ (fun _ hi ↦ E_div hi) (E_hit k (by omega))
  · apply V_dvd_of_le
    rw [← selected_item]
  · intro i hi
    have he := E_bounds H i hi
    exact ⟨he.1, by omega, he.2.2.1, by omega⟩

end A361504Closure

namespace A361504Closure

open A361504Bounds

lemma selected_ge17 {k : ℕ} (hs : 13 < selected k) : 17 ≤ selected k := by
  by_contra! h
  have hp := selected_prime k
  generalize selected k = p at *
  interval_cases p <;> norm_num at hp

lemma external_low {k : ℕ} (H : Bands k)
    (ho : 10000*outside k < 59*(k+2))
    (he : k+2 ≤ 50000 → 10000*outside k < 58*(k+2))
    (h₁ : 17 ≤ selected k) (h₂ : selected k ≤ 23) :
    25*item (k+2) ≤ 18*(k+3) := by
  have hcount := E_le_outside k
  have hk := H.base
  apply external17 (selected_prime k) h₁ h₂ (by omega) (E k 17) (fun i ↦ item (i+2))
  · omega
  · intro hn
    have := he (by omega)
    omega
  · exact E_hit k h₁

lemma bands29 {k : ℕ} (h : 23 < selected k) (h' : selected k < 31) :
    selected k = 29 := by
  have hp := selected_prime k
  generalize selected k = p at *
  interval_cases p <;> norm_num at *

lemma bands31 {k : ℕ} (h : selected k < 43) : selected k ≤ 41 := by
  by_contra! h'
  have hp := selected_prime k
  rw [show selected k = 42 by omega] at hp
  exact absurd hp (by decide)

end A361504Closure

namespace A361504Bounds

theorem external29 {ι : Type*} {p n x : ℕ} (hp : p.Prime) (he : p = 29)
    (hn : 4001 ≤ n) (I : Finset ι) (u v labels : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 50 * u i ≤ 81 * n ∧ 0 < v i ∧ 50 * v i ≤ 81 * n)
    (div : ∀ i ∈ I, V 29 ∣ u i * v i)
    (rep : ∀ i ∈ I, ∀ j ∈ I, u i = v j → 30030 ∣ u i)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P 29, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) : 25*x ≤ 18*n := by
  by_contra! hbig
  have hc := wheel_count hp (show 29 ≤ p by omega) I labels hit hbig
  rw [value29] at hc div
  have hu := heavy29 I u v ui vi bounds div rep
  have hpb : p ≤ 29 := he.le
  have hlen := length_lb (n := n) (t := 99) hp hpb (by omega)
  have hl := pass_to_length hp hpb (by decide : 0 < 150)
    ((wheel29 _ hlen).trans (Nat.mul_le_mul_left 1000 hc))
  omega

theorem external31 {ι : Type*} {p n x : ℕ} (hp : p.Prime) (h31 : 31 ≤ p) (h41 : p ≤ 41)
    (hn : 4001 ≤ n) (I : Finset ι) (u v labels : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 50 * u i ≤ 81 * n ∧ 0 < v i ∧ 50 * v i ≤ 81 * n)
    (div : ∀ i ∈ I, V 31 ∣ u i * v i)
    (rep : ∀ i ∈ I, ∀ j ∈ I, u i = v j → 30030 ∣ u i)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P 31, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) : 25*x ≤ 18*n := by
  by_contra! hbig
  have hc := wheel_count hp h31 I labels hit hbig
  rw [value31] at hc div
  have hu := heavy31 I u v ui vi bounds div rep
  have hlen := length_lb (n := n) (t := 59) hp h41 (by omega)
  have hl := pass_to_length hp h41 (by decide : 0 < 120)
    ((wheel31 _ hlen).trans (Nat.mul_le_mul_left 1000 hc))
  omega

end A361504Bounds

namespace A361504Closure

open A361504Bounds

theorem external (k : ℕ) (H : Bands k) (hr : rough k)
    (ho : 10000*outside k < 59*(k+2))
    (he : k+2 ≤ 50000 → 10000*outside k < 58*(k+2))
    (hs : 13 < selected k) : 1000*item (k+2) ≤ 720*(k+3) := by
  have h17 := selected_ge17 hs
  have hn : 4001 ≤ k+3 := by have := H.base; omega
  suffices 25*item (k+2) ≤ 18*(k+3) by omega
  by_cases h : selected k ≤ 23
  · exact external_low H ho he h17 h
  by_cases hl : 43 ≤ selected k
  · exact external_big H hl
  by_cases h31 : 31 ≤ selected k
  · exact external31 (selected_prime k) h31 (bands31 (by omega)) hn (E k 31) item
      (fun i ↦ item (i+1)) (fun i ↦ item (i+2)) item_injective.injOn (E_shift_inj _ _)
      (E_bounds H) (fun _ hi ↦ E_div hi) (E_repeat (by decide) hr) (E_hit k h17)
  · exact external29 (selected_prime k) (bands29 (by omega) (by omega)) hn (E k 29) item
      (fun i ↦ item (i+1)) (fun i ↦ item (i+2)) item_injective.injOn (E_shift_inj _ _)
      (E_bounds H) (fun _ hi ↦ E_div hi) (E_repeat (by decide) hr) (E_hit k h17)

end A361504Closure

namespace Replay
theorem safe_offset {n m : ℕ} {s z : R} (hs : Span n m s z) (j : ℕ)
    (le : n+j ≤ m) : Safe (n+j) (step^[j] s) := by
  have h := hs.safe (n+j) (by omega) le
  rw [Nat.add_sub_cancel_left] at h
  exact h

theorem cycle_bounds (initSpan : Span 4000 3459964 (.st 3523 6385 4332 6385 6384 6347 3523 567 17) (.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827))
    (cycleSpan : Span 3459964 11096137 (.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827) (.st 12087717 17627975 12087717 17627975 17627974 17627962 9869977 1565993 63779)) :
    ∀ j : ℕ, Safe (4000+j) (step^[j] initial) := by
  have start_ok : step^[3455964] initial = seed := initSpan.eq
  have loop_ok : Moves 1 seed (step^[7636173] seed) := by
    have eq : step^[7636173] seed =
        .st 12087717 17627975 12087717 17627975 17627974 17627962 9869977 1565993 63779 :=
      cycleSpan.eq
    rw [eq]
    exact Moves.mk (a:=3769407) (b:=5495855) (c:=3769407) (d:=5495855) (e:=5495854) (f:=5495842)
      (g:=3083197) (h:=488452) (i:=19827) (a':=12087717) (b':=17627975) (by decide) (by decide)

  have first_part (j : ℕ) (hj : j ≤ 3455964) :
      Safe (4000+j) (step^[j] initial) := by
    exact safe_offset initSpan j (by omega)

  have first_cycle (j : ℕ) (hj : j < 7636173) :
      Safe (3459964+j) (step^[j] seed) := by
    exact safe_offset cycleSpan j (by omega)

  have after_start (j : ℕ) :
      Safe (3459964+j) (step^[j] seed) := by
    have h := safe_move (first_cycle (j%7636173) (Nat.mod_lt _ (by decide)))
      (repeat_cycle loop_ok (j/7636173) (j%7636173))
    rw [Nat.add_assoc, Nat.mod_add_div] at h
    exact h

  intro j
  by_cases hj : j ≤ 3455964
  · exact first_part j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hj)
  rw [Nat.add_comm 3455964 k, Function.iterate_add_apply, start_ok, show 4000 + (k + 3455964) = 3459964+k by omega]
  exact after_start k

end Replay

namespace A363594Proof
open A361504Closure

-- 13 是唯一需要单独核对的奇素数，连续的 45 和 49 之后出现 26。
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma thirteen : OMA.S_oeis_a363594.InSeq 13 := by
  have h28 := A361504Prefix.sound_run 28 0 _ A361504Prefix.base (by decide +kernel)
  have h29 := A361504Prefix.sound_run 29 0 _ A361504Prefix.base (by decide +kernel)
  have x : item 28 = 45 := h28.1.trans (by decide +kernel)
  have y : item 29 = 49 := h28.2.1.trans (by decide +kernel)
  have z : item 30 = 26 := h29.2.1.trans (by decide +kernel)
  refine ⟨31, by decide, ?_⟩
  change Odd (OMA.S_oeis_a363594.b (29+1)) ∧ Odd (OMA.S_oeis_a363594.b (28+1)) ∧
    OMA.S_oeis_a363594.b (30+1) = 2 * 13
  rw [source_item, source_item, source_item, x, y, z]
  decide

lemma from_two {i v : ℕ} (hs : selected i = 2) (he : item (i+2) = 2*v) :
    OMA.S_oeis_a363594.InSeq v := by
  have hn := (selected_spec i).2
  rw [hs] at hn
  have ho := Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega : item i * item (i+1) % 2 = 1))
  refine ⟨i+3, by omega, ?_⟩
  rw [show i+3-1 = (i+1)+1 by omega, show i+3-2 = i+1 by omega,
      source_item (i+1), source_item i, source_item (i+2)]
  exact ⟨ho.2, ho.1, he⟩

-- 所有偶数最终都会出现。若没有 3 到 13 之间的素因子，只可能由 2 选出。
lemma covered (H : ∀ j : ℕ, Bands (3998+j) ∧ rough (3998+j))
    (v : ℕ) (hv : 1 < v)
    (hf : ∀ p : ℕ, p.Prime → p ∣ v → p ≤ 13 → p = 2) :
    OMA.S_oeis_a363594.InSeq v := by
  let k := 3998 + 3*v
  obtain ⟨hband, hr⟩ := H (3*v)
  have hle : 2*v ≤ b k 2 := by
    have := hband.two.1
    unfold k
    omega
  have hm := b_covers (by omega : 0 < 2*v) (dvd_mul_right 2 v) hle
  obtain ⟨i, hi, he⟩ := mem_terms.mp hm
  match i with
  | 0 => rw [item] at he; omega
  | 1 => rw [item] at he; omega
  | i+2 =>
    apply from_two _ he
    have hp := selected_prime i
    have hd := selected_dvd i
    rw [he] at hd
    rcases hp.dvd_mul.mp hd with h2 | h
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    apply hf _ hp h
    by_contra! hgt
    have hc := hr i (by unfold k at hi; omega) hgt
    have ht : 2 ∣ (item (i+2)).gcd 30030 :=
      Nat.dvd_gcd (by rw [he]; exact dvd_mul_right 2 v) (by decide)
    rw [hc.gcd_eq_one] at ht
    exact absurd ht (by decide)

end A363594Proof


open Replay

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a363594_R1.H1 := by
  refine ⟨R, R.st, step, Safe, ⟨?_, ?_⟩, ?_⟩
  · intro a b c d e f g h i
    exact step_eq a b c d e f g h i
  · intro n a b c d e f g h i
    rfl
  · have pack {n m : ℕ} {x y : R} (le : n ≤ m)
        (h : step^[m-n] x = y ∧ ∀ j, n+j ≤ m → Safe (n+j) (step^[j] x)) : Span n m x y := by
      refine ⟨le,h.1,?_⟩
      intro i lo hi
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
      rw [Nat.add_sub_cancel_left]
      exact h.2 j hi
    rintro ⟨u, v, w⟩
    try dsimp only at u v w
    have b0 : Span 4000 3459964 (.st 3523 6385 4332 6385 6384 6347 3523 567 17) (.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827) := pack (by decide) u
    have b1 : Span 3459964 7261082 (.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827) (.st 11535425 7909767 7909767 11535415 11535440 11535425 6462443 1024740 41649) := pack (by decide) v
    have b2 : Span 7261082 11096137 (.st 11535425 7909767 7909767 11535415 11535440 11535425 6462443 1024740 41649) (.st 12087717 17627975 12087717 17627975 17627974 17627962 9869977 1565993 63779) := pack (by decide) w

    have B := follows_of_bounds (cycle_bounds b0 (glue b1 b2)) A361504Closure.external
    exact ⟨A363594Proof.thirteen, A363594Proof.covered B⟩
