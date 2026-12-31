import OMAStatements.S_oeis_a280850_c2

open OMA.S_oeis_a280850_c2

namespace RowProof

private def countD (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => countD n k + if k+1 ∣ n then 1 else 0

private theorem increase (n : ℕ) : Monotone (countD n) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [countD]
  split <;> omega

private theorem delta (n k : ℕ) :
    countD n k - countD n (k/2) + change (column n (k+1)) =
      countD n (k+1) - countD n ((k+1)/2) := by
  rw [countD.eq_2 n k]
  by_cases h : (k+1)%2 = 1
  · rw [show (k+1)/2 = k/2 by omega]
    by_cases a : k+1 ∣ n <;> simp [column, h, a, change]
    omega
  · have e : (k+1)/2 = k/2 + 1 := by omega
    have d : (k+1)/2 ∣ k+1 := ⟨2, by omega⟩
    rw [e, countD.eq_2 n (k/2)]
    by_cases a : k+1 ∣ n
    · have b := dvd_trans d a
      rw [e] at b
      simp [column, h, a, b, change]
    · by_cases b : (k+1)/2 ∣ n
      all_goals rw [e] at b
      all_goals simp [column, h, a, e, b, change] <;> omega

private def Safe : List Column → ℤ → Prop
  | [], w => 0 ≤ w
  | c :: cs, w => 0 ≤ w ∧ Safe cs (w + change c)

private theorem snoc (cs : List Column) (c : Column) (w : ℤ) :
    Safe (cs ++ [c]) w ↔ Safe cs w ∧ 0 ≤ w + (cs.map change).sum + change c := by
  induction cs generalizing w with
  | nil => simp [Safe]
  | cons a l ih => simp [Safe, ih, add_assoc, and_assoc]

private theorem widths (n m : ℕ) :
    Safe (columns n m) 0 ∧ ((columns n m).map change).sum = countD n m - countD n (m/2) := by
  induction m with
  | zero => simp [columns, Safe, countD]
  | succ k ih =>
    rw [show columns n (k+1) = columns n k ++ [column n (k+1)] by
      simp [columns, List.range_succ]]
    rw [snoc, List.map_append, List.sum_append, ih.2, zero_add, delta]
    have := increase n (show (k+1)/2 ≤ k+1 by omega)
    exact ⟨⟨ih.1, by omega⟩, by simpa using delta n k⟩

private def layers : ℕ → (ℤ → ℕ) → List ℕ
  | 0, _ => []
  | h+1, f => f (h+1) :: layers h f

private theorem layers_ext (h : ℕ) {f g : ℤ → ℕ}
    (he : ∀ i : ℤ, i ≤ h → f i = g i) : layers h f = layers h g := by
  induction h with
  | zero => rfl
  | succ k ih =>
    rw [layers, layers, he _ (by omega), ih (fun i hi => he i (by omega))]

private def stack (h : ℕ) (p : ℤ → ℕ) := layers h (fun i => 2 * p i - 1)

private def sizeAt (cs : List Column) (w : ℤ) (p : ℤ → ℕ) (i : ℤ) : ℕ :=
  match boundary i w cs with
  | some d => p i - d
  | none => 2 * p i - 1

private theorem skip (h : ℕ) (c : Column) (cs : List Column) (w : ℤ)
    (p q : ℤ → ℕ) (hw : (h : ℤ) ≤ w + change c)
    (hp : ∀ i : ℤ, i ≤ h → p i = q i) :
    layers h (sizeAt (c :: cs) w p) = layers h (sizeAt cs (w + change c) q) := by
  apply layers_ext
  intro i hi
  simp [sizeAt, boundary, show ¬ w + change c < i by omega, hp i hi]

private theorem left (x : ℕ) (xs : List (Bool × ℕ)) :
    rearrange ((true,x) :: xs) = x :: rearrange xs := by
  simp [rearrange]

private theorem right (x : ℕ) (xs : List (Bool × ℕ)) :
    rearrange ((false,x) :: xs) = rearrange xs ++ [x] := by
  simp [rearrange, List.append_assoc]

private theorem solve (cs : List Column) (h : ℕ) (p : ℤ → ℕ) (hs : Safe cs h) :
    (pairRow cs (stack h p)).1 = layers h (sizeAt cs h p) ∧
    rearrange (pairRow cs (stack h p)).2 = charges cs h p := by
  induction cs generalizing h p with
  | nil =>
    constructor
    · apply layers_ext
      intro i _
      simp [sizeAt, boundary]
    · rfl
  | cons c cs ih =>
    rw [Safe] at hs
    rcases c with ⟨b, _ | t⟩
    · have eq := skip h (b, none) cs h p p (by simp [change]) (by simp)
      simp only [change, add_zero] at eq hs
      obtain ⟨ha,hb⟩ := ih h p hs.2
      cases b <;> simp [pairRow, charges, change, left, right, ha, hb, eq]
    · cases b with
      | false =>
        cases h with
        | zero => simp [change] at hs; cases cs <;> simp [Safe] at hs
        | succ k =>
          have hw : (↑(k+1 : ℕ) : ℤ) + change (false, some t) = k := by
            simp [change]
          rw [hw] at hs
          obtain ⟨ha,hb⟩ := ih k p hs.2
          have eq := skip k (false, some t) cs (k+1) p p (by simp [change]) (by simp)
          have ar : (2 * p (k+1) - 1 - (2*t+1))/2 = p (k+1) - (t+1) := by omega
          simp [change] at eq
          constructor
          · rw [layers]
            simp only [Nat.cast_add, Nat.cast_one, stack, layers, pairRow, ar, eq]
            rw [show (pairRow cs (layers k (fun i => 2 * p i - 1))).1 = _ from ha]
            simp [sizeAt, boundary, change, radius]
          · simp only [Nat.cast_add, Nat.cast_one, stack, layers, pairRow, right, ar]
            unfold stack at hb
            rw [hb]
            simp [charges, change, radius]
      | true =>
        let q := Function.update p ((h : ℤ)+1) (t+1)
        have hp : ∀ i : ℤ, i ≤ h → p i = q i := by
          intro i hi
          simp [q, Function.update_of_ne (show i ≠ (h : ℤ)+1 by omega)]
        have eq := skip h (true, some t) cs h p q (by simp [change]) hp
        have st : stack (h+1) q = (2*t+1) :: stack h p := by
          unfold stack
          rw [layers]
          congr 1
          · simp [q]; omega
          · apply layers_ext
            intro i hi
            rw [hp i hi]
        obtain ⟨ha,hb⟩ := ih (h+1) q (by simpa [change] using hs.2)
        rw [st, layers] at ha
        rw [st] at hb
        simp only [Nat.cast_add, Nat.cast_one, change] at ha hb eq
        simp only [pairRow, ha, List.tail_cons, List.headD_cons, left, hb, eq]
        simp [charges, change, sizeAt, q, radius]
        cases boundary ((h : ℤ)+1) ((h : ℤ)+1) cs <;> rfl

end RowProof

theorem OMA.solution : type_of% @OMA.S_oeis_a280850_c2.main := by
  have general : ∀ n : ℕ, 1 ≤ n → rearrange (a280850 n) = a296508 n := by
    intro n _
    exact (RowProof.solve _ 0 (fun _ => 0) (RowProof.widths n (peaks n)).1).2
  refine ⟨general, ?_⟩
  rw [← general 75 (by decide)]
  decide +kernel
