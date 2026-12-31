import OMAStatements.S_mo_374341_c2

open OMA.S_mo_374341_c2
namespace Construction
noncomputable section

def drop {k : ℕ} (x : Fin (k+1) → ℕ) : Fin k → ℕ := fun i => x i.castSucc

def q (n : ℕ) : ℝ := (1/2 : ℝ) ^ (n-1)

def step (D : ℝ) (k : ℕ) (n : ℕ) (z : ℝ) : ℝ :=
  if n = 0 then z else
    k + 1 + ((k + 1) - q n * (k + 1 - z / D)) / D

def F (D : ℝ) : {k : ℕ} → (Fin k → ℕ) → ℝ
  | 0, _ => 0
  | k+1, x => step D k (x (Fin.last k)) (F D (drop x))

variable {D : ℝ} {k a b : ℕ}

lemma qp (a : ℕ) : 0 < q a := by unfold q; positivity
lemma qu (a : ℕ) : q a ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma half (ha : 0 < a) (hab : a < b) : q b ≤ q a * (1/2) := by
  unfold q
  rw [← pow_succ]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma dp (h : (k : ℝ) + 2 ≤ D) : 0 < D := by linarith [Nat.cast_nonneg (α := ℝ) k]

lemma room (h : (k : ℝ) + 2 ≤ D) {z : ℝ} (hz : z < k + (1 : ℝ)) :
    z / D < 1 ∧ z / D < ((k : ℝ)+1)/2 := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  constructor
  · exact (div_lt_one (dp h)).2 (by linarith)
  · apply (div_lt_iff₀ (dp h)).2
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ)+1 by linarith) (show 0 ≤ D-2 by linarith)]

lemma band (h : (k : ℝ) + 2 ≤ D) {z : ℝ} (hz : 0 ≤ z ∧ z < k + (1 : ℝ))
    (ha : a ≠ 0) : k + (1 : ℝ) ≤ step D k a z ∧ step D k a z < k + (1 : ℝ) + 1 := by
  rw [step, if_neg ha]
  have hD := dp h
  have ht : 0 < (k : ℝ)+1-z/D := by
    linarith [(room h hz.2).2, Nat.cast_nonneg (α := ℝ) k]
  constructor
  · apply le_add_of_nonneg_right
    apply div_nonneg _ hD.le
    have := mul_le_mul_of_nonneg_right (qu a) ht.le
    linarith [div_nonneg hz.1 hD.le]
  · apply add_lt_add_right
    exact (div_lt_one hD).2 (by linarith [mul_pos (qp a) ht])

lemma bounds (h : (k : ℝ) + 2 ≤ D) (x : Fin k → ℕ) :
    (0 ≤ F D x ∧ F D x < k + (1 : ℝ)) ∧
    ((mx x : ℝ) ≤ F D x ∧ F D x < (mx x : ℝ) + 1) := by
  induction k with
  | zero => simp [F, mx]
  | succ k ih =>
    push_cast at h ⊢
    have hk : (k : ℝ)+2 ≤ D := by linarith
    obtain ⟨h₁,h₂⟩ := ih hk (drop x)
    rw [F, mx]
    by_cases e : x (Fin.last k) = 0
    · rw [if_pos e, step, if_pos e]
      exact ⟨⟨h₁.1, by linarith [h₁.2]⟩, h₂⟩
    · rw [if_neg e, Nat.cast_add, Nat.cast_one]
      have H := band hk h₁ e
      exact ⟨⟨le_trans (by positivity) H.1, H.2⟩, H⟩

lemma increasing (h : (k : ℝ) + 2 ≤ D) (a : ℕ) : StrictMono (step D k a) := by
  intro z w hw
  by_cases e : a = 0
  · simp [step, e, hw]
  have hd := dp h
  simp only [step, if_neg e]
  exact add_lt_add_right (div_lt_div_of_pos_right
    (sub_lt_sub_left (mul_lt_mul_of_pos_left
      (sub_lt_sub_left (div_lt_div_of_pos_right hw hd) _) (qp a)) _) hd) _

lemma separate (h : (k : ℝ) + 2 ≤ D) {z w : ℝ}
    (hz : 0 ≤ z ∧ z < k + (1 : ℝ)) (hw : 0 ≤ w ∧ w < k + (1 : ℝ))
    (hab : a < b) : step D k a z < step D k b w := by
  have hb := Nat.ne_of_gt (Nat.zero_lt_of_lt hab)
  by_cases e : a = 0
  · rw [step, if_pos e]
    exact hz.2.trans_le (band h hw hb).1
  simp only [step, if_neg e, if_neg hb]
  have H := mul_le_mul_of_nonneg_right (half (Nat.pos_of_ne_zero e) hab)
    (show 0 ≤ (k : ℝ)+1 by positivity)
  have L := mul_lt_mul_of_pos_left (room h hz.2).2 (qp a)
  have R := mul_nonneg (qp b).le (div_nonneg hw.1 (dp h).le)
  exact add_lt_add_right (div_lt_div_of_pos_right (sub_lt_sub_left (by linarith) _) (dp h)) _

lemma ordered (h : (k : ℝ) + 2 ≤ D) (x y : Fin k → ℕ) (s : Succ x y) : F D y < F D x := by
  induction k with
  | zero => exact Fin.elim0 s.choose
  | succ k ih =>
    push_cast at h
    have hk : (k : ℝ)+2 ≤ D := by linarith
    rw [F, F]
    obtain ⟨i, hi, he⟩ := s
    cases i using Fin.lastCases with
    | last => exact separate hk (bounds hk (drop y)).1 (bounds hk (drop x)).1 hi
    | cast i =>
      rw [he _ (Fin.castSucc_lt_last i)]
      exact increasing hk _ (ih hk _ _ ⟨i, hi, fun j hj =>
        he j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)⟩)

lemma atLast (x : Fin (k+1) → ℕ) (i : Fin k) (n : ℕ) :
    addAt x i.castSucc n (Fin.last k) = x (Fin.last k) := by
  simp [addAt, (Fin.castSucc_lt_last i).ne']

lemma dropLow (x : Fin (k+1) → ℕ) (i : Fin k) (n : ℕ) :
    drop (addAt x i.castSucc n) = addAt (drop x) i n := by
  funext j
  simp [drop, addAt]

lemma low (x : Fin (k+1) → ℕ) (i : Fin k) (n : ℕ) :
    F D (addAt x i.castSucc n) =
      step D k (x (Fin.last k)) (F D (addAt (drop x) i n)) := by
  rw [F, atLast, dropLow]

lemma high (x : Fin (k+1) → ℕ) (n : ℕ) (e : x (Fin.last k) = 0) :
    F D (addAt x (Fin.last k) n) = step D k n (F D (drop x)) := by
  have E : drop (addAt x (Fin.last k) n) = drop x := by
    funext i
    simp [drop, addAt, (Fin.castSucc_lt_last i).ne]
  rw [F, E]
  simp [addAt, e]

lemma origin (D : ℝ) (k : ℕ) : F D (0 : Fin k → ℕ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [F]
    exact ih

lemma unitVal (D : ℝ) (i : Fin k) :
    F D (addAt 0 i 1) = (i.val : ℝ) + 1 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.lastCases with
    | last =>
      rw [high _ _ rfl, show drop (0 : Fin (k+1) → ℕ) = 0 from rfl, origin]
      simp [step, q]
    | cast i =>
      rw [low]
      exact ih i

def scale (D : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else q n / D / D

lemma scaleBounds (h : (k : ℝ) + 2 ≤ D) (n : ℕ) :
    0 ≤ scale D n ∧ scale D n ≤ 1 := by
  have hd : 1 ≤ D := by linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold scale
  split
  · norm_num
  · exact ⟨div_nonneg (div_nonneg (qp n).le (dp h).le) (dp h).le,
      (div_le_self (div_nonneg (qp n).le (dp h).le) hd).trans
        ((div_le_self (qp n).le hd).trans (qu n))⟩

lemma diff (D : ℝ) (k n : ℕ) (u v : ℝ) :
    step D k n u - step D k n v = scale D n * (u-v) := by
  by_cases e : n = 0 <;> simp [step, scale, e]; ring

lemma gap (ha : 0 < a) (hab : a < b) : 0 ≤ q a - q b := by
  linarith [half ha hab, qp a]

lemma jump (ha : 0 < a) (hab : a < b) (D : ℝ) (k : ℕ) (z : ℝ) :
    step D k b z - step D k a z = (q a - q b) * (k+1-z/D) / D := by
  simp only [step, if_neg ha.ne', if_neg (ha.trans hab).ne']
  ring

lemma upper (h : (k : ℝ)+2 ≤ D) (x : Fin k → ℕ) (i : Fin k) (hi : x i = 0)
    (ha : 0 < a) (hab : a < b) :
    F D (addAt x i b) - F D (addAt x i a) ≤ (q a - q b) * k / D := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    push_cast at h ⊢
    have hk : (k : ℝ)+2 ≤ D := by linarith
    have hd := dp hk
    have hg := gap ha hab
    cases i using Fin.lastCases with
    | last =>
      rw [high x _ hi, high x _ hi, jump ha hab]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_self _ (div_nonneg (bounds hk (drop x)).1.1 hd.le)) hg) hd.le
    | cast i =>
      rw [low, low, diff]
      obtain ⟨hs,ht⟩ := scaleBounds hk (x (Fin.last k))
      exact (mul_le_mul_of_nonneg_left (ih hk (drop x) i hi) hs).trans
        ((mul_le_of_le_one_left (by positivity) ht).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hg) hd.le))

lemma common (h : (k : ℝ)+2 ≤ D) (x : Fin k → ℕ) (i j : Fin k) (ij : i < j)
    (d : ℕ) (hd : 0 < d) : F D (addAt x i d) - F D x < F D (addAt x j d) - F D x := by
  apply sub_lt_sub_right
  apply ordered h
  refine ⟨j, ?_, ?_⟩
  · simp [addAt, ij.ne', hd]
  · intro l hl
    simp [addAt, hl.ne', (ij.trans hl).ne']

lemma compareLines (h : (k : ℝ)+2 ≤ D) (x : Fin k → ℕ) (i j : Fin k) (ij : i < j)
    (hi : x i = 0) (hj : x j = 0) (a b : ℕ) (hab : a < b) :
    F D (addAt x i b) - F D (addAt x i a) ≤ F D (addAt x j b) - F D (addAt x j a) := by
  by_cases e : a = 0
  · subst a
    have z (l : Fin k) : addAt x l 0 = x := by ext; simp [addAt]
    rw [z, z]
    exact (common h x i j ij b hab).le
  have ha := Nat.pos_of_ne_zero e
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    push_cast at h
    have hk : (k : ℝ)+2 ≤ D := by linarith
    cases i using Fin.lastCases with
    | last => exact False.elim ((Fin.le_last j).not_gt ij)
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        rw [low, low, hj, high x _ hj, high x _ hj, jump ha hab]
        have H := upper hk (drop x) i hi ha hab
        have R := (room hk (bounds hk (drop x)).1.2).1
        exact H.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (gap ha hab)) (dp hk).le)
      | cast j =>
        rw [low, low, low, low, diff, diff]
        exact mul_le_mul_of_nonneg_left
          (ih hk (drop x) i j (Fin.castSucc_lt_castSucc_iff.mp ij) hi hj)
          (scaleBounds hk _).1

end
end Construction

open Construction in
theorem OMA.solution : type_of% @OMA.S_mo_374341_c2.main := by
  intro K
  let D : ℝ := (K : ℝ) + 2
  have h : (K : ℝ) + 2 ≤ D := le_rfl
  exact ⟨F D, fun x => (bounds h x).1, origin D K, fun x => (bounds h x).2,
    unitVal D, ordered h, common h, compareLines h⟩
