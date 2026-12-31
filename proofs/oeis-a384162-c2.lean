import OMAStatements.S_oeis_a384162_c2

open OMA.S_oeis_a384162_c2

namespace MarkedRuns

lemma sum_flatMap {α : Type*} [AddMonoid α] {β : Type*}
    (l : List β) (f : β → List α) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

def weight (c : ℕ) (r : ℤ) : List ℕ → ℤ
  | [] => r
  | d :: ds => if c = d then weight c (r + 1) ds else r * weight d 1 ds

def slope (q : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => slope q k + (q - 1) * (slope q k + offset q k)
where
  offset (q : ℤ) : ℕ → ℤ
    | 0 => 0
    | k + 1 => slope q k + offset q k

open slope (offset)

def total (q k c : ℕ) (r : ℤ) : ℤ :=
  ((words q k).map (weight c r)).sum

lemma total_eq (q k c : ℕ) (hc : c < q) (r : ℤ) :
    total q k c r = r * slope q k + offset q k := by
  induction k generalizing c r with
  | zero => simp [total, words, weight, slope, offset]
  | succ k ih =>
    unfold total
    rw [words]
    simp only [List.map_flatMap, MarkedRuns.sum_flatMap, List.map_map, Function.comp_def]
    change ((List.range q).map (fun d =>
      ((words q k).map (fun w => weight c r (d :: w))).sum)).sum = _
    have h (d : ℕ) (hd : d ∈ List.range q) :
        ((words q k).map (fun w => weight c r (d :: w))).sum =
          (if c = d then slope q k + offset q k else 0) +
          (if c = d then r * slope q k else r * (slope q k + offset q k)) := by
      by_cases e : c = d
      · subst d
        simp only [weight, eq_self, if_true]
        change total q k c (r + 1) = _
        rw [ih c hc]
        ring
      · simp only [weight, e, if_false, zero_add]
        rw [List.sum_map_mul_left (words q k) (weight d 1) r]
        change r * total q k d 1 = _
        rw [ih d (List.mem_range.mp hd), one_mul]
    rw [List.map_congr_left h]
    change (∑ d ∈ Finset.range q, _) = _
    have hc' : c ∈ Finset.range q := Finset.mem_range.mpr hc
    rw [← Finset.sum_erase_add _ _ hc']
    simp only [eq_self, if_true]
    have hrest : ∀ d ∈ (Finset.range q).erase c, c ≠ d :=
      fun d hd e => (Finset.mem_erase.mp hd).1 e.symm
    rw [Finset.sum_congr rfl (g := fun _ => r * (slope q k + offset q k))
      (fun d hd => by simp [hrest d hd])]
    rw [Finset.sum_const, Finset.card_erase_of_mem hc', Finset.card_range]
    simp only [nsmul_eq_mul, slope, offset, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    ring

def prodRuns (gs : List (List ℕ)) : ℤ := (gs.map fun g => (g.length : ℤ)).prod

lemma loop_eq (w : List ℕ) (c : ℕ) (run : List ℕ) (gs : List (List ℕ)) :
    prodRuns (List.splitBy.loop (· == ·) w c run gs) =
      weight c ((run.length : ℤ) + 1) w * prodRuns gs := by
  induction w generalizing c run gs with
  | nil =>
    simp [List.splitBy.loop, weight, prodRuns, List.map_reverse, List.prod_reverse, mul_comm]
  | cons d ds ih =>
    by_cases e : c = d
    · subst d
      simp [List.splitBy.loop, weight, ih, Nat.cast_succ, add_assoc]
    · rw [List.splitBy.loop, beq_eq_false_iff_ne.mpr e]
      simp only []
      rw [ih]
      simp [weight, e, prodRuns, Nat.cast_succ]
      ring

lemma markings_eq (c : ℕ) (w : List ℕ) :
    (markings (c :: w) : ℤ) = weight c 1 w := by
  simpa [markings, List.splitBy, prodRuns, Function.comp_def] using
    loop_eq w c [] []

lemma one_total (q k c : ℕ) (hc : c < q) :
    total q k c 1 = scaledU ((q : ℤ) + 1) k := by
  rw [total_eq q k c hc, one_mul]
  suffices ∀ k, slope q k + offset q k = scaledU ((q : ℤ) + 1) k by exact this k
  intro j
  induction j using Nat.twoStepInduction with
  | zero => simp [slope, offset, scaledU]
  | one => simp [slope, offset, scaledU]
  | more j hj hj1 =>
    rw [scaledU, ← hj, ← hj1]
    simp only [slope, offset]
    ring

end MarkedRuns

theorem OMA.solution : type_of% @OMA.S_oeis_a384162_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold markedWords
  rw [words, List.map_flatMap, MarkedRuns.sum_flatMap, Nat.cast_list_sum]
  simp only [List.map_map, Function.comp_def, Nat.cast_list_sum, MarkedRuns.markings_eq]
  change ((List.range (k + 1)).map (fun c => MarkedRuns.total (k + 1) k c 1)).sum = _
  rw [List.map_congr_left (fun c hc => MarkedRuns.one_total _ _ _ (List.mem_range.mp hc))]
  simp [companion, Nat.cast_succ, add_assoc]
