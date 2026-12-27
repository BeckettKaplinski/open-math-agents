import OMAStatements.S_oeis_a222777
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a222777

open OMA.S_oeis_a222777

private def nextCard (a : ℕ) : ℕ := if a = 0 then 1 else 2

private def stepRight (b na j : ℕ) (f : ℕ → ℕ → ℕ → ℤ) : ℤ :=
  ((j - b : ℕ) : ℤ) * f j (nextCard b) na + if j < 7 then f (j + 1) (nextCard b) na else 0

private def F : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 1
  | n + 1, k, a, b =>
      ((k - a : ℕ) : ℤ) * stepRight b (nextCard a) k (F n) +
        if k < 7 then stepRight b (nextCard a) (k + 1) (F n) else 0

private lemma remember_lt {c k : ℕ} {l : List ℕ} (hc : c < k) (hl : ∀ x ∈ l, x < k) :
    ∀ x ∈ remember c l, x < k := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hc
  · exact hl x (List.mem_of_mem_take hx)

private lemma remember_card {c : ℕ} {l : List ℕ} (hc : c ∉ l.toFinset) :
    (remember c l).toFinset.card = nextCard l.toFinset.card := by
  cases l with
  | nil => simp [remember, nextCard]
  | cons a t =>
    have hca : c ≠ a := fun h => hc (by simp [h])
    simp [remember, nextCard, hca]

private lemma choices_const {k : ℕ} {blocked : List ℕ} {f : ℕ → ℕ → ℤ} {g : ℕ → ℤ}
    (hb : ∀ x ∈ blocked, x < k)
    (h1 : ∀ c ∈ Finset.range k \ blocked.toFinset, f c k = g k)
    (h2 : k < 7 → f k (k + 1) = g (k + 1)) :
    choices k blocked f =
      ((k - blocked.toFinset.card : ℕ) : ℤ) * g k + if k < 7 then g (k + 1) else 0 := by
  have hsub : blocked.toFinset ⊆ Finset.range k := fun x hx =>
    Finset.mem_range.mpr (hb x (List.mem_toFinset.mp hx))
  unfold choices
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_sdiff_of_subset hsub,
    Finset.card_range, nsmul_eq_mul]
  split_ifs with hk
  · rw [h2 hk]
  · rfl

private lemma rows_eq_F (n : ℕ) :
    ∀ k left right, (∀ x ∈ left, x < k) → (∀ x ∈ right, x < k) →
      rows n k left right = F n k left.toFinset.card right.toFinset.card := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro k left right hl hr
    have hinner : ∀ j c, c < j → c ∉ left.toFinset → (∀ x ∈ left, x < j) → (∀ x ∈ right, x < j) →
        choices j right (fun e l => rows n l (remember e right) (remember c left)) =
          stepRight right.toFinset.card (nextCard left.toFinset.card) j (F n) := by
      intro j c hcj hcnm hlj hrj
      refine choices_const
        (g := fun l => F n l (nextCard right.toFinset.card) (nextCard left.toFinset.card))
        hrj (fun e he => ?_) (fun _ => ?_)
      all_goals
        rw [ih, remember_card, remember_card]
        all_goals simp only [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset] at *
        all_goals first | (apply remember_lt <;> grind) | grind
    simp only [rows, F]
    refine choices_const
      (g := fun j => stepRight right.toFinset.card (nextCard left.toFinset.card) j (F n)) hl
      (fun c hc => hinner k c (Finset.mem_range.mp (Finset.mem_sdiff.mp hc).1)
        (Finset.mem_sdiff.mp hc).2 hl hr)
      (fun _ => hinner (k + 1) k (Nat.lt_succ_self k)
        (fun h => Nat.lt_irrefl k (hl k (List.mem_toFinset.mp h)))
        (fun x hx => Nat.lt_succ_of_lt (hl x hx)) (fun x hx => Nat.lt_succ_of_lt (hr x hx)))

private lemma F_all (n : ℕ) :
    F n 7 2 2 = 25 ^ n ∧ F n 6 2 2 = 25 ^ n ∧ 2 * F n 5 2 2 = 9 ^ n + 25 ^ n ∧
    6 * F n 4 2 2 = 2 * 4 ^ n + 3 * 9 ^ n + 25 ^ n ∧
    24 * F n 3 2 2 = 9 + 8 * 4 ^ n + 6 * 9 ^ n + 25 ^ n := by
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    obtain ⟨h7, h6, h5, h4, h3⟩ := ih
    simp only [F, stepRight, nextCard, pow_succ]
    norm_num
    split_ands <;> linarith

private lemma four_mul_coeff (t : ℕ) :
    4 * coeff (t + 3) = 9 + 32 * 4 ^ t + 60 * 9 ^ t + 35 * 25 ^ t := by
  have hc : coeff (t + 3) = F (t + 3) 0 0 0 := by
    simpa [coeff] using rows_eq_F (t + 3) 0 [] [] (by simp) (by simp)
  have hstart : F (t + 3) 0 0 0 = 6 * F t 3 2 2 + 18 * F t 4 2 2 + 9 * F t 5 2 2 + F t 6 2 2 := by
    simp [F, stepRight, nextCard]; ring
  obtain ⟨_, h6, h5, h4, h3⟩ := F_all t
  linarith

end OMA.P_oeis_a222777

theorem OMA.solution : type_of% @OMA.S_oeis_a222777.main := by
  open OMA.S_oeis_a222777 OMA.P_oeis_a222777 in
  refine ⟨fun m => ?_, fun t => ?_⟩
  · by_cases hm : m ≤ 6
    · have e (k) : coeff (k + 1) = F (k + 1) 0 0 0 := by
        simpa [coeff] using rows_eq_F (k+1) 0 [] [] (by simp) (by simp)
      interval_cases m <;> norm_num [shift, numerator, e, coeff.eq_1, F, stepRight, nextCard]
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 7 := ⟨m - 7, by omega⟩
      have hnum : numerator (t + 7) = 0 := by cases t <;> rfl
      have h0 := four_mul_coeff t; have h1 := four_mul_coeff (t + 1)
      have h2 := four_mul_coeff (t + 2); have h3 := four_mul_coeff (t + 3)
      have h4 := four_mul_coeff (t + 4)
      simp [hnum, shift]
      simp only [pow_succ] at h1 h2 h3 h4
      linarith
  · rw [four_mul_coeff]
    norm_num [pow_add, pow_mul]
    ring
