import OMAStatements.S_arxiv_2307_00545_c2

open OMA.S_arxiv_2307_00545_c2 MvPolynomial
open scoped BigOperators

private noncomputable def bump : MvPolynomial (Fin 3) ℝ :=
  X 0 * X 1 * (1 - (X 0 + X 1 + X 2))

private theorem qform : Q 3 = (X 0 : MvPolynomial (Fin 3) ℝ) * (X 0 + X 1) *
    (X 0 + X 1 + X 2) := by
  have h0 : Finset.univ.filter (fun l : Fin 3 => l ≤ 0) = {0} := by decide
  have h1 : Finset.univ.filter (fun l : Fin 3 => l ≤ 1) = {0, 1} := by decide
  have h2 : Finset.univ.filter (fun l : Fin 3 => l ≤ 2) = {0, 1, 2} := by decide
  unfold Q
  rw [Fin.prod_univ_three, h0, h1, h2]
  simp [Finset.sum_insert, add_assoc, mul_assoc]

private theorem bound (p : Fin 3 → ℝ) (hp : p ∈ Dom 3) :
    ∀ n : ℕ, 1 ≤ n → eval p (Q 3 + bump) ≤ renewal 3 p n := by
  obtain ⟨hp, hs⟩ := hp
  let a := p 0
  let b := p 1
  let c := p 2
  let s := a + b + c
  let t := 1 - s
  let q₂ := a * (a + b)
  let q := q₂ * s
  let e := a * b * t
  have hsum : ∑ i : Fin 3, p i = s := by rw [Fin.sum_univ_three]
  have ha : 0 ≤ a := hp 0
  have hb : 0 ≤ b := hp 1
  have hc : 0 ≤ c := hp 2
  rw [hsum] at hs
  have ht : 0 ≤ t := sub_nonneg.mpr hs
  have ha' : a ≤ 1 := by dsimp [s] at hs; linarith
  have hb' : b ≤ 1 := by dsimp [s] at hs; linarith
  have hab : a + b ≤ 1 := by dsimp [s] at hs; linarith
  have ht' : t ≤ 1 - a := by dsimp [t, s]; linarith
  have hq₂ : 0 ≤ q₂ := mul_nonneg ha (add_nonneg ha hb)
  have hq₂a : q₂ ≤ a := by simpa [q₂] using mul_le_mul_of_nonneg_left hab ha
  have hq : q ≤ q₂ := by simpa [q] using mul_le_mul_of_nonneg_left hs hq₂
  have hqa : q ≤ a := hq.trans hq₂a
  have he : 0 ≤ e := mul_nonneg (mul_nonneg ha hb) ht
  have habb : a * b ≤ b := by simpa using mul_le_mul_of_nonneg_right ha' hb
  have he₁ : e ≤ a * t := by
    exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hb' ha) ht
  have h₁ : q + e ≤ a := by
    have h := mul_le_mul_of_nonneg_right hq₂a (show 0 ≤ s by dsimp [s]; linarith)
    dsimp [q, t] at *
    linarith
  have he₂ : e ≤ b * (1 - a) :=
    (mul_le_mul_of_nonneg_right habb ht).trans (mul_le_mul_of_nonneg_left ht' hb)
  have h₂ : q + e ≤ a * a + b := by
    dsimp [q₂] at hq
    linarith
  have he₃ : e ≤ a * b * (1 - a) :=
    mul_le_mul_of_nonneg_left ht' (mul_nonneg ha hb)
  have h₃ : q + e ≤ a * (a * a + b) + b * a + c := by
    have hB := mul_le_mul_of_nonneg_left hq₂a hb
    have hC := mul_le_mul_of_nonneg_left (hq₂a.trans ha') hc
    dsimp [q, s, q₂] at hB hC ⊢
    linarith
  have h₄ : q + e ≤ a * (a * (a * a + b) + b * a + c) + b * (a * a + b) + c * a + t := by
    have hA := mul_le_mul_of_nonneg_left h₃ ha
    have hB := mul_le_mul_of_nonneg_left h₂ hb
    have hC := mul_le_mul_of_nonneg_left h₁ hc
    have hD : t * (q + e) ≤ t := by
      simpa using mul_le_mul_of_nonneg_left (h₁.trans ha') ht
    linear_combination hA + hB + hC + hD
  have m0 : mass 3 p 0 = a := by simp [mass, a]
  have m1 : mass 3 p 1 = b := by simp [mass, b]
  have m2 : mass 3 p 2 = c := by simp [mass, c]
  have m3 : mass 3 p 3 = t := by simp [mass, hsum, t]
  have mz (i : ℕ) (hi : 3 < i) : mass 3 p i = 0 := by
    simp [mass, show ¬ i < 3 by omega, show i ≠ 3 by omega]
  have ev : eval p (Q 3 + bump) = q + e := by simp [qform, bump, q, q₂, e, t, s, a, b, c]
  rw [ev]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      simpa [renewal, Fin.sum_univ_succ, m0] using h₁
    | 2 =>
      simpa [renewal, Fin.sum_univ_succ, m0, m1, add_assoc] using h₂
    | 3 =>
      simpa [renewal, Fin.sum_univ_succ, m0, m1, m2, add_assoc] using h₃
    | 4 =>
      simpa [renewal, Fin.sum_univ_succ, m0, m1, m2, m3, add_assoc] using h₄
    | k + 5 =>
      rw [show k + 5 = (k + 4) + 1 by omega, renewal]
      have hm (i : ℕ) : 0 ≤ mass 3 p i := by
        unfold mass
        split
        · exact hp _
        · split
          · simpa [hsum, t] using ht
          · exact le_rfl
      have hmass : ∑ i : Fin (k + 4 + 1), mass 3 p i = 1 := by
        simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, m0, m1, m2, m3]
        have hz : ∀ i : Fin k, mass 3 p (i.val + 1 + 1 + 1 + 1 + 1) = 0 :=
          fun i => mz _ (by omega)
        simp only [hz, mz 4 (by decide), Finset.sum_const_zero, add_zero]
        dsimp [t, s]
        ring
      calc
        q + e = ∑ i : Fin (k + 4 + 1), mass 3 p i * (q + e) := by
          rw [← Finset.sum_mul, hmass, one_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : (i : ℕ) ≤ 3
          · exact mul_le_mul_of_nonneg_left (ih _ (by omega) (by omega)) (hm _)
          · simp [mz (i : ℕ) (by omega)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_00545_c2.main) := by
  intro h
  have hm := (h 4 (by decide)).1
  change IsMaximalIn 3 (ClassA 3) (Q 3) at hm
  have hd (P R : MvPolynomial (Fin 3) ℝ) (m n : ℕ)
      (hp : P.totalDegree ≤ m) (hr : R.totalDegree ≤ n) :
      (P * R).totalDegree ≤ m + n :=
    (totalDegree_mul P R).trans (Nat.add_le_add hp hr)
  have hx (i : Fin 3) : (X i : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by simp
  have hsum (P R : MvPolynomial (Fin 3) ℝ)
      (hp : P.totalDegree ≤ 1) (hr : R.totalDegree ≤ 1) :
      (P + R).totalDegree ≤ 1 :=
    (totalDegree_add P R).trans (max_le hp hr)
  have hs := hsum _ _ (hx 0) (hx 1)
  have hs' := hsum _ _ hs (hx 2)
  have ht : (1 - (X 0 + X 1 + X 2) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact hsum _ _ (by simp) (by simpa only [totalDegree_neg] using hs')
  have hc : ClassA 3 (Q 3 + bump) := by
    refine ⟨(totalDegree_add _ _).trans (max_le ?_ ?_), fun p hp => bound p hp⟩
    · rw [qform]
      exact hd _ _ 2 1 (hd _ _ 1 1 (hx 0) hs) hs'
    · exact hd _ _ 2 1 (hd _ _ 1 1 (hx 0) (hx 1)) ht
  have hle : LeOn 3 (Q 3) (Q 3 + bump) := by
    rintro p ⟨hp, hs⟩
    rw [Fin.sum_univ_three] at hs
    simp only [map_add, le_add_iff_nonneg_right, bump, map_mul, eval_X, map_sub, map_one]
    exact mul_nonneg (mul_nonneg (hp 0) (hp 1)) (sub_nonneg.mpr hs)
  have heq := hm.2 _ hc hle
  have hev := congrArg (eval (fun _ : Fin 3 => (1 / 4 : ℝ))) heq
  norm_num [bump, map_add, map_mul, eval_X, map_sub, map_one] at hev
