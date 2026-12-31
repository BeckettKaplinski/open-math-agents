import OMAReductions.R_g_pac_learn_dfa_uniform_R1

-- Credit: @iKzN
/-!
Weigh every hit by one and every miss by two. The total weight factors
over sample positions. Two binomial terms already give a factor two
of decay per block of 2a positions, all in natural numbers.
-/

open Finset
open scoped Classical

private lemma first_two_terms (x e n : ℕ) :
    (x + n * e) * x ^ n ≤ x * (x + e) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ (x + n * e) * x ^ n * (x + e) := by
        nlinarith [Nat.zero_le (n * e * e * x ^ n)]
      _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_right (x + e) ih

private lemma decay {x e h j m : ℕ} (hx : 0 < x) (he : x ≤ h * e) (hm : h * j ≤ m) :
    2 ^ j * x ^ m ≤ (x + e) ^ m := by
  have step : 2 * x ^ h ≤ (x + e) ^ h := by
    apply Nat.le_of_mul_le_mul_left _ hx
    calc
      x * (2 * x ^ h) = (x + x) * x ^ h := by ring
      _ ≤ (x + h * e) * x ^ h := Nat.mul_le_mul_right _ (Nat.add_le_add_left he _)
      _ ≤ _ := first_two_terms x e h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left step j) (Nat.pow_le_pow_left (by omega) r)

theorem OMA.solution : OMA.R_g_pac_learn_dfa_uniform_R1.H1 := by
  intro X _ E m a j l he hm
  let w (x : X) : ℕ := if x ∈ E then 1 else 2
  let T := univ.filter fun S : Fin m → X => (univ.filter fun i => S i ∈ E).card ≤ l
  let A := ∑ x, w x
  have hA : A + E.card = 2 * Fintype.card X := by
    have hu : (univ.filter fun x => x ∈ E) = E := by ext; simp
    have hc := card_filter_add_card_filter_not (s := univ) (fun x => x ∈ E)
    rw [hu, card_univ] at hc
    simp only [A, w, sum_ite, hu, sum_const, smul_eq_mul]
    omega
  have hpos : 0 < A := by
    have := card_le_univ E
    by_contra! h
    have hz : E.card = 0 := by omega
    simp [hz] at he
  have hprod (S : Fin m → X) (hs : S ∈ T) :
      2 ^ m ≤ 2 ^ l * ∏ i, w (S i) := by
    have hc := card_filter_add_card_filter_not (s := univ) (fun i => S i ∈ E)
    rw [card_univ, Fintype.card_fin] at hc
    have hl := (mem_filter.mp hs).2
    simp only [w, prod_ite, prod_const, one_pow, one_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : 2 ^ m * T.card ≤ 2 ^ l * A ^ m := by
    calc
      _ = ∑ _S ∈ T, (2:ℕ) ^ m := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ T, 2 ^ l * ∏ i, w (S i) := sum_le_sum hprod
      _ ≤ ∑ S : Fin m → X, 2 ^ l * ∏ i, w (S i) :=
        sum_le_sum_of_subset (subset_univ _)
      _ = _ := by rw [← mul_sum, ← Fintype.sum_pow]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^m by positivity)
  change 2 ^ m * (2 ^ j * T.card) ≤ _
  calc
    _ = 2 ^ j * (2 ^ m * T.card) := by ring
    _ ≤ 2 ^ j * (2 ^ l * A ^ m) := Nat.mul_le_mul_left _ hc
    _ = 2 ^ (j + l) * A ^ m := by rw [pow_add, mul_assoc]
    _ ≤ (A + E.card) ^ m := decay hpos (by rw [mul_assoc]; omega) hm
    _ = _ := by rw [hA, mul_pow]
