import OMAStatements.S_oeis_a224898_c2
open PowerSeries Finset OMA.S_oeis_a224898_c2
open scoped PowerSeries
noncomputable section

namespace Beck224898

private theorem mem_tuples (n m : ℕ) (L : List ℕ) :
    L ∈ tuples n m ↔ L.length = m ∧ ∀ x ∈ L, x ≤ n := by
  induction m generalizing L with
  | zero => cases L <;> simp [tuples]
  | succ m ih =>
    cases L with
    | nil => simp [tuples]
    | cons a L =>
      simp [tuples, ih]
      tauto

private theorem mem_parts (s n m : ℕ) (L : List ℕ) :
    L ∈ parts s n m ↔ L.length = m ∧ gaps s L ∧ L.sum = n := by
  classical
  rw [parts, mem_filter, mem_tuples]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hl, hg, rfl⟩
    exact ⟨⟨hl, fun x hx => List.single_le_sum (fun _ _ => Nat.zero_le _) x hx⟩, hg, rfl⟩

private theorem split_card (s n m : ℕ) (h : s+2 ≤ n) :
    (parts s n (m+1)).card =
      (parts (s+2) (n-(s+2)) m).card + (parts (s+1) n (m+1)).card := by
  let A := (parts (s+2) (n-(s+2)) m).image (List.cons (s+2))
  have he : parts s n (m+1) = A ∪ parts (s+1) n (m+1) := by
    ext L
    cases L with
    | nil => simp [A, mem_parts]
    | cons a L =>
      simp [A, mem_parts, gaps]
      by_cases ha : a = s+2
      · subst a
        simp only [le_refl, true_and]
        have hs : s+1+2 > s+2 := by omega
        simp [hs.not_ge, show s+2 + L.sum = n ↔ L.sum = n-(s+2) by omega]
      · have hs : s+2 ≤ a ↔ s+1+2 ≤ a := by omega
        simp [Ne.symm ha, hs]
  have hd : Disjoint A (parts (s+1) n (m+1)) := by
    rw [Finset.disjoint_left]
    intro L hL hR
    obtain ⟨T, _, rfl⟩ := mem_image.mp hL
    have ht := ((mem_parts _ _ _ _).mp hR).2.1
    simp only [gaps] at ht
    omega
  rw [he, card_union_of_disjoint hd]
  exact congrArg (· + (parts (s+1) n (m+1)).card)
    (card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2))

private def F (s m : ℕ) : ℤ⟦X⟧ :=
  X^(m*(s+m+1)) * ∏ k ∈ range m, ray k

private theorem ray_mul (m : ℕ) : (1 - X^(m+1)) * ray m = 1 := by
  have h := (invOneSubPow ℤ 1).inv_val
  change (1 - X : ℤ⟦X⟧)^1 * (invOneSubPow ℤ 1).val = 1 at h
  rw [pow_one] at h
  have e := congrArg (expand (m+1) (by omega) (R := ℤ)) h
  simpa only [map_mul, map_sub, map_one, expand_X, ray] using e

private theorem split_F (s m : ℕ) :
    F s (m+1) = X^(s+2) * F (s+2) m + F (s+1) (m+1) := by
  have shift : F (s+1) (m+1) = X^(m+1) * F s (m+1) := by
    unfold F
    rw [← mul_assoc, ← pow_add, show m+1+(m+1)*(s+(m+1)+1) =
      (m+1)*(s+1+(m+1)+1) by ring]
  rw [shift, ← sub_eq_iff_eq_add, ← one_sub_mul]
  unfold F
  rw [prod_range_succ, ← mul_assoc (X^(s+2) : ℤ⟦X⟧), ← pow_add,
    show s+2+m*(s+2+m+1) = (m+1)*(s+(m+1)+1) by ring]
  generalize (X : ℤ⟦X⟧)^((m+1)*(s+(m+1)+1)) = t
  calc
    _ = t * (∏ k ∈ range m, ray k) * ((1-X^(m+1))*ray m) := by ring
    _ = _ := by rw [ray_mul, mul_one]

private theorem coeff_F (s n m : ℕ) :
    coeff n (F s m) = ((parts s n m).card : ℤ) := by
  induction m generalizing s n with
  | zero =>
    by_cases hn : n = 0
    · subst n
      have he : parts s 0 0 = {[]} := by
        ext L
        cases L <;> simp [mem_parts, gaps]
      simp [F, he]
    · have he : parts s n 0 = ∅ := by
        ext L
        cases L <;> simp [mem_parts, gaps, Ne.symm hn]
      simp [F, he, coeff_one, hn]
  | succ m ih =>
    induction e : n-s using Nat.strong_induction_on generalizing s with
    | h d recH =>
      by_cases h : s+2 ≤ n
      · rw [split_F, map_add, coeff_X_pow_mul', if_pos h, ih,
          recH (n-(s+1)) (by omega) (s+1) rfl, split_card s n m h, Nat.cast_add]
      · have he : parts s n (m+1) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro L hl
          rw [mem_parts] at hl
          cases L with
          | nil => simp at hl
          | cons a L =>
            simp only [gaps, List.sum_cons] at hl
            omega
        have ht : ¬ (m+1)*(s+(m+1)+1) ≤ n := by
          rw [Nat.succ_mul]
          omega
        rw [F, coeff_X_pow_mul', if_neg ht, he, card_empty, Nat.cast_zero]

end Beck224898

open Beck224898

theorem OMA.solution : type_of% @OMA.S_oeis_a224898_c2.main := by
  intro n
  rw [signedGF, coeff_mk, map_sum, countParity, countParity, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro m _
  rw [coeff_C_mul]
  have hc := coeff_F 0 n m
  simp only [F, Nat.zero_add] at hc
  rw [hc, neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
