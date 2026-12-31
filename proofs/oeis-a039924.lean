import OMAStatements.S_oeis_a039924
-- Credit: @LordMike. Shortened from the proof by @cole-dexter.
open Finset


namespace OMA.A039924Aux

open OMA.S_oeis_a039924
open scoped Classical

noncomputable def F (n k : ℕ) : Finset (Finset ℕ) :=
  ((Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S)).filter (fun S => S.card = k)

lemma sub_of_part {n : ℕ} {S : Finset ℕ} (h : IsDiff2Partition n S) : S ⊆ Icc 1 n := by
  intro x hx
  rw [mem_Icc]
  refine ⟨h.1 x hx, ?_⟩
  rw [← h.2.1]
  exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx

lemma mem_F {n k : ℕ} {S : Finset ℕ} : S ∈ F n k ↔ IsDiff2Partition n S ∧ S.card = k := by
  simp only [F, mem_filter, mem_powerset]
  grind [sub_of_part]

lemma sum_img (T : Finset ℕ) (c : ℕ) : (T.image (· + c)).sum id = T.sum id + T.card * c := by
  rw [sum_image (fun a _ b _ h => by simpa using h)]
  simp [sum_add_distrib]

lemma card_img (T : Finset ℕ) (c : ℕ) : (T.image (· + c)).card = T.card :=
  card_image_of_injective _ (add_left_injective c)

lemma img_sub_add (S : Finset ℕ) (c : ℕ) (h : ∀ x ∈ S, c ≤ x) :
    (S.image (· - c)).image (· + c) = S := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := S)]
  exact image_congr fun x hx => Nat.sub_add_cancel (h x hx)

lemma img_add_sub (T : Finset ℕ) (c : ℕ) : (T.image (· + c)).image (· - c) = T := by aesop

lemma card_not1 (m k : ℕ) : ((F (m + k) k).filter (fun S => 1 ∉ S)).card = (F m k).card := by
  apply card_nbij' (fun S => S.image (· - 1)) (fun T => T.image (· + 1))
  · intro S hS
    simp only [mem_coe, mem_filter, mem_F] at hS
    obtain ⟨⟨⟨h1, hsum, hgap⟩, hcard⟩, hn1⟩ := hS
    have hge : ∀ x ∈ S, 1 ≤ x := h1
    have hS' := img_sub_add S 1 hge
    simp only [mem_coe, mem_F]
    set T := S.image (· - 1)
    have hc : T.card = k := by grind
    have hs : T.sum id + T.card * 1 = m + k := by rw [← sum_img, hS', hsum]
    refine ⟨⟨?_, ?_, ?_⟩, hc⟩
    · grind
    · omega
    · grind
  · intro T hT
    simp only [mem_coe, mem_F] at hT
    obtain ⟨⟨h1, hsum, hgap⟩, hcard⟩ := hT
    simp only [mem_coe, mem_filter, mem_F]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · simp
    · rw [sum_img, hsum, hcard]; ring
    · grind
    · rw [card_img, hcard]
    · grind
  · intro S hS
    simp only [mem_coe, mem_filter, mem_F] at hS
    exact img_sub_add S 1 hS.1.1.1
  · intro T _
    exact img_add_sub T 1

lemma card_1 (m j : ℕ) :
    ((F (m + (2 * j + 1)) (j + 1)).filter (fun S => 1 ∈ S)).card = (F m j).card := by
  apply card_nbij' (fun S => (S.erase 1).image (· - 2)) (fun T => insert 1 (T.image (· + 2)))
  · intro S hS
    simp only [mem_coe, mem_filter, mem_F] at hS
    obtain ⟨⟨⟨h1, hsum, hgap⟩, hcard⟩, hn1⟩ := hS
    have hge : ∀ x ∈ S.erase 1, 3 ≤ x := by grind
    have hS' := img_sub_add (S.erase 1) 2 (fun x hx => le_trans (by norm_num) (hge x hx))
    simp only [mem_coe, mem_F]
    set T := (S.erase 1).image (· - 2)
    have hc : T.card = j := by grind
    have hs : T.sum id + T.card * 2 + 1 = m + (2 * j + 1) := by
      rw [← sum_img, hS', ← hsum, ← sum_erase_add S id hn1]; rfl
    refine ⟨⟨?_, ?_, ?_⟩, hc⟩
    · grind
    · rw [hc] at hs; omega
    · grind
  · intro T hT
    simp only [mem_coe, mem_F] at hT
    obtain ⟨⟨h1, hsum, hgap⟩, hcard⟩ := hT
    have hn : (1 : ℕ) ∉ T.image (· + 2) := by simp
    simp only [mem_coe, mem_filter, mem_F]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, mem_insert_self _ _⟩
    · simp
    · rw [sum_insert hn, sum_img, hsum, hcard]; simp; ring
    · grind
    · rw [card_insert_of_notMem hn, card_img, hcard]
  · intro S hS
    simp only [mem_coe, mem_filter, mem_F] at hS
    obtain ⟨⟨⟨h1, hsum, hgap⟩, hcard⟩, hn1⟩ := hS
    have hge : ∀ x ∈ S.erase 1, 2 ≤ x := by grind
    simp only
    rw [img_sub_add _ 2 hge, insert_erase hn1]
  · intro T _
    have hn : (1 : ℕ) ∉ T.image (· + 2) := by simp
    simp only
    aesop

lemma bound_not1 {n k : ℕ} {S : Finset ℕ} (hS : S ∈ F n k) : k ≤ n := by
  rw [mem_F] at hS
  obtain ⟨⟨h1, hsum, _⟩, hcard⟩ := hS
  have := card_nsmul_le_sum S id 1 h1
  simp at this hsum
  omega

lemma bound_1 {n j : ℕ} {S : Finset ℕ} (hS : S ∈ F n (j + 1)) (h : 1 ∈ S) : 2 * j + 1 ≤ n := by
  rw [mem_F] at hS
  obtain ⟨⟨h1, hsum, _⟩, hcard⟩ := hS
  have hge : ∀ x ∈ S.erase 1, 2 ≤ x := by grind
  have := card_nsmul_le_sum (S.erase 1) id 2 hge
  rw [card_erase_of_mem h, hcard] at this
  have h2 := sum_erase_add S id h
  simp at this h2 hsum
  omega

lemma recF (n j : ℕ) : ((F n (j + 1)).card : ℤ) =
    (if j + 1 ≤ n then ((F (n - (j + 1)) (j + 1)).card : ℤ) else 0) +
    (if 2 * j + 1 ≤ n then ((F (n - (2 * j + 1)) j).card : ℤ) else 0) := by
  rw [← card_filter_add_card_filter_not (s := F n (j + 1)) (fun S => 1 ∈ S)]
  push_cast
  rw [add_comm]
  congr 1
  · split
    next h => simpa [Nat.sub_add_cancel h] using congrArg Int.ofNat (card_not1 (n-(j+1)) (j+1))
    next h => exact_mod_cast card_eq_zero.mpr (filter_eq_empty_iff.mpr fun S hS => absurd (bound_not1 hS) h)
  · split
    next h => simpa [Nat.sub_add_cancel h] using congrArg Int.ofNat (card_1 (n-(2*j+1)) j)
    next h => exact_mod_cast card_eq_zero.mpr (filter_eq_empty_iff.mpr fun S hS h1 => h (bound_1 hS h1))

lemma F_zero (n : ℕ) : ((F n 0).card : ℤ) = if n = 0 then 1 else 0 := by
  have : F n 0 = if n = 0 then {∅} else ∅ := by
    ext S
    split <;> by_cases he : S = ∅ <;>
      simp_all [mem_F, card_eq_zero, IsDiff2Partition, eq_comm]
  rw [this]
  split_ifs <;> simp

open PowerSeries in
theorem key (G : ℕ → PowerSeries ℤ)
    (hG : ∀ k : ℕ, (∏ i ∈ Icc 1 k, (1 - X ^ i)) * G k = 1) :
    ∀ n k : ℕ, ((F n k).card : ℤ) = coeff n (X ^ (k ^ 2) * G k) := by
  have hG0 : G 0 = 1 := by simpa using hG 0
  have hrec : ∀ j, G j = (1 - X ^ (j + 1)) * G (j + 1) := by
    intro j
    have h := hG (j+1)
    rw [prod_Icc_succ_top (by omega), mul_assoc] at h
    exact left_inv_eq_right_inv (by rw [mul_comm, hG]) h
  have hH : ∀ j, X ^ ((j + 1) ^ 2) * G (j + 1) =
      X ^ (2 * j + 1) * (X ^ (j ^ 2) * G j) +
      X ^ (j + 1) * (X ^ ((j + 1) ^ 2) * G (j + 1)) := by
    intro j
    rw [hrec j]
    have : (j + 1) ^ 2 = 2 * j + 1 + j ^ 2 := by ring
    rw [this, pow_add]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    cases k with
    | zero =>
      rw [F_zero, hG0]
      simp [coeff_one]
    | succ j =>
      rw [recF, hH j, map_add, coeff_X_pow_mul' _ (2 * j + 1) n,
        coeff_X_pow_mul' _ (j + 1) n, add_comm]
      congr 1
      · grind
      · grind

end OMA.A039924Aux

open OMA.S_oeis_a039924 in
theorem OMA.solution : type_of% @OMA.S_oeis_a039924.main := by
  classical
  intro G hG n
  have hk := OMA.A039924Aux.key G hG n
  simp_rw [← hk]
  set P := (Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S) with hP
  have e1 : a286041 n = (P.filter (fun S => Even S.card)).card := by
    rw [a286041, hP, filter_filter]
  have e2 : a286316 n = (P.filter (fun S => ¬ Even S.card)).card := by
    simp [a286316, P, filter_filter, Nat.not_even_iff_odd]
  have e3 : ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((OMA.A039924Aux.F n k).card : ℤ) =
      ∑ S ∈ P, (-1 : ℤ) ^ S.card := by
    rw [← sum_fiberwise_of_maps_to (g := card) (t := range (n + 1))]
    · apply sum_congr rfl
      intro k _
      rw [sum_congr rfl (g := fun _ => (-1 : ℤ) ^ k)]
      · rw [sum_const, nsmul_eq_mul, mul_comm]
        rfl
      · grind
    · intro S hS
      rw [mem_range, Nat.lt_succ_iff]
      have := card_le_card (mem_powerset.mp (mem_filter.mp hS).1)
      simpa using this
  rw [e3, e1, e2, ← sum_filter_add_sum_filter_not P (fun S => Even S.card)]
  have hev : ∀ S ∈ P.filter (fun S => Even S.card), (-1 : ℤ) ^ S.card = 1 := by simp_all
  have hod : ∀ S ∈ P.filter (fun S => ¬ Even S.card), (-1 : ℤ) ^ S.card = -1 := by simp_all
  rw [sum_congr rfl hev, sum_congr rfl hod]
  simp
  ring

-- The statement statements/oeis-a039924.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
