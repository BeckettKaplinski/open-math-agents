import OMAStatements.S_oeis_a233331_c2

namespace OMA.S_oeis_a233331_c2

open Finset PowerSeries

/- 先按四元群的轨道分组求和。每个轨道的稳定子大小之和为 4。 -/

private def weight (p : Candidate) : ℕ :=
  1 + (if halfTurn p = p then 1 else 0) + (if mirror p = p then 1 else 0) +
    (if halfTurn (mirror p) = p then 1 else 0)

private lemma invariant {p q : Candidate} (h : q ∈ fourImages p) :
    fourImages q = fourImages p ∧ weight q = weight p := by
  simp only [fourImages, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · ext x
      simp [fourImages, halfTurn, mirror, or_assoc, or_comm, or_left_comm]
    · simp [weight, halfTurn, mirror, Prod.ext_iff, eq_comm, and_comm]

private lemma mass (p : Candidate) : ∑ q ∈ fourImages p, weight q = 4 := by
  rw [sum_const_nat (fun q h => (invariant h).2)]
  have h₁ : halfTurn p = mirror p ↔ halfTurn (mirror p) = p := by
    simp [halfTurn, mirror, Prod.ext_iff, eq_comm, and_comm]
  have h₂ : halfTurn p = halfTurn (mirror p) ↔ mirror p = p := by
    simp [halfTurn, mirror, Prod.ext_iff, eq_comm, and_comm]
  have h₃ : mirror p = halfTurn (mirror p) ↔ halfTurn p = p := by
    simp [halfTurn, mirror, Prod.ext_iff, eq_comm, and_comm]
  simp only [fourImages, weight, card_insert_eq_ite, mem_insert, mem_singleton, card_singleton,
    h₁, h₂, h₃, eq_comm (a := p)]
  split_ifs <;> first | rfl | grind [halfTurn, mirror, Prod.swap]

private lemma closed {n k : ℕ} {p q : Candidate}
    (hp : p ∈ cores n k) (hq : q ∈ fourImages p) : q ∈ cores n k := by
  simp only [fourImages, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    simp [cores, halfTurn, mirror] at * <;> omega

private lemma burnside (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) :
    4 * T n k = (cores n k).card +
      ((cores n k).filter fun p => halfTurn p = p).card +
      ((cores n k).filter fun p => mirror p = p).card +
      ((cores n k).filter fun p => halfTurn (mirror p) = p).card := by
  have h : ∑ p ∈ cores n k, weight p = ((cores n k).image fourImages).card * 4 := by
    rw [← sum_fiberwise_of_maps_to
      (fun p hp => mem_image_of_mem fourImages hp) weight]
    apply sum_const_nat
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    have he : ((cores n k).filter fun q => fourImages q = fourImages p) = fourImages p := by
      ext q
      rw [mem_filter]
      constructor
      · rintro ⟨_,he⟩
        rw [← he]
        simp [fourImages]
      · intro hq
        exact ⟨closed hp hq, (invariant hq).1⟩
    rw [he, mass]
  have ho : orbit n k = fourImages := by funext p; simp [orbit, hn.ne']
  rw [T, if_pos ⟨hk, hn.le⟩, ho, mul_comm, ← h]
  simp only [weight, sum_add_distrib, sum_boole, sum_const, smul_eq_mul, mul_one, Nat.cast_id]

/- 在边长为 m+1 的整数点方阵中切去一个角。 -/

private def box (t m : ℕ) := Icc t m ×ˢ Icc t m

private def triangle (h : ℕ) :=
  (range h ×ˢ range h).filter fun p => p.1 + p.2 < h

private def cut (m k t : ℕ) :=
  (box t m).filter fun p => p.1 + p.2 ≤ m + k

private lemma box_card (t m : ℕ) : (box t m).card = (m+1-t)^2 := by
  simp [box, Nat.card_Icc, sq]

private lemma triangle_card (h : ℕ) : (triangle h).card * 2 = h * (h+1) := by
  have e : (triangle h).card = ∑ i ∈ range h, (h-i) := by
    rw [← Nat.cast_id (triangle h).card, triangle, ← sum_boole (R := ℕ), sum_product]
    apply sum_congr rfl
    intro i _
    have hi : ((range h).filter fun j => i + j < h) = range (h-i) := by
      ext j
      simp
      omega
    simp only [sum_boole, hi, card_range, Nat.cast_id]
  rw [e, mul_two]
  conv_lhs => lhs; rw [← sum_range_reflect (fun i => h-i) h]
  rw [← sum_add_distrib]
  simpa using (sum_const_nat (s := range h) (m := h+1)
    (f := fun i => h - (h - 1 - i) + (h-i)) (by
      intro i hi
      have := mem_range.mp hi
      omega))

private lemma cut_card (m k t : ℕ) (ht : t ≤ k) :
    (cut m k t).card + (triangle (m-k)).card = (m+1-t)^2 := by
  have e : ((box t m).filter fun p => ¬p.1+p.2 ≤ m+k).card = (triangle (m-k)).card := by
    apply card_nbij' (fun p => (m-p.1, m-p.2)) (fun p => (m-p.1, m-p.2))
    all_goals
      rintro ⟨a,b⟩ hp
      simp [box, triangle] at *
      omega
  rw [← e, cut, card_filter_add_card_filter_not, box_card]

/- 先对两个 (n-k) 角分别计数，再容斥排除两个 k 角的重叠。
若某个小角不合法，其两侧坐标之和小于 k-2，另外两坐标可自由选取。 -/

private def base (m k : ℕ) := cut m k 0 ×ˢ cut m k 0
private def badA (m k : ℕ) := (base m k).filter fun p => p.1.2 + p.2.1 < k-2
private def badB (m k : ℕ) := (base m k).filter fun p => p.2.2 + p.1.1 < k-2

private def cross (p : Candidate) : Candidate := ((p.1.2,p.2.1),(p.2.2,p.1.1))
private def uncross (p : Candidate) : Candidate := ((p.2.2,p.1.1),(p.1.2,p.2.1))

private lemma count_all (m k : ℕ) (hm : k ≤ m) :
    (cores (m+2) k).card + 2 * ((triangle (k-2)).card * (m+1)^2) =
      (cut m k 0).card^2 + (triangle (k-2)).card^2 := by
  have ha : (badA m k).card = (triangle (k-2) ×ˢ box 0 m).card := by
    apply card_nbij' cross uncross
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
      simp only [mem_coe, mem_product, mem_filter, mem_range, mem_Icc, badA, base, cut, box, triangle, cross] at hp ⊢
      omega
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
      simp only [mem_coe, mem_product, mem_filter, mem_range, mem_Icc, badA, base, cut, box, triangle, uncross] at hp ⊢
      omega
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have hb : (badB m k).card = (box 0 m ×ˢ triangle (k-2)).card := by
    apply card_nbij' cross uncross
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
      simp only [mem_coe, mem_product, mem_filter, mem_range, mem_Icc, badB, base, cut, box, triangle, cross] at hp ⊢
      omega
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
      simp only [mem_coe, mem_product, mem_filter, mem_range, mem_Icc, badB, base, cut, box, triangle, uncross] at hp ⊢
      omega
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have hi : (badA m k ∩ badB m k).card = (triangle (k-2) ×ˢ triangle (k-2)).card := by
    apply card_nbij' cross uncross
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
      simp only [mem_coe, mem_inter, mem_product, mem_filter, mem_range, mem_Icc, badA, badB, base, cut, box, triangle, cross] at hp ⊢
      omega
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
      simp only [mem_coe, mem_inter, mem_product, mem_filter, mem_range, mem_Icc, badA, badB, base, cut, box, triangle, uncross] at hp ⊢
      omega
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have he : cores (m+2) k = base m k \ (badA m k ∪ badB m k) := by
    ext p
    simp [cores, badA, badB, base, cut, box]
    omega
  have hs : badA m k ∪ badB m k ⊆ base m k :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hd := card_sdiff_add_card_eq_card hs
  have hu := card_union_add_card_inter (badA m k) (badB m k)
  rw [hi, ha, hb, card_product, card_product, card_product, box_card, Nat.sub_zero,
    mul_comm ((m+1)^2)] at hu
  rw [he, two_mul, sq (cut m k 0).card, sq (triangle _).card]
  have hc : (base m k).card = (cut m k 0).card * (cut m k 0).card := card_product _ _
  omega

/- 三个非恒等变换的固定点，各由两个自由坐标确定。 -/
private lemma count_half (m k : ℕ) (hm : k ≤ m) :
    ((cores (m+2) k).filter fun p => halfTurn p = p).card +
      (triangle (k-2)).card = (cut m k 0).card := by
  have hs : triangle (k-2) ⊆ cut m k 0 := by
    rintro ⟨a,b⟩ hp
    simp [triangle, cut, box] at hp ⊢
    omega
  rw [← card_sdiff_add_card_eq_card hs]
  congr 1
  apply card_nbij' Prod.fst (fun p => (p,p))
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
    simp [cores, halfTurn, triangle, cut, box] at hp ⊢
    omega
  · rintro ⟨a,b⟩ hp
    simp [cores, halfTurn, triangle, cut, box] at hp ⊢
    omega
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
    have hh := (mem_filter.mp hp).2
    simp [halfTurn] at hh ⊢
    omega
  · exact fun _ _ => rfl

private lemma count_mirror (m k : ℕ) (hm : k ≤ m) :
    ((cores (m+2) k).filter fun p => mirror p = p).card +
      (triangle (k-2)).card = ((m+2+k)/2)^2 := by
  have hs : triangle (k-2) ⊆ box 0 ((m+k)/2) := by
    rintro ⟨a,b⟩ hp
    simp [triangle, box] at hp ⊢
    omega
  have he : ((m+2+k)/2)^2 = (box 0 ((m+k)/2)).card := by
    rw [box_card, show (m+2+k)/2 = (m+k)/2+1-0 by omega]
  rw [he, ← card_sdiff_add_card_eq_card hs]
  congr 1
  apply card_nbij' (fun p => (p.1.1,p.2.1)) (fun p => ((p.1,p.1),(p.2,p.2)))
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
    simp [cores, mirror, triangle, box] at hp ⊢
    omega
  · rintro ⟨a,b⟩ hp
    simp [cores, mirror, triangle, box] at hp ⊢
    omega
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
    have hh := (mem_filter.mp hp).2
    simp [mirror] at hh ⊢
    omega
  · exact fun _ _ => rfl

private lemma count_other (m k : ℕ) :
    ((cores (m+2) k).filter fun p => halfTurn (mirror p) = p).card =
      (cut m k ((k-1)/2)).card := by
  apply card_nbij' Prod.fst (fun p => (p,p.swap))
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
    simp [cores, halfTurn, mirror, cut, box] at hp ⊢
    omega
  · rintro ⟨a,b⟩ hp
    simp [cores, halfTurn, mirror, cut, box] at hp ⊢
    omega
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
    have hh := (mem_filter.mp hp).2
    simp [halfTurn, mirror] at hh ⊢
    omega
  · exact fun _ _ => rfl

/- 合并四种计数。唯一涉及 n 的取整项为 ⌊(n+k)/2⌋ 的平方。 -/
private def shape (k : ℕ) (x r : ℚ) : ℚ :=
  let q : ℚ := (triangle (k-2)).card
  let t : ℚ := ((k-1)/2 : ℕ)
  let u := (x-2-k)*(x-1-k)/2
  let p := (x-1)^2-u
  (p^2 + q^2 - 2*(q*(x-1)^2) + (p-q) + (r^2-q) + ((x-1-t)^2-u))/4

private def value (k n : ℕ) := shape k n ((n+k)/2 : ℕ)

private lemma count_large (k n : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) :
    (T n k : ℚ) = value k n := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  have hm : k ≤ m := by omega
  have hb := burnside (m+2) k hk hn
  rw [count_other] at hb
  have ha := count_all m k hm
  have hr := count_half m k hm
  have hs := count_mirror m k hm
  have hc := cut_card m k 0 (Nat.zero_le _)
  have ht := cut_card m k ((k-1)/2) (by omega)
  have hu := triangle_card (m-k)
  have hm' : (k-1)/2 ≤ m+1 := by omega
  simp only [Nat.sub_zero] at hc
  have hq := congrArg (Nat.cast : ℕ → ℚ) hb
  have hA := congrArg (Nat.cast : ℕ → ℚ) ha
  have hR := congrArg (Nat.cast : ℕ → ℚ) hr
  have hS := congrArg (Nat.cast : ℕ → ℚ) hs
  have hC := congrArg (Nat.cast : ℕ → ℚ) hc
  have hT := congrArg (Nat.cast : ℕ → ℚ) ht
  have hU := congrArg (Nat.cast : ℕ → ℚ) hu
  push_cast [Nat.cast_sub hm, Nat.cast_sub hm'] at hq hA hR hS hC hT hU
  have hP : ((cut m k 0).card : ℚ) = ((m:ℚ)+1)^2 -
      ((m:ℚ)-k)*(m+1-k)/2 := by
    linear_combination hC - hU / 2
  rw [hP] at hA hR
  unfold value shape
  dsimp only
  push_cast
  linear_combination (hq + hA + hR + hS + hT - hU / 2) / 4

private lemma count_first (n : ℕ) : (T n 1 : ℚ) = value 1 n := by
  by_cases hn : 2 * 1 < n
  · exact count_large 1 n le_rfl hn
  have h₀ : T 0 1 = 0 := by decide
  have h₁ : T 1 1 = 0 := by decide
  have h₂ : T 2 1 = 1 := by decide
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl <;>
    norm_num [h₀, h₁, h₂, value, shape, triangle]

/- 同一奇偶类中每前进两行，取整后的参数增加 1。
代入分母的七阶差分时，两类的常数余项也相消。 -/
private lemma recurrence (k n : ℕ) :
    value k (n+7) - 3*value k (n+6) + value k (n+5) + 5*value k (n+4) -
      5*value k (n+3) - value k (n+2) + 3*value k (n+1) - value k n = 0 := by
  unfold value
  rw [show (n+7+k)/2 = (n+1+k)/2 + 3 by omega,
      show (n+6+k)/2 = (n+k)/2 + 3 by omega,
      show (n+5+k)/2 = (n+1+k)/2 + 2 by omega,
      show (n+4+k)/2 = (n+k)/2 + 2 by omega,
      show (n+3+k)/2 = (n+1+k)/2 + 1 by omega,
      show (n+2+k)/2 = (n+k)/2 + 1 by omega]
  push_cast
  unfold shape
  ring

private lemma den_coeff (f : PowerSeries ℚ) (d : ℕ) :
    coeff d (f * denominator) =
      coeff d f - 3*(if 1 ≤ d then coeff (d-1) f else 0) +
      (if 2 ≤ d then coeff (d-2) f else 0) +
      5*(if 3 ≤ d then coeff (d-3) f else 0) -
      5*(if 4 ≤ d then coeff (d-4) f else 0) -
      (if 5 ≤ d then coeff (d-5) f else 0) +
      3*(if 6 ≤ d then coeff (d-6) f else 0) -
      (if 7 ≤ d then coeff (d-7) f else 0) := by
  have e : f * denominator =
      f - (3:ℕ) • (f*X^1) + f*X^2 + (5:ℕ) • (f*X^3) -
      (5:ℕ) • (f*X^4) - f*X^5 + (3:ℕ) • (f*X^6) - f*X^7 := by
    simp only [denominator, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [e]
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow']
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

private lemma high_coeff (k n : ℕ) (hk : 1 ≤ k) (h : k = 1 ∨ 2*k < n) :
    coeff (n+7) (column k * denominator) = 0 := by
  have he : ∀ i, n ≤ i → (T i k : ℚ) = value k i := by
    intro i hi
    rcases h with rfl | hn
    · exact count_first i
    · exact count_large k i hk (by omega)
  rw [den_coeff]
  simp only [column, coeff_mk, if_pos (show 1 ≤ n+7 by omega),
    if_pos (show 2 ≤ n+7 by omega), if_pos (show 3 ≤ n+7 by omega),
    if_pos (show 4 ≤ n+7 by omega), if_pos (show 5 ≤ n+7 by omega),
    if_pos (show 6 ≤ n+7 by omega), if_pos (show 7 ≤ n+7 by omega)]
  simp only [show n+7-1 = n+6 by omega, show n+7-2 = n+5 by omega,
    show n+7-3 = n+4 by omega, show n+7-4 = n+3 by omega,
    show n+7-5 = n+2 by omega, show n+7-6 = n+1 by omega, Nat.add_sub_cancel]
  simp (disch := omega) only [he]
  exact recurrence k n

private lemma first_series :
    column 1 * denominator = X^2 * (1 + 4*X + X^2) := by
  have e : (X^2 * (1 + 4*X + X^2) : PowerSeries ℚ) = X^2 + (4:ℕ) • X^3 + X^4 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [e]
  ext d
  simp only [map_add, map_nsmul, coeff_X_pow]
  by_cases hd : 7 ≤ d
  · obtain ⟨n,rfl⟩ : ∃ n, d = n+7 := ⟨d-7, by omega⟩
    rw [high_coeff 1 n le_rfl (Or.inl rfl)]
    simp [show n+7 ≠ 2 by omega, show n+7 ≠ 3 by omega, show n+7 ≠ 4 by omega]
  · rw [den_coeff]
    simp only [column, coeff_mk, count_first]
    interval_cases d <;> norm_num [value, shape, triangle]

private lemma first_offset (i : ℕ) : (T (i+2) 1 : ℚ) = A233329 i := by
  have h : column 1 = ((1 + 4*X + X^2) * denominator⁻¹) * X^2 := by
    calc
      column 1 = column 1 * (denominator * denominator⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ (by simp [denominator]), mul_one]
      _ = _ := by rw [← mul_assoc, first_series]; ring
  have e := congrArg (coeff (i+2)) h
  rw [coeff_mul_X_pow] at e
  simpa only [column, coeff_mk, A233329] using e

private lemma all_columns (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : Polynomial ℚ, column k * denominator = (G : PowerSeries ℚ) := by
  refine ⟨trunc (2*k+8) (column k * denominator), ?_⟩
  ext d
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · obtain ⟨n,rfl⟩ : ∃ n, d = n+7 := ⟨d-7, by omega⟩
    exact high_coeff k n hk (Or.inr (by omega))

end OMA.S_oeis_a233331_c2

open OMA.S_oeis_a233331_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a233331_c2.main :=
  ⟨first_series, first_offset, all_columns⟩
