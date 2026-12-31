import OMAReductions.R_CollatzConjecture_collatz_conjecture_R6_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R6.H2.R1.H2
-- Credit: @GusEllerm

open Finset

private def cStep (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def cWeight (x : ℕ) : ℚ :=
  if x % 2 = 0 then 1 / 2 else 3 / 2

private def cOp (f : ℕ → ℚ) (x : ℕ) : ℚ :=
  cWeight x * f (cStep x)

private lemma cWeight_pos (x : ℕ) : 0 < cWeight x := by
  unfold cWeight; split_ifs <;> norm_num

private lemma cOp_iterate (k : ℕ) :
    ∀ (f : ℕ → ℚ) (x : ℕ), (cOp^[k] f) x = (∏ j ∈ range k, cWeight (cStep^[j] x)) * f (cStep^[k] x) := by
  induction k with
  | zero => intro f x; simp
  | succ k ih =>
    intro f x
    rw [Function.iterate_succ_apply, ih (cOp f) x, cOp, ← mul_assoc, ← Finset.prod_range_succ,
      Function.iterate_succ_apply']

private lemma cStep_ge (x : ℕ) : cWeight x * (x : ℚ) ≤ (cStep x : ℚ) := by
  unfold cStep cWeight
  split_ifs with h
  · have hx : 2 * (x / 2) = x := by omega
    have hq : (2 : ℚ) * ((x / 2 : ℕ) : ℚ) = (x : ℚ) := by exact_mod_cast hx
    linarith
  · have hx : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
    have hq : (2 : ℚ) * (((3 * x + 1) / 2 : ℕ) : ℚ) = 3 * (x : ℚ) + 1 := by exact_mod_cast hx
    linarith

private lemma cStep_gt_of_odd {x : ℕ} (hx : x % 2 ≠ 0) :
    cWeight x * (x : ℚ) < (cStep x : ℚ) := by
  unfold cStep cWeight
  rw [if_neg hx, if_neg hx]
  have h : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
  have hq : (2 : ℚ) * (((3 * x + 1) / 2 : ℕ) : ℚ) = 3 * (x : ℚ) + 1 := by exact_mod_cast h
  linarith

private lemma cStep_iter_ge (k x : ℕ) :
    (∏ j ∈ range k, cWeight (cStep^[j] x)) * (x : ℚ) ≤ (cStep^[k] x : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Function.iterate_succ_apply', mul_comm _ (cWeight _), mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (cWeight_pos _).le).trans (cStep_ge _)

private lemma cStep_iter_gt_of_odd {k x j : ℕ} (hj : j < k) (hodd : (cStep^[j] x) % 2 ≠ 0) :
    (∏ i ∈ range k, cWeight (cStep^[i] x)) * (x : ℚ) < (cStep^[k] x : ℚ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Finset.prod_range_succ, Function.iterate_succ_apply', mul_comm _ (cWeight _), mul_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact (mul_lt_mul_of_pos_left (ih hlt) (cWeight_pos _)).trans_le (cStep_ge _)
    · exact (mul_le_mul_of_nonneg_left (cStep_iter_ge j x) (cWeight_pos _).le).trans_lt
        (cStep_gt_of_odd hodd)

private lemma cStep_cycle_prod_lt_one {b L : ℕ} (hb : 0 < b) (hL : 0 < L)
    (hcyc : cStep^[L] b = b) :
    (∏ j ∈ range L, cWeight (cStep^[j] b)) < 1 := by
  have hodd : ∃ j < L, (cStep^[j] b) % 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hle : ∀ k, 1 ≤ k → k ≤ L → cStep^[k] b < b := by
      intro k hk1 hkL
      induction k with
      | zero => omega
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hev : (cStep^[k] b) % 2 = 0 := hall k (by omega)
        have hstep : cStep (cStep^[k] b) = (cStep^[k] b) / 2 := by simp [cStep, hev]
        rw [hstep]
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp; omega
        · have := ih hkpos (by omega)
          omega
    have := hle L hL le_rfl
    omega
  obtain ⟨j, hj, hjodd⟩ := hodd
  have hlt := cStep_iter_gt_of_odd hj hjodd
  rw [hcyc] at hlt
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  nlinarith

private lemma cStep_mul_period {b L : ℕ} (hcyc : cStep^[L] b = b) (m : ℕ) :
    cStep^[m * L] b = b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hcyc]

private lemma cWeight_prod_mul_period {b L : ℕ} (hcyc : cStep^[L] b = b) (m : ℕ) :
    (∏ j ∈ range (m * L), cWeight (cStep^[j] b)) =
      (∏ j ∈ range L, cWeight (cStep^[j] b)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Nat.add_comm, Function.iterate_add_apply, cStep_mul_period hcyc]

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R6_H2_R1.H2 := by
  classical
  intro b hb _
  change ∃ C : ℕ, 0 < C ∧ ∀ K : ℕ,
    (b : ℚ) * ∑ k ∈ range K, (cOp^[k] (fun x => if x = b then 1 else 0)) b ≤ C
  by_cases hex : ∃ L : ℕ, 0 < L ∧ cStep^[L] b = b
  · let L := Nat.find hex
    have hLspec : 0 < L ∧ cStep^[L] b = b := Nat.find_spec hex
    have hLpos : 0 < L := hLspec.1
    have hLcyc : cStep^[L] b = b := hLspec.2
    let r : ℚ := ∏ j ∈ range L, cWeight (cStep^[j] b)
    have hr0 : 0 ≤ r := Finset.prod_nonneg fun j _ => (cWeight_pos _).le
    have hr1 : r < 1 := cStep_cycle_prod_lt_one hb hLpos hLcyc
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    refine ⟨Nat.ceil ((b : ℚ) / (1 - r)) + 1, by omega, fun K => ?_⟩
    have hsum_le : ∑ k ∈ range K, (cOp^[k] (fun x => if x = b then 1 else 0)) b ≤
        ∑ m ∈ range K, r ^ m := by
      have hterm : ∀ k : ℕ, (cOp^[k] (fun x => if x = b then 1 else 0)) b =
          if L ∣ k then r ^ (k / L) else 0 := by
        intro k
        rw [cOp_iterate]
        by_cases hdiv : L ∣ k
        · obtain ⟨m, rfl⟩ := hdiv
          rw [if_pos (dvd_mul_right L m), Nat.mul_div_cancel_left m hLpos,
            Nat.mul_comm L m, cStep_mul_period hLcyc, if_pos rfl, mul_one,
            cWeight_prod_mul_period hLcyc]
        · rw [if_neg hdiv]
          have hne : cStep^[k] b ≠ b := by
            intro heq
            have hrem : k % L ≠ 0 := fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0)
            have hlt : k % L < L := Nat.mod_lt k hLpos
            have hmin := Nat.find_min hex hlt
            apply hmin
            refine ⟨Nat.pos_of_ne_zero hrem, ?_⟩
            have hdecomp : k = k % L + (k / L) * L := by
              rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
            rw [hdecomp, Function.iterate_add_apply, cStep_mul_period hLcyc] at heq
            exact heq
          rw [if_neg hne, mul_zero]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      let img := ((range K).filter (fun k => L ∣ k)).image (fun k => k / L)
      have hinj : Set.InjOn (fun k => k / L) ((range K).filter (fun k => L ∣ k)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        obtain ⟨a, rfl⟩ := hx.2
        obtain ⟨c, rfl⟩ := hy.2
        dsimp only at hxy
        rw [Nat.mul_div_cancel_left _ hLpos, Nat.mul_div_cancel_left _ hLpos] at hxy
        rw [hxy]
      have hsub : img ⊆ range K := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self k L) hk.1)
      calc ∑ k ∈ (range K).filter (fun k => L ∣ k), r ^ (k / L)
          = ∑ m ∈ img, r ^ m := (Finset.sum_image (f := fun m => r ^ m) hinj).symm
        _ ≤ ∑ m ∈ range K, r ^ m := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
            pow_nonneg hr0 m
    have hgeom : ∑ m ∈ range K, r ^ m ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne]
      have h1 : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        field_simp [h1mr.ne', (sub_ne_zero.mpr hr1.ne)]; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 K]) h1mr.le
    have hbq : (0 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb.le
    have hmul : (b : ℚ) * ∑ k ∈ range K, (cOp^[k] (fun x => if x = b then 1 else 0)) b ≤
        (b : ℚ) / (1 - r) := by
      calc (b : ℚ) * ∑ k ∈ range K, (cOp^[k] (fun x => if x = b then 1 else 0)) b
          ≤ (b : ℚ) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (hsum_le.trans hgeom) hbq
        _ = (b : ℚ) / (1 - r) := by ring
    have hceil : (b : ℚ) / (1 - r) ≤ (Nat.ceil ((b : ℚ) / (1 - r)) : ℚ) := Nat.le_ceil _
    push_cast
    linarith
  · refine ⟨b, hb, fun K => ?_⟩
    have hsum : ∑ k ∈ range K, (cOp^[k] (fun x => if x = b then 1 else 0)) b ≤ 1 := by
      cases K with
      | zero => simp
      | succ K =>
        rw [Finset.sum_range_succ']
        have hzero : ∑ k ∈ range K, (cOp^[k + 1] (fun x => if x = b then 1 else 0)) b = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [cOp_iterate]
          have hne : cStep^[k + 1] b ≠ b := fun h => hex ⟨k + 1, Nat.succ_pos k, h⟩
          rw [if_neg hne, mul_zero]
        rw [hzero, zero_add]
        simp
    have hbq : (0 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb.le
    calc (b : ℚ) * ∑ k ∈ range K, (cOp^[k] (fun x => if x = b then 1 else 0)) b
        ≤ (b : ℚ) * 1 := mul_le_mul_of_nonneg_left hsum hbq
      _ = (b : ℚ) := mul_one _
