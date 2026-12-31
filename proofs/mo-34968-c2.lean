import OMAStatements.S_mo_34968_c2

namespace Mo34968C2

lemma sum_fin_val (n : ℕ) :
    ∑ i : Fin n, (i.val : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma sum_fin_val_sq (n : ℕ) :
    ∑ i : Fin n, (i.val : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma sum_sub_sq_real {n : ℕ} (f : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
      2 * (n : ℝ) * (∑ i : Fin n, f i ^ 2) - 2 * (∑ i : Fin n, f i) ^ 2 := by
  have h1 : ∀ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
      (n : ℝ) * f i ^ 2 - 2 * f i * (∑ j : Fin n, f j) + ∑ j : Fin n, f j ^ 2 := by
    intro i
    calc
      ∑ j : Fin n, (f i - f j) ^ 2
          = ∑ j : Fin n, (f i ^ 2 - 2 * f i * f j + f j ^ 2) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = (∑ _j : Fin n, f i ^ 2) - (∑ j : Fin n, 2 * f i * f j) + ∑ j : Fin n, f j ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (n : ℝ) * f i ^ 2 - 2 * f i * (∑ j : Fin n, f j) + ∑ j : Fin n, f j ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
  calc
    ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2
        = ∑ i : Fin n,
            ((n : ℝ) * f i ^ 2 - 2 * f i * (∑ j : Fin n, f j) + ∑ j : Fin n, f j ^ 2) :=
          Finset.sum_congr rfl fun i _ => h1 i
    _ = (∑ i : Fin n, (n : ℝ) * f i ^ 2) -
          (∑ i : Fin n, 2 * f i * (∑ j : Fin n, f j)) +
          ∑ _i : Fin n, ∑ j : Fin n, f j ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (n : ℝ) * (∑ i : Fin n, f i ^ 2) -
          (∑ i : Fin n, 2 * f i) * (∑ j : Fin n, f j) +
          (n : ℝ) * (∑ j : Fin n, f j ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
    _ = 2 * (n : ℝ) * (∑ i : Fin n, f i ^ 2) - 2 * (∑ i : Fin n, f i) ^ 2 := by
          rw [← Finset.mul_sum]
          ring

lemma one_le_abs_sub_nat {a b : ℕ} (hab : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · have hsub : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : a + 1 ≤ b := hlt
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
      linarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hsub
  · have hsub : (1 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
      have : b + 1 ≤ a := hgt
      have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
      linarith
    rw [abs_of_nonneg (by linarith)]
    exact hsub

lemma monotone_sep_step {n : ℕ} {y : Fin n → ℝ} {δ : ℝ}
    (hmono : Monotone y)
    (hsep : ∀ i j : Fin n, i ≠ j → δ ≤ |y i - y j|) :
    ∀ k : ℕ, ∀ i j : Fin n, i.val ≤ j.val → j.val - i.val = k →
      (k : ℝ) * δ ≤ y j - y i := by
  intro k
  induction k with
  | zero =>
    intro i j hij hdiff
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | succ k ih =>
    intro i j hij hdiff
    let j' : Fin n := ⟨j.val - 1, by omega⟩
    have hj'i : i.val ≤ j'.val := by simp [j']; omega
    have hj'diff : j'.val - i.val = k := by simp [j']; omega
    have hprev : (k : ℝ) * δ ≤ y j' - y i := ih i j' hj'i hj'diff
    have hj'le : j' ≤ j := Nat.sub_le j.val 1
    have hjne : j ≠ j' := by
      intro heq
      have hval : j.val = j'.val := congrArg Fin.val heq
      simp [j'] at hval
      omega
    have hstep_abs : δ ≤ |y j - y j'| := hsep j j' hjne
    have hstep : δ ≤ y j - y j' := by
      rwa [abs_of_nonneg (sub_nonneg.mpr (hmono hj'le))] at hstep_abs
    push_cast
    linarith

lemma part1_upper (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (havg : (∑ i : Fin n, x i ^ 2) / (n : ℝ) ≤ 1)
    (hsep : ∀ i j : Fin n, i ≠ j → δ ≤ |x i - x j|) :
    δ ^ 2 ≤ 12 / ((n : ℝ) ^ 2 - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  let y : Fin n → ℝ := x ∘ σ
  have hmono : Monotone y := Tuple.monotone_sort x
  have hsum_y : ∑ i : Fin n, y i ^ 2 = ∑ i : Fin n, x i ^ 2 :=
    Equiv.sum_comp σ (fun i => x i ^ 2)
  have hsep_y : ∀ i j : Fin n, i ≠ j → δ ≤ |y i - y j| := fun i j hij =>
    hsep (σ i) (σ j) (σ.injective.ne hij)
  have hpair : ∀ i j : Fin n,
      ((i.val : ℝ) - (j.val : ℝ)) ^ 2 * δ ^ 2 ≤ (y i - y j) ^ 2 := by
    intro i j
    rcases le_total i.val j.val with hij | hji
    · have hlin := monotone_sep_step hmono hsep_y (j.val - i.val) i j hij rfl
      have hcast : ((j.val - i.val : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) := Nat.cast_sub hij
      rw [hcast] at hlin
      have hnn : 0 ≤ ((j.val : ℝ) - (i.val : ℝ)) * δ :=
        mul_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr hij]) hδ
      have hsq : (((j.val : ℝ) - (i.val : ℝ)) * δ) ^ 2 ≤ (y j - y i) ^ 2 := by
        nlinarith
      nlinarith
    · have hlin := monotone_sep_step hmono hsep_y (i.val - j.val) j i hji rfl
      have hcast : ((i.val - j.val : ℕ) : ℝ) = (i.val : ℝ) - (j.val : ℝ) := Nat.cast_sub hji
      rw [hcast] at hlin
      have hnn : 0 ≤ ((i.val : ℝ) - (j.val : ℝ)) * δ :=
        mul_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr hji]) hδ
      have hsq : (((i.val : ℝ) - (j.val : ℝ)) * δ) ^ 2 ≤ (y i - y j) ^ 2 := by
        nlinarith
      nlinarith
  have hidx_sum :
      ∑ i : Fin n, ∑ j : Fin n, ((i.val : ℝ) - (j.val : ℝ)) ^ 2 =
        (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 6 := by
    rw [sum_sub_sq_real (fun i : Fin n => (i.val : ℝ)), sum_fin_val, sum_fin_val_sq]
    ring
  have hsum_le : ∑ i : Fin n, y i ^ 2 ≤ (n : ℝ) := by
    rw [hsum_y]
    exact (div_le_one hn_pos).mp havg
  have hupper_y : ∑ i : Fin n, ∑ j : Fin n, (y i - y j) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
    rw [sum_sub_sq_real y]
    have hsq_nonneg : 0 ≤ (∑ i : Fin n, y i) ^ 2 := sq_nonneg _
    nlinarith
  have hlower_y :
      ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 6) * δ ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, (y i - y j) ^ 2 := by
    calc
      ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 6) * δ ^ 2
          = (∑ i : Fin n, ∑ j : Fin n, ((i.val : ℝ) - (j.val : ℝ)) ^ 2) * δ ^ 2 := by
            rw [hidx_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, ((i.val : ℝ) - (j.val : ℝ)) ^ 2 * δ ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (y i - y j) ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  rw [le_div_iff₀ hden_pos]
  have hcomb : ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 6) * δ ^ 2 ≤ 2 * (n : ℝ) ^ 2 :=
    hlower_y.trans hupper_y
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  nlinarith

lemma part1_attain (n : ℕ) (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ,
      (∑ i : Fin n, x i ^ 2) / (n : ℝ) = 1 ∧
      ∀ i j : Fin n, i ≠ j → Real.sqrt (12 / ((n : ℝ) ^ 2 - 1)) ≤ |x i - x j| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  let c : ℝ := Real.sqrt (3 / ((n : ℝ) ^ 2 - 1))
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = 3 / ((n : ℝ) ^ 2 - 1) :=
    Real.sq_sqrt (div_nonneg (by norm_num) hden_pos.le)
  refine ⟨fun i => (2 * (i.val : ℝ) - ((n : ℝ) - 1)) * c, ?_, ?_⟩
  · have hgrid : ∑ i : Fin n, (2 * (i.val : ℝ) - ((n : ℝ) - 1)) ^ 2 =
        (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3 := by
      have hexp : ∑ i : Fin n, (2 * (i.val : ℝ) - ((n : ℝ) - 1)) ^ 2 =
          4 * (∑ i : Fin n, (i.val : ℝ) ^ 2) -
            4 * ((n : ℝ) - 1) * (∑ i : Fin n, (i.val : ℝ)) +
            (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by
        calc
          ∑ i : Fin n, (2 * (i.val : ℝ) - ((n : ℝ) - 1)) ^ 2
              = ∑ i : Fin n, (4 * (i.val : ℝ) ^ 2 -
                  4 * ((n : ℝ) - 1) * (i.val : ℝ) + ((n : ℝ) - 1) ^ 2) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                ring
          _ = (∑ i : Fin n, 4 * (i.val : ℝ) ^ 2) -
                (∑ i : Fin n, 4 * ((n : ℝ) - 1) * (i.val : ℝ)) +
                ∑ _i : Fin n, ((n : ℝ) - 1) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = 4 * (∑ i : Fin n, (i.val : ℝ) ^ 2) -
                4 * ((n : ℝ) - 1) * (∑ i : Fin n, (i.val : ℝ)) +
                (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by
                rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
      rw [hexp, sum_fin_val, sum_fin_val_sq]
      ring
    calc
      (∑ i : Fin n, ((2 * (i.val : ℝ) - ((n : ℝ) - 1)) * c) ^ 2) / (n : ℝ)
          = ((∑ i : Fin n, (2 * (i.val : ℝ) - ((n : ℝ) - 1)) ^ 2) * c ^ 2) / (n : ℝ) := by
            rw [Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3 * (3 / ((n : ℝ) ^ 2 - 1))) / (n : ℝ) := by
            rw [hgrid, hc_sq]
      _ = 1 := by
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            have hden_ne : (n : ℝ) ^ 2 - 1 ≠ 0 := hden_pos.ne'
            field_simp
  · intro i j hij
    have hsqrt_eq : Real.sqrt (12 / ((n : ℝ) ^ 2 - 1)) = 2 * c := by
      rw [Real.sqrt_eq_iff_eq_sq (div_nonneg (by norm_num) hden_pos.le) (by linarith)]
      have : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
      rw [this, hc_sq]
      ring
    rw [hsqrt_eq]
    have hsub : (2 * (i.val : ℝ) - ((n : ℝ) - 1)) * c -
        (2 * (j.val : ℝ) - ((n : ℝ) - 1)) * c =
        2 * ((i.val : ℝ) - (j.val : ℝ)) * c := by ring
    rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hc_nonneg]
    have h1 : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| :=
      one_le_abs_sub_nat (fun h => hij (Fin.ext h))
    nlinarith

lemma euclidean_norm_sq_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ r : Fin d, (v r) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma euclidean_sum_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    (∑ i : Fin n, x i) r = ∑ i : Fin n, x i r := by
  change (WithLp.ofLp (∑ i : Fin n, x i)) r = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

lemma euclidean_sum_sub_sq {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2 =
      2 * (n : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) - 2 * ‖∑ i : Fin n, x i‖ ^ 2 := by
  have hcoord : ∀ i j : Fin n, ‖x i - x j‖ ^ 2 = ∑ r : Fin d, (x i r - x j r) ^ 2 := by
    intro i j
    rw [euclidean_norm_sq_eq]
    rfl
  have hsum_coord : ‖∑ i : Fin n, x i‖ ^ 2 = ∑ r : Fin d, (∑ i : Fin n, x i r) ^ 2 := by
    rw [euclidean_norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [euclidean_sum_apply]
  calc
    ∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin d, (x i r - x j r) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcoord i j
    _ = ∑ i : Fin n, ∑ r : Fin d, ∑ j : Fin n, (x i r - x j r) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : Fin d, ∑ i : Fin n, ∑ j : Fin n, (x i r - x j r) ^ 2 :=
          Finset.sum_comm
    _ = ∑ r : Fin d,
          (2 * (n : ℝ) * (∑ i : Fin n, (x i r) ^ 2) - 2 * (∑ i : Fin n, x i r) ^ 2) := by
          refine Finset.sum_congr rfl fun r _ => sum_sub_sq_real (fun i => x i r)
    _ = 2 * (n : ℝ) * (∑ r : Fin d, ∑ i : Fin n, (x i r) ^ 2) -
          2 * (∑ r : Fin d, (∑ i : Fin n, x i r) ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * (n : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) - 2 * ‖∑ i : Fin n, x i‖ ^ 2 := by
          rw [← hsum_coord, Finset.sum_comm]
          congr 2
          refine Finset.sum_congr rfl fun i _ => (euclidean_norm_sq_eq (x i)).symm

lemma part2_upper (d n : ℕ) (_hd : 1 ≤ d) (hn : 2 ≤ n) (_hnd : n ≤ d + 1)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (havg : (∑ i : Fin n, ‖x i‖ ^ 2) / (n : ℝ) ≤ 1)
    (hsep : ∀ i j : Fin n, i ≠ j → δ ≤ ‖x i - x j‖) :
    δ ^ 2 ≤ 2 * (n : ℝ) / ((n : ℝ) - 1) ∧
      (δ ^ 2 = 2 * (n : ℝ) / ((n : ℝ) - 1) →
        (∑ i : Fin n, x i) = 0 ∧
        (∑ i : Fin n, ‖x i‖ ^ 2) / (n : ℝ) = 1 ∧
        ∀ i j : Fin n, i ≠ j → ‖x i - x j‖ = δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsum_le : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ (n : ℝ) := (div_le_one hn_pos).mp havg
  have hdiag : ∀ i : Fin n,
      ∑ j : Fin n, ‖x i - x j‖ ^ 2 = ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, norm_zero, zero_pow two_ne_zero,
      zero_add]
  have hcard_erase : ∀ i : Fin n, ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hterm_ge : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i, δ ^ 2 ≤ ‖x i - x j‖ ^ 2 := by
    intro i j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hle : δ ≤ ‖x i - x j‖ := hsep i j hij
    nlinarith [norm_nonneg (x i - x j)]
  have hlower :
      (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 := by
    calc
      (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2
          = ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, δ ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard_erase, Finset.card_univ,
              Fintype.card_fin]
            ring
      _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hterm_ge i j hj
  have hid :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 =
        2 * (n : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) - 2 * ‖∑ i : Fin n, x i‖ ^ 2 := by
    rw [← euclidean_sum_sub_sq x]
    exact Finset.sum_congr rfl fun i _ => (hdiag i).symm
  have hchain : (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
    have hsq : 0 ≤ ‖∑ i : Fin n, x i‖ ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hnm1_pos]
    nlinarith
  · intro heq
    have hprod_eq : (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 = 2 * (n : ℝ) ^ 2 := by
      rw [heq]
      have hnm1_ne : (n : ℝ) - 1 ≠ 0 := hnm1_pos.ne'
      field_simp
    have hsq_nonneg : 0 ≤ ‖∑ i : Fin n, x i‖ ^ 2 := sq_nonneg _
    have hcenter_sq : ‖∑ i : Fin n, x i‖ ^ 2 = 0 := by nlinarith
    have hcenter : (∑ i : Fin n, x i) = 0 := by
      have hnorm0 : ‖∑ i : Fin n, x i‖ = 0 := by nlinarith
      exact norm_eq_zero.mp hnorm0
    have hsum_eq : ∑ i : Fin n, ‖x i‖ ^ 2 = (n : ℝ) := by nlinarith
    have havg_eq : (∑ i : Fin n, ‖x i‖ ^ 2) / (n : ℝ) = 1 := by
      rw [hsum_eq, div_self hn_pos.ne']
    have hdiff_zero :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (‖x i - x j‖ ^ 2 - δ ^ 2) = 0 := by
      have h1 :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (‖x i - x j‖ ^ 2 - δ ^ 2) =
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2) -
              (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase,
          Finset.card_univ, Fintype.card_fin]
        ring
      rw [h1, hid, hcenter_sq, hsum_eq, hprod_eq]
      ring
    refine ⟨hcenter, havg_eq, ?_⟩
    intro i j hij
    have houter :
        ∀ a ∈ (Finset.univ : Finset (Fin n)),
          ∑ b ∈ Finset.univ.erase a, (‖x a - x b‖ ^ 2 - δ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b hb => sub_nonneg.mpr (hterm_ge a b hb)).mp hdiff_zero
    have hinner :
        ∀ b ∈ Finset.univ.erase i, ‖x i - x b‖ ^ 2 - δ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b hb =>
        sub_nonneg.mpr (hterm_ge i b hb)).mp (houter i (Finset.mem_univ i))
    have hsq_eq : ‖x i - x j‖ ^ 2 = δ ^ 2 :=
      sub_eq_zero.mp (hinner j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
    have hnn : 0 ≤ ‖x i - x j‖ := norm_nonneg _
    nlinarith

lemma card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < m)).card = m := by
  have hbij : (Finset.univ.filter (fun i : Fin n => i.val < m)).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine (Finset.card_bij (fun (j : Fin m) _ => (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_).symm
    · intro j _
      simp [j.isLt]
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

lemma sum_fin_helmert_pieces {n m : ℕ} (hm : m < n) (a b : ℝ) :
    ∑ i : Fin n, (if i.val < m then a else if i.val = m then b else 0) =
      (m : ℝ) * a + b := by
  have hsplit : ∀ i : Fin n,
      (if i.val < m then a else if i.val = m then b else 0) =
        (if i.val < m then a else 0) + (if i.val = m then b else 0) := by
    intro i
    by_cases hlt : i.val < m
    · have hne : i.val ≠ m := by omega
      simp [hlt, hne]
    · by_cases heq : i.val = m
      · simp [heq]
      · simp [hlt, heq]
  have h1 : ∑ i : Fin n, (if i.val < m then a else 0) = (m : ℝ) * a := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_filter_lt hm.le]
  have h2 : ∑ i : Fin n, (if i.val = m then b else 0) = b := by
    let im : Fin n := ⟨m, hm⟩
    have hiff : ∀ i : Fin n, (i.val = m) ↔ (i = im) := by
      intro i
      constructor
      · intro h; exact Fin.ext h
      · intro h; rw [h]
    calc
      ∑ i : Fin n, (if i.val = m then b else 0)
          = ∑ i : Fin n, (if i = im then b else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [hiff i]
      _ = b := by simp
  calc
    ∑ i : Fin n, (if i.val < m then a else if i.val = m then b else 0)
        = (∑ i : Fin n, (if i.val < m then a else 0)) +
            ∑ i : Fin n, (if i.val = m then b else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => hsplit i
    _ = (m : ℝ) * a + b := by rw [h1, h2]

noncomputable def helmertMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k =>
    if k.val = 0 then
      1 / Real.sqrt (n : ℝ)
    else if i.val < k.val then
      1 / Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1))
    else if i.val = k.val then
      -(k.val : ℝ) / Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1))
    else
      0

lemma helmert_col_sum {n : ℕ} (k : Fin n) (hk : k.val ≠ 0) :
    ∑ i : Fin n, helmertMat n i k = 0 := by
  have hcongr : ∀ i : Fin n, helmertMat n i k =
      if i.val < k.val then 1 / Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1))
      else if i.val = k.val then -(k.val : ℝ) / Real.sqrt ((k.val : ℝ) * ((k.val : ℝ) + 1))
      else 0 := by
    intro i
    simp [helmertMat, hk]
  rw [Finset.sum_congr rfl fun i _ => hcongr i, sum_fin_helmert_pieces k.isLt]
  ring

lemma helmert_transpose_mul_self (n : ℕ) (hn : 2 ≤ n) :
    (helmertMat n).transpose * helmertMat n = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases heq : k₁ = k₂
  · subst heq
    rw [if_pos rfl]
    by_cases hk0 : k₁.val = 0
    · simp only [helmertMat, hk0, ite_true]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsq : (1 / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) = 1 / (n : ℝ) := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hn_pos.le]
      rw [hsq, mul_one_div_cancel hn_pos.ne']
    · have hm_pos : (0 : ℝ) < (k₁.val : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hk0
      have hdenom_pos : (0 : ℝ) < (k₁.val : ℝ) * ((k₁.val : ℝ) + 1) := by positivity
      have hterm : ∀ i : Fin n, helmertMat n i k₁ * helmertMat n i k₁ =
          if i.val < k₁.val then 1 / ((k₁.val : ℝ) * ((k₁.val : ℝ) + 1))
          else if i.val = k₁.val then (k₁.val : ℝ) ^ 2 / ((k₁.val : ℝ) * ((k₁.val : ℝ) + 1))
          else 0 := by
        intro i
        simp only [helmertMat, hk0, ite_false]
        by_cases hlt : i.val < k₁.val
        · simp only [hlt, ite_true]
          rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hdenom_pos.le]
        · by_cases hi : i.val = k₁.val
          · simp only [hlt, ite_false]
            simp only [hi, ite_true]
            rw [div_mul_div_comm, Real.mul_self_sqrt hdenom_pos.le]
            ring
          · simp [hlt, hi]
      rw [Finset.sum_congr rfl fun i _ => hterm i, sum_fin_helmert_pieces k₁.isLt]
      have hden_ne : (k₁.val : ℝ) * ((k₁.val : ℝ) + 1) ≠ 0 := hdenom_pos.ne'
      field_simp
      ring
  · rw [if_neg heq]
    have hlt_case : ∀ a b : Fin n, a.val < b.val →
        ∑ i : Fin n, helmertMat n i a * helmertMat n i b = 0 := by
      intro a b hab
      have hb0 : b.val ≠ 0 := by omega
      by_cases ha0 : a.val = 0
      · have hconst : ∀ i : Fin n, helmertMat n i a = 1 / Real.sqrt (n : ℝ) := by
          intro i
          simp [helmertMat, ha0]
        simp_rw [hconst, ← Finset.mul_sum]
        rw [helmert_col_sum b hb0, mul_zero]
      · have hfactor : ∀ i : Fin n, helmertMat n i a * helmertMat n i b =
            helmertMat n i a * (1 / Real.sqrt ((b.val : ℝ) * ((b.val : ℝ) + 1))) := by
          intro i
          by_cases hi : i.val ≤ a.val
          · have hib : i.val < b.val := lt_of_le_of_lt hi hab
            simp [helmertMat, hb0, hib]
          · have hia1 : ¬ i.val < a.val := by omega
            have hia2 : i.val ≠ a.val := by omega
            simp [helmertMat, ha0, hia1, hia2]
        rw [Finset.sum_congr rfl fun i _ => hfactor i, ← Finset.sum_mul,
          helmert_col_sum a ha0, zero_mul]
    rcases Nat.lt_or_gt_of_ne (fun h => heq (Fin.ext h)) with hlt | hgt
    · exact hlt_case k₁ k₂ hlt
    · have hcomm : ∑ i : Fin n, helmertMat n i k₁ * helmertMat n i k₂ =
          ∑ i : Fin n, helmertMat n i k₂ * helmertMat n i k₁ :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]
      exact hlt_case k₂ k₁ hgt

lemma part2_attain (d n : ℕ) (_hd : 1 ≤ d) (hn : 2 ≤ n) (hnd : n ≤ d + 1) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin d),
      (∑ i : Fin n, x i) = 0 ∧
      (∑ i : Fin n, ‖x i‖ ^ 2) / (n : ℝ) = 1 ∧
      ∀ i j : Fin n, i ≠ j → ‖x i - x j‖ ^ 2 = 2 * (n : ℝ) / ((n : ℝ) - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hQ_right : helmertMat n * (helmertMat n).transpose = 1 :=
    mul_eq_one_comm.mp (helmert_transpose_mul_self n hn)
  let s : ℝ := Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))
  have hs_sq : s ^ 2 = (n : ℝ) / ((n : ℝ) - 1) :=
    Real.sq_sqrt (div_nonneg hn_pos.le hnm1_pos.le)
  let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i =>
    WithLp.toLp 2 (fun r : Fin d =>
      if hr : r.val + 1 < n then s * helmertMat n i ⟨r.val + 1, hr⟩ else 0)
  have hdot : ∀ i j : Fin n,
      ∑ r : Fin d, x i r * x j r =
        ((n : ℝ) / ((n : ℝ) - 1)) * ((if i = j then (1 : ℝ) else 0) - 1 / (n : ℝ)) := by
    intro i j
    let k0 : Fin n := ⟨0, by omega⟩
    have hrow : ∑ k : Fin n, helmertMat n i k * helmertMat n j k =
        if i = j then 1 else 0 := by
      have h := congrFun (congrFun hQ_right i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    have hrow_split :
        ∑ k ∈ Finset.univ.erase k0, helmertMat n i k * helmertMat n j k =
          (if i = j then (1 : ℝ) else 0) - 1 / (n : ℝ) := by
      have hadd := Finset.add_sum_erase Finset.univ
        (fun k : Fin n => helmertMat n i k * helmertMat n j k) (Finset.mem_univ k0)
      have hk0_prod : helmertMat n i k0 * helmertMat n j k0 = 1 / (n : ℝ) := by
        simp only [helmertMat, k0, ite_true]
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hn_pos.le]
      linarith
    have hsum_eq :
        ∑ r : Fin d, x i r * x j r =
          s ^ 2 * ∑ k ∈ Finset.univ.erase k0, helmertMat n i k * helmertMat n j k := by
      have hfilt :
          ∑ r : Fin d, x i r * x j r =
            ∑ r ∈ Finset.univ.filter (fun r : Fin d => r.val + 1 < n), x i r * x j r := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun r : Fin d => r.val + 1 < n) Finset.univ)]
        intro r _ hr
        have hnot : ¬ (r.val + 1 < n) := by
          intro h
          exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
        simp [x, hnot]
      rw [hfilt, Finset.mul_sum]
      refine Finset.sum_bij
        (fun (r : Fin d) (hr : r ∈ Finset.univ.filter (fun r : Fin d => r.val + 1 < n)) =>
          (⟨r.val + 1, (Finset.mem_filter.mp hr).2⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro r hr
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have := congrArg Fin.val heq
        simp [k0] at this
      · intro r₁ _ r₂ _ heq
        have hval : r₁.val + 1 = r₂.val + 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro k hk
        have hk0 : k ≠ k0 := (Finset.mem_erase.mp hk).1
        have hkpos : 0 < k.val := by
          by_contra h0
          exact hk0 (Fin.ext (by simp [k0]; omega))
        have hr_lt : k.val - 1 < d := by omega
        let r : Fin d := ⟨k.val - 1, hr_lt⟩
        have hr_mem : r ∈ Finset.univ.filter (fun r : Fin d => r.val + 1 < n) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
          simp [r]
          omega
        refine ⟨r, hr_mem, Fin.ext ?_⟩
        simp [r]
        omega
      · intro r hr
        have hlt : r.val + 1 < n := (Finset.mem_filter.mp hr).2
        simp only [x, dif_pos hlt]
        ring
    rw [hsum_eq, hs_sq, hrow_split]
  have hnorm_one : ∀ i : Fin n, ‖x i‖ ^ 2 = 1 := by
    intro i
    rw [euclidean_norm_sq_eq]
    have hsq : ∑ r : Fin d, (x i r) ^ 2 = ∑ r : Fin d, x i r * x i r :=
      Finset.sum_congr rfl fun r _ => sq (x i r)
    rw [hsq, hdot i i, if_pos rfl]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hnm1_ne : (n : ℝ) - 1 ≠ 0 := hnm1_pos.ne'
    field_simp
  refine ⟨x, ?_, ?_, ?_⟩
  · ext r
    rw [euclidean_sum_apply]
    simp only [PiLp.zero_apply]
    by_cases hr : r.val + 1 < n
    · have hterm : ∀ i : Fin n, x i r = s * helmertMat n i ⟨r.val + 1, hr⟩ := by
        intro i
        simp [x, hr]
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum,
        helmert_col_sum ⟨r.val + 1, hr⟩ (by simp), mul_zero]
    · have hterm : ∀ i : Fin n, x i r = 0 := by
        intro i
        simp [x, hr]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const_zero]
  · simp only [hnorm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, div_self hn_pos.ne']
  · intro i j hij
    rw [euclidean_norm_sq_eq]
    have hexp : ∑ r : Fin d, (x i r - x j r) ^ 2 =
        (∑ r : Fin d, (x i r) ^ 2) - 2 * (∑ r : Fin d, x i r * x j r) +
          ∑ r : Fin d, (x j r) ^ 2 := by
      calc
        ∑ r : Fin d, (x i r - x j r) ^ 2
            = ∑ r : Fin d, ((x i r) ^ 2 - 2 * (x i r * x j r) + (x j r) ^ 2) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              ring
        _ = (∑ r : Fin d, (x i r) ^ 2) - (∑ r : Fin d, 2 * (x i r * x j r)) +
              ∑ r : Fin d, (x j r) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ r : Fin d, (x i r) ^ 2) - 2 * (∑ r : Fin d, x i r * x j r) +
              ∑ r : Fin d, (x j r) ^ 2 := by
              rw [← Finset.mul_sum]
    have hdiff_coord : ∀ r : Fin d, (x i - x j) r = x i r - x j r := fun _ => rfl
    rw [Finset.sum_congr rfl fun r _ => by rw [hdiff_coord r], hexp,
      ← euclidean_norm_sq_eq (x i), ← euclidean_norm_sq_eq (x j),
      hnorm_one i, hnorm_one j, hdot i j, if_neg hij]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hnm1_ne : (n : ℝ) - 1 ≠ 0 := hnm1_pos.ne'
    field_simp
    ring

lemma part3_sphere_packing (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (havg : (∑ i : Fin n, ‖x i‖ ^ 2) / (n : ℝ) ≤ 1)
    (hsep : ∀ i j : Fin n, i ≠ j → δ ≤ ‖x i - x j‖) :
    ((n : ℝ) / 2) * (δ / 2) ^ d ≤ (Real.sqrt 2 + δ / 2) ^ d := by
  rcases hδ.eq_or_lt with rfl | hδpos
  · have hd0 : d ≠ 0 := by omega
    rw [zero_div, zero_pow hd0, mul_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsum_le : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ (n : ℝ) := (div_le_one hn_pos).mp havg
    let S : Finset (Fin n) := Finset.univ.filter (fun i => ‖x i‖ ≤ Real.sqrt 2)
    let T : Finset (Fin n) := Finset.univ.filter (fun i => ¬ ‖x i‖ ≤ Real.sqrt 2)
    have hcard_sum : (S.card : ℝ) + (T.card : ℝ) = (n : ℝ) := by
      have hnat : S.card + T.card = n := by
        simpa [S, T] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun i => ‖x i‖ ≤ Real.sqrt 2)
      exact_mod_cast hnat
    have hT_bound : 2 * (T.card : ℝ) ≤ (n : ℝ) := by
      calc
        2 * (T.card : ℝ) = ∑ _i ∈ T, (2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ T, ‖x i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hgt : Real.sqrt 2 < ‖x i‖ := lt_of_not_ge (Finset.mem_filter.mp hi).2
          have hsq : (Real.sqrt 2) ^ 2 ≤ ‖x i‖ ^ 2 := by
            nlinarith [Real.sqrt_nonneg 2]
          rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
        _ ≤ ∑ i : Fin n, ‖x i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun i _ _ => sq_nonneg _
        _ ≤ (n : ℝ) := hsum_le
    have hS_card : (n : ℝ) / 2 ≤ (S.card : ℝ) := by linarith
    have hsub : (⋃ i ∈ S, Metric.ball (x i) (δ / 2)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt 2 + δ / 2) := by
      intro y hy
      simp only [Set.mem_iUnion, Metric.mem_ball] at hy ⊢
      rcases hy with ⟨i, hiS, hyi⟩
      have hxi : ‖x i‖ ≤ Real.sqrt 2 := (Finset.mem_filter.mp hiS).2
      have htri : dist y 0 ≤ dist y (x i) + dist (x i) 0 := dist_triangle y (x i) 0
      rw [dist_zero_right] at htri ⊢
      rw [dist_zero_right] at htri
      linarith
    have hpair_disj : Set.Pairwise (S : Set (Fin n))
        (fun i j => Disjoint (Metric.ball (x i) (δ / 2)) (Metric.ball (x j) (δ / 2))) := by
      intro i _ j _ hij
      rw [Set.disjoint_left]
      intro y hyi hyj
      rw [Metric.mem_ball] at hyi hyj
      have hdist : dist (x i) (x j) < δ := by
        have htri : dist (x i) (x j) ≤ dist (x i) y + dist y (x j) := dist_triangle (x i) y (x j)
        rw [dist_comm (x i) y] at htri
        linarith
      rw [dist_eq_norm] at hdist
      linarith [hsep i j hij]
    have hmeas_union :
        MeasureTheory.volume (⋃ i ∈ S, Metric.ball (x i) (δ / 2)) =
          ∑ i ∈ S, MeasureTheory.volume (Metric.ball (x i) (δ / 2)) :=
      MeasureTheory.measure_biUnion_finset hpair_disj fun i _ => Metric.isOpen_ball.measurableSet
    have hvol_le :
        ∑ i ∈ S, MeasureTheory.volume (Metric.ball (x i) (δ / 2)) ≤
          MeasureTheory.volume
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt 2 + δ / 2)) := by
      rw [← hmeas_union]
      exact MeasureTheory.measure_mono hsub
    have hr1 : (0 : ℝ) < δ / 2 := by linarith
    have hr2 : (0 : ℝ) < Real.sqrt 2 + δ / 2 := by positivity
    have hball_eq : ∀ i : Fin n,
        MeasureTheory.volume (Metric.ball (x i) (δ / 2)) =
          ENNReal.ofReal ((δ / 2) ^ d) *
            MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      intro i
      rw [MeasureTheory.Measure.addHaar_ball_of_pos _ _ hr1, finrank_euclideanSpace_fin]
    have hbig_eq :
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt 2 + δ / 2)) =
          ENNReal.ofReal ((Real.sqrt 2 + δ / 2) ^ d) *
            MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [MeasureTheory.Measure.addHaar_ball_of_pos _ _ hr2, finrank_euclideanSpace_fin]
    rw [Finset.sum_congr rfl fun i _ => hball_eq i, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, hbig_eq] at hvol_le
    have hvol_pos :
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      (Metric.measure_ball_pos _ _ zero_lt_one).ne'
    have hvol_top :
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
      (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume)
        (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne
    have hcancel :
        (S.card : ENNReal) * ENNReal.ofReal ((δ / 2) ^ d) ≤
          ENNReal.ofReal ((Real.sqrt 2 + δ / 2) ^ d) :=
      (ENNReal.mul_le_mul_iff_left hvol_pos hvol_top).mp hvol_le
    have hcard_ofReal : (S.card : ENNReal) = ENNReal.ofReal (S.card : ℝ) :=
      (ENNReal.ofReal_natCast S.card).symm
    rw [hcard_ofReal, ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcancel
    have hpow_nonneg : 0 ≤ (δ / 2) ^ d := by positivity
    calc
      ((n : ℝ) / 2) * (δ / 2) ^ d ≤ (S.card : ℝ) * (δ / 2) ^ d :=
        mul_le_mul_of_nonneg_right hS_card hpow_nonneg
      _ ≤ (Real.sqrt 2 + δ / 2) ^ d := hcancel

lemma part4_grid_lower (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin d),
      (∑ i : Fin n, ‖x i‖ ^ 2) / (n : ℝ) ≤ 1 ∧
      ∀ i j : Fin n, i ≠ j →
        2 / (Real.sqrt (d : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ≤ ‖x i - x j‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hex : ∃ m : ℕ, n ≤ m ^ d := ⟨n, Nat.le_self_pow (by omega) n⟩
  let m : ℕ := Nat.find hex
  have hm_ge : n ≤ m ^ d := Nat.find_spec hex
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_le1 : m ≤ 1 := by omega
    interval_cases m
    · rw [zero_pow (by omega)] at hm_ge
      omega
    · rw [one_pow] at hm_ge
      omega
  have hm_min : (m - 1) ^ d < n := by
    have hnot : ¬ (n ≤ (m - 1) ^ d) := Nat.find_min hex (by omega : m - 1 < m)
    omega
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hm1_lt : ((m - 1 : ℕ) : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hpow_lt : ((m - 1 : ℕ) : ℝ) ^ d < (n : ℝ) := by exact_mod_cast hm_min
    have hinv_pos : (0 : ℝ) < (1 : ℝ) / (d : ℝ) := div_pos zero_lt_one hd_pos
    have hrpow : (((m - 1 : ℕ) : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) <
        (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) hpow_lt hinv_pos
    have hsimp : (((m - 1 : ℕ) : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) = ((m - 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm1_pos.le,
        mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    rwa [hsimp] at hrpow
  have hcard : Fintype.card (Fin d → Fin m) = m ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let e : (Fin d → Fin m) ≃ Fin (m ^ d) := Fintype.equivFinOfCardEq hcard
  let ι : Fin n → (Fin d → Fin m) := fun i => e.symm (Fin.castLE hm_ge i)
  have hι_inj : Function.Injective ι := e.symm.injective.comp (Fin.castLE_injective hm_ge)
  let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i =>
    WithLp.toLp 2 (fun r : Fin d =>
      (-1 + 2 * ((ι i r).val : ℝ) / ((m - 1 : ℕ) : ℝ)) / Real.sqrt (d : ℝ))
  refine ⟨x, ?_, ?_⟩
  · have hnorm_le : ∀ i : Fin n, ‖x i‖ ^ 2 ≤ 1 := by
      intro i
      rw [euclidean_norm_sq_eq]
      calc
        ∑ r : Fin d, (x i r) ^ 2 ≤ ∑ _r : Fin d, (1 / (d : ℝ)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hval_le : ((ι i r).val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
            have : (ι i r).val ≤ m - 1 := by omega
            exact_mod_cast this
          set q : ℝ := ((ι i r).val : ℝ) / ((m - 1 : ℕ) : ℝ)
          have hq_nonneg : 0 ≤ q := by positivity
          have hq_le : q ≤ 1 := (div_le_one hm1_pos).mpr hval_le
          have hnum_sq : (-1 + 2 * ((ι i r).val : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ 2 ≤ 1 := by
            have hmul : 2 * ((ι i r).val : ℝ) / ((m - 1 : ℕ) : ℝ) = 2 * q := by
              simp [q, mul_div_assoc]
            rw [hmul]
            nlinarith
          change ((-1 + 2 * ((ι i r).val : ℝ) / ((m - 1 : ℕ) : ℝ)) / Real.sqrt (d : ℝ)) ^ 2 ≤
            1 / (d : ℝ)
          rw [div_pow, Real.sq_sqrt hd_pos.le]
          exact div_le_div_of_nonneg_right hnum_sq hd_pos.le
        _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div_cancel hd_pos.ne']
    rw [div_le_one hn_pos]
    calc
      ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hnorm_le i
      _ = (n : ℝ) := by simp
  · intro i j hij
    have hne_fn : ι i ≠ ι j := fun h => hij (hι_inj h)
    obtain ⟨r, hr⟩ : ∃ r : Fin d, ι i r ≠ ι j r := Function.ne_iff.mp hne_fn
    have hcoord_le : |x i r - x j r| ≤ ‖x i - x j‖ := by
      have hsq : |x i r - x j r| ^ 2 ≤ ‖x i - x j‖ ^ 2 := by
        rw [sq_abs, euclidean_norm_sq_eq]
        change ((x i - x j) r) ^ 2 ≤ _
        exact Finset.single_le_sum (fun s _ => sq_nonneg _) (Finset.mem_univ r)
      nlinarith [abs_nonneg (x i r - x j r), norm_nonneg (x i - x j)]
    have hsub : x i r - x j r =
        (2 * (((ι i r).val : ℝ) - ((ι j r).val : ℝ))) /
          (((m - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ)) := by
      change (-1 + 2 * ((ι i r).val : ℝ) / ((m - 1 : ℕ) : ℝ)) / Real.sqrt (d : ℝ) -
          (-1 + 2 * ((ι j r).val : ℝ) / ((m - 1 : ℕ) : ℝ)) / Real.sqrt (d : ℝ) = _
      have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
      have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := hsd_pos.ne'
      field_simp
      ring
    have h1 : (1 : ℝ) ≤ |((ι i r).val : ℝ) - ((ι j r).val : ℝ)| :=
      one_le_abs_sub_nat (fun h => hr (Fin.ext h))
    have hden1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) := mul_pos hm1_pos hsd_pos
    have hcoord_ge : 2 / (((m - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ)) ≤ |x i r - x j r| := by
      rw [hsub, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos hden1_pos]
      exact div_le_div_of_nonneg_right (by linarith) hden1_pos.le
    have hden_le :
        ((m - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) ≤
          Real.sqrt (d : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [mul_comm (Real.sqrt (d : ℝ))]
      exact mul_le_mul_of_nonneg_right hm1_lt.le hsd_pos.le
    have hbound :
        2 / (Real.sqrt (d : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ≤
          2 / (((m - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) hden1_pos hden_le
    exact hbound.trans (hcoord_ge.trans hcoord_le)

end Mo34968C2

theorem OMA.solution : type_of% @OMA.S_mo_34968_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨Mo34968C2.part1_upper n hn, Mo34968C2.part1_attain n hn⟩
  · intro d n hd hn hnd
    exact ⟨Mo34968C2.part2_upper d n hd hn hnd, Mo34968C2.part2_attain d n hd hn hnd⟩
  · intro d n hd hn
    exact Mo34968C2.part3_sphere_packing d n hd hn
  · intro d n hd hn
    exact Mo34968C2.part4_grid_lower d n hd hn
