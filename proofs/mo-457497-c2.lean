import OMAStatements.S_mo_457497_c2

/-!
# Proof of binary codes with lower and upper distance bounds (MO 457497)

Proves all nine conjuncts of `OMA.S_mo_457497_c2.main`:
1. Gu-Fuja generalized Gilbert-Varshamov bound via a self-contained strong
   induction proof of Caro-Wei plus Cauchy-Schwarz.
2. Hamming-ball diameter-`D` Gilbert-Varshamov bound.
3. Constant-weight Gilbert-Varshamov bound via the exact shell-ball bijection.
4. General asymptotic binary-entropy rate lower bound from the Hamming ball.
5. General asymptotic binary-entropy rate lower bound from constant-weight spheres
   (strictly stronger, also positive along `alpha = delta / 2`).
6. Explicit `2^(n / 4)` lower bound for `[n / 8, n / 2]` from `7^7 > 3^6 * 2^10`.
7. Hamming packing upper bound.
8. Complement upper bound `2^(n - 1)` for `D < n`.
9. Exact parent `n = 2` result.

Source: https://mathoverflow.net/questions/457497
Credit: @yhay81
-/

namespace OMA.P_mo_457497_c2

private def distance {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

private def valid {n : ℕ} (d D : ℕ) (s : Finset (Fin n → Bool)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → d ≤ distance u v ∧ distance u v ≤ D

private def validParent (s : Finset (Fin 2 → Bool)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 2 ≤ 8 * distance u v ∧ 2 * distance u v ≤ 2

private def ball {n : ℕ} (S : Finset (Fin n → Bool)) (x : Fin n → Bool) (r : ℕ) :
    Finset (Fin n → Bool) :=
  S.filter fun y => distance x y ≤ r

private def vol (n r : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (r + 1), Nat.choose n t

private noncomputable def binH (p : ℝ) : ℝ :=
  -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

private def wt {n : ℕ} (u : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => u i = true).card

private def sphere (n w : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun u => wt u = w

private def flip {n : ℕ} (u : Fin n → Bool) (A : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ A then !u i else u i

private def diffSet {n : ℕ} (u v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => u i ≠ v i

private lemma distance_eq_diffSet_card {n : ℕ} (u v : Fin n → Bool) :
    distance u v = (diffSet u v).card := rfl

private lemma distance_self {n : ℕ} (u : Fin n → Bool) : distance u u = 0 := by
  simp [distance]

private lemma distance_symm {n : ℕ} (u v : Fin n → Bool) : distance u v = distance v u := by
  simp only [distance]
  congr 1; ext i; simp [ne_comm]

private lemma distance_triangle {n : ℕ} (u v w : Fin n → Bool) :
    distance u w ≤ distance u v + distance v w := by
  have hsub : diffSet u w ⊆ diffSet u v ∪ diffSet v w := by
    intro i hi
    simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra h
    push Not at h
    exact hi (h.1.trans h.2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma distance_le_n {n : ℕ} (u v : Fin n → Bool) : distance u v ≤ n := by
  calc distance u v ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

private lemma distance_comp {n : ℕ} (u : Fin n → Bool) :
    distance u (fun i => !u i) = n := by
  have h : diffSet u (fun i => !u i) = Finset.univ := by
    ext i
    simp [diffSet]
  rw [distance_eq_diffSet_card, h, Finset.card_univ, Fintype.card_fin]

private lemma distance_eq_wt_xor {n : ℕ} (u v : Fin n → Bool) :
    distance u v = (diffSet u v).card := rfl

private lemma flip_invol {n : ℕ} (u : Fin n → Bool) (A : Finset (Fin n)) :
    flip (flip u A) A = u := by
  funext i
  simp only [flip]
  split_ifs <;> cases u i <;> rfl

private lemma diffSet_flip {n : ℕ} (u : Fin n → Bool) (A : Finset (Fin n)) :
    diffSet u (flip u A) = A := by
  ext i
  rw [diffSet, Finset.mem_filter]
  by_cases h : i ∈ A <;> simp [flip, h]

private lemma flip_diffSet {n : ℕ} (u v : Fin n → Bool) :
    flip u (diffSet u v) = v := by
  funext i
  simp only [flip, diffSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : u i = v i
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
    cases hu : u i <;> cases hv : v i <;> simp_all

/-! ### Part 1: Gu-Fuja generalized Gilbert-Varshamov bound (Caro-Wei + Cauchy-Schwarz) -/

private lemma caro_wei_ball {n d : ℕ} (hd : 1 ≤ d) :
    ∀ S : Finset (Fin n → Bool),
      ∃ C ⊆ S, (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ distance u v) ∧
        (∑ x ∈ S, (1 : ℝ) / ((ball S x (d - 1)).card : ℝ)) ≤ (C.card : ℝ) := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨x, hxS, hx_min⟩ := S.exists_min_image (fun y => (ball S y (d - 1)).card) hne
      let B : Finset (Fin n → Bool) := ball S x (d - 1)
      let S' : Finset (Fin n → Bool) := S \ B
      have hBS : B ⊆ S := Finset.filter_subset _ _
      have hxB : x ∈ B := by
        simp only [B, ball, Finset.mem_filter]
        exact ⟨hxS, by simp [distance_self]⟩
      have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨x, hxB⟩
      have hS'_lt : S'.card < m := by
        rw [← hcard]
        have hsdiff : S'.card = S.card - B.card := Finset.card_sdiff_of_subset hBS
        have := Finset.card_le_card hBS
        omega
      obtain ⟨C', hC'sub, hC'dist, hC'sum⟩ := ih S'.card hS'_lt S' rfl
      refine ⟨insert x C', ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyC'
        · exact hxS
        · exact (Finset.mem_sdiff.mp (hC'sub hyC')).1
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | huC'
        · rcases Finset.mem_insert.mp hv with rfl | hvC'
          · exact (huv rfl).elim
          · have hv_notB : v ∉ B := (Finset.mem_sdiff.mp (hC'sub hvC')).2
            have hvS : v ∈ S := (Finset.mem_sdiff.mp (hC'sub hvC')).1
            simp only [B, ball, Finset.mem_filter, hvS, true_and, not_le] at hv_notB
            omega
        · rcases Finset.mem_insert.mp hv with rfl | hvC'
          · have hu_notB : u ∉ B := (Finset.mem_sdiff.mp (hC'sub huC')).2
            have huS : u ∈ S := (Finset.mem_sdiff.mp (hC'sub huC')).1
            simp only [B, ball, Finset.mem_filter, huS, true_and, not_le] at hu_notB
            rw [distance_symm]; omega
          · exact hC'dist u huC' v hvC' huv
      · have hx_notC' : x ∉ C' := fun h => (Finset.mem_sdiff.mp (hC'sub h)).2 hxB
        rw [Finset.card_insert_of_notMem hx_notC', Nat.cast_add, Nat.cast_one]
        have hsplit : ∑ y ∈ S, (1 : ℝ) / ((ball S y (d - 1)).card : ℝ) =
            ∑ y ∈ S', (1 : ℝ) / ((ball S y (d - 1)).card : ℝ) +
            ∑ y ∈ B, (1 : ℝ) / ((ball S y (d - 1)).card : ℝ) := by
          have hunion : S' ∪ B = S := Finset.sdiff_union_of_subset hBS
          have hdisj : Disjoint S' B := Finset.sdiff_disjoint
          rw [← Finset.sum_union hdisj, hunion]
        rw [hsplit]
        have hle_S' : ∑ y ∈ S', (1 : ℝ) / ((ball S y (d - 1)).card : ℝ) ≤
            ∑ y ∈ S', (1 : ℝ) / ((ball S' y (d - 1)).card : ℝ) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hyS' : y ∈ S' := hy
          have hsub_ball : ball S' y (d - 1) ⊆ ball S y (d - 1) := by
            intro z hz
            simp only [ball, Finset.mem_filter] at hz ⊢
            exact ⟨(Finset.mem_sdiff.mp hz.1).1, hz.2⟩
          have hpos_y : (0 : ℝ) < ((ball S' y (d - 1)).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨y, by
              simp only [ball, Finset.mem_filter]; exact ⟨hyS', by simp [distance_self]⟩⟩
          exact one_div_le_one_div_of_le hpos_y (by exact_mod_cast Finset.card_le_card hsub_ball)
        have hle_B : ∑ y ∈ B, (1 : ℝ) / ((ball S y (d - 1)).card : ℝ) ≤ 1 := by
          calc ∑ y ∈ B, (1 : ℝ) / ((ball S y (d - 1)).card : ℝ)
              ≤ ∑ _y ∈ B, (1 : ℝ) / (B.card : ℝ) := by
                refine Finset.sum_le_sum fun y hy => ?_
                have hposB : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBpos
                exact one_div_le_one_div_of_le hposB (by exact_mod_cast hx_min y (hBS hy))
            _ = (B.card : ℝ) * (1 / (B.card : ℝ)) := by simp
            _ = 1 := by field_simp [show (B.card : ℝ) ≠ 0 by exact_mod_cast hBpos.ne']
        linarith

private lemma gu_fuja {n d D : ℕ} (S : Finset (Fin n → Bool)) (hd : 1 ≤ d)
    (hdiam : ∀ u ∈ S, ∀ v ∈ S, distance u v ≤ D) :
    ∃ C ⊆ S, valid d D C ∧
      S.card ^ 2 ≤ C.card * ∑ x ∈ S, (ball S x (d - 1)).card := by
  obtain ⟨C, hCS, hCdist, hCsum⟩ := caro_wei_ball hd S
  refine ⟨C, hCS, fun u hu v hv huv => ⟨hCdist u hu v hv huv, hdiam u (hCS hu) v (hCS hv)⟩, ?_⟩
  have hcs : ((S.card : ℝ)) ^ 2 ≤
      (∑ x ∈ S, ((ball S x (d - 1)).card : ℝ)) *
      (∑ x ∈ S, (1 : ℝ) / ((ball S x (d - 1)).card : ℝ)) := by
    let f : (Fin n → Bool) → ℝ := fun x => Real.sqrt ((ball S x (d - 1)).card : ℝ)
    let g : (Fin n → Bool) → ℝ := fun x => 1 / Real.sqrt ((ball S x (d - 1)).card : ℝ)
    have hprod : ∀ x ∈ S, f x * g x = 1 := by
      intro x hx
      have hpos : (0 : ℝ) < ((ball S x (d - 1)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨x, by
          simp only [ball, Finset.mem_filter]; exact ⟨hx, by simp [distance_self]⟩⟩
      dsimp only [f, g]
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
    have hsum1 : ∑ x ∈ S, f x * g x = (S.card : ℝ) := by
      rw [Finset.sum_congr rfl hprod]; simp
    have hf2 : ∀ x ∈ S, f x ^ 2 = ((ball S x (d - 1)).card : ℝ) := fun x _ =>
      Real.sq_sqrt (Nat.cast_nonneg _)
    have hg2 : ∀ x ∈ S, g x ^ 2 = (1 : ℝ) / ((ball S x (d - 1)).card : ℝ) := fun x _ => by
      dsimp only [g]
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S f g
    rw [hsum1, Finset.sum_congr rfl hf2, Finset.sum_congr rfl hg2] at hsq
    exact hsq
  have hsum_nn : 0 ≤ ∑ x ∈ S, ((ball S x (d - 1)).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hreal : (S.card : ℝ) ^ 2 ≤
      (C.card : ℝ) * ∑ x ∈ S, ((ball S x (d - 1)).card : ℝ) := by
    calc (S.card : ℝ) ^ 2
        ≤ (∑ x ∈ S, ((ball S x (d - 1)).card : ℝ)) *
          (∑ x ∈ S, (1 : ℝ) / ((ball S x (d - 1)).card : ℝ)) := hcs
      _ ≤ (∑ x ∈ S, ((ball S x (d - 1)).card : ℝ)) * (C.card : ℝ) :=
          mul_le_mul_of_nonneg_left hCsum hsum_nn
      _ = (C.card : ℝ) * ∑ x ∈ S, ((ball S x (d - 1)).card : ℝ) := mul_comm _ _
  exact_mod_cast hreal

/-! ### Part 2: Exact ball and constant-weight shell cardinalities -/

private lemma card_dist_eq {n : ℕ} (x : Fin n → Bool) (t : ℕ) :
    (Finset.univ.filter fun y : Fin n → Bool => distance x y = t).card = Nat.choose n t := by
  have hbij : (Finset.univ.filter fun y : Fin n → Bool => distance x y = t).card =
      ((Finset.univ : Finset (Fin n)).powersetCard t).card := by
    refine Finset.card_bij (fun y _ => diffSet x y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hy⟩
    · intro y₁ _ y₂ _ h
      rw [← flip_diffSet x y₁, h, flip_diffSet x y₂]
    · intro A hA
      have hAc : A.card = t := (Finset.mem_powersetCard.mp hA).2
      refine ⟨flip x A, ?_, diffSet_flip x A⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [distance_eq_diffSet_card, diffSet_flip, hAc]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_ball_univ {n : ℕ} (x : Fin n → Bool) (r : ℕ) :
    (ball Finset.univ x r).card = vol n r := by
  have hpart : ball Finset.univ x r =
      (Finset.range (r + 1)).biUnion fun t =>
        Finset.univ.filter fun y : Fin n → Bool => distance x y = t := by
    ext y
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · intro h; exact ⟨distance x y, by omega, rfl⟩
    · rintro ⟨t, ht, rfl⟩; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (r + 1)) : Set ℕ) fun t =>
      Finset.univ.filter fun y : Fin n → Bool => distance x y = t := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    rw [← hy₁, hy₂]
  rw [hpart, Finset.card_biUnion hdisj]
  simp only [vol]
  exact Finset.sum_congr rfl fun t _ => card_dist_eq x t

private lemma ball_gv {n d D : ℕ} (hd : 1 ≤ d) :
    ∃ C : Finset (Fin n → Bool), valid d D C ∧
      vol n (D / 2) ≤ C.card * vol n (d - 1) := by
  let z : Fin n → Bool := fun _ => false
  let S : Finset (Fin n → Bool) := ball Finset.univ z (D / 2)
  have hdiam : ∀ u ∈ S, ∀ v ∈ S, distance u v ≤ D := by
    intro u hu v hv
    simp only [S, ball, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have htri := distance_triangle u z v
    rw [distance_symm u z] at htri
    omega
  obtain ⟨C, _, hCval, hCbd⟩ := gu_fuja S hd hdiam
  refine ⟨C, hCval, ?_⟩
  have hScard : S.card = vol n (D / 2) := card_ball_univ z (D / 2)
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨z, by
    simp only [S, ball, Finset.mem_filter, Finset.mem_univ, true_and, distance_self]; omega⟩
  have hsum_le : ∑ x ∈ S, (ball S x (d - 1)).card ≤ S.card * vol n (d - 1) := by
    calc ∑ x ∈ S, (ball S x (d - 1)).card
        ≤ ∑ _x ∈ S, vol n (d - 1) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← card_ball_univ x (d - 1)]
          exact Finset.card_le_card (by
            intro y hy; simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact hy.2)
      _ = S.card * vol n (d - 1) := by simp
  have hmul : S.card * S.card ≤ S.card * (C.card * vol n (d - 1)) := by
    calc S.card * S.card = S.card ^ 2 := (sq _).symm
      _ ≤ C.card * ∑ x ∈ S, (ball S x (d - 1)).card := hCbd
      _ ≤ C.card * (S.card * vol n (d - 1)) := Nat.mul_le_mul_left _ hsum_le
      _ = S.card * (C.card * vol n (d - 1)) := by ring
  rw [← hScard]
  exact Nat.le_of_mul_le_mul_left hmul hSpos

private lemma card_sphere {n w : ℕ} : (sphere n w).card = Nat.choose n w := by
  have hbij : (sphere n w).card = ((Finset.univ : Finset (Fin n)).powersetCard w).card := by
    refine Finset.card_bij (fun u _ => Finset.univ.filter fun i => u i = true) ?_ ?_ ?_
    · intro u hu
      rw [sphere, Finset.mem_filter] at hu
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu.2⟩
    · intro u₁ _ u₂ _ h
      funext i
      have hi : (u₁ i = true) ↔ (u₂ i = true) := by
        have := Finset.ext_iff.mp h i
        simpa using this
      cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all
    · intro A hA
      have hAc : A.card = w := (Finset.mem_powersetCard.mp hA).2
      refine ⟨fun i => decide (i ∈ A), ?_, ?_⟩
      · rw [sphere, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [wt]
        convert hAc using 2
        ext i; simp
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma wt_eq_distance_false {n : ℕ} (u : Fin n → Bool) :
    wt u = distance (fun _ => false) u := by
  simp only [wt, distance]
  congr 1; ext i; cases u i <;> simp

private lemma card_sphere_dist_eq {n w j : ℕ} (u : Fin n → Bool) (hu : wt u = w) :
    ((sphere n w).filter fun v => distance u v = 2 * j).card =
      Nat.choose w j * Nat.choose (n - w) j := by
  let ones : Finset (Fin n) := Finset.univ.filter fun i => u i = true
  let zeros : Finset (Fin n) := Finset.univ.filter fun i => u i = false
  have hones : ones.card = w := hu
  have hdisj_oz : Disjoint ones zeros := by
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    simp only [ones, zeros, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hunion_oz : ones ∪ zeros = Finset.univ := by
    ext i; simp only [ones, zeros, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases u i <;> simp
  have hzeros : zeros.card = n - w := by
    have hsum : ones.card + zeros.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj_oz, hunion_oz, Finset.card_univ, Fintype.card_fin]
    omega
  have hbij : ((sphere n w).filter fun v => distance u v = 2 * j).card =
      ((ones.powersetCard j) ×ˢ (zeros.powersetCard j)).card := by
    refine Finset.card_bij
      (fun v _ => (diffSet u v ∩ ones, diffSet u v ∩ zeros)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, sphere, Finset.mem_univ, true_and] at hv
      have hvw : wt v = w := hv.1
      have hdist : (diffSet u v).card = 2 * j := hv.2
      let A := diffSet u v ∩ ones
      let B := diffSet u v ∩ zeros
      have hAB_disj : Disjoint A B :=
        hdisj_oz.mono Finset.inter_subset_right Finset.inter_subset_right
      have hAB_union : A ∪ B = diffSet u v := by
        rw [← Finset.inter_union_distrib_left, hunion_oz, Finset.inter_univ]
      have hsumAB : A.card + B.card = 2 * j := by
        rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, hdist]
      have hones_v : (Finset.univ.filter fun i => v i = true) = (ones \ A) ∪ B := by
        ext i
        simp only [A, B, ones, zeros, diffSet, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        cases h1 : u i <;> cases h2 : v i <;> simp
      have hdisj_v : Disjoint (ones \ A) B :=
        hdisj_oz.mono Finset.sdiff_subset Finset.inter_subset_right
      have hwv_eq : (ones \ A).card + B.card = w := by
        have := congrArg Finset.card hones_v
        rw [Finset.card_union_of_disjoint hdisj_v] at this
        exact this.symm.trans hvw
      have hAs : A ⊆ ones := Finset.inter_subset_right
      have hAs_card := Finset.card_sdiff_of_subset hAs
      have hAl_le := Finset.card_le_card hAs
      have hAcard : A.card = j := by omega
      have hBcard : B.card = j := by omega
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hAcard⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hBcard⟩⟩
    · intro v₁ _ v₂ _ h
      have h1 : diffSet u v₁ ∩ ones = diffSet u v₂ ∩ ones := congrArg Prod.fst h
      have h2 : diffSet u v₁ ∩ zeros = diffSet u v₂ ∩ zeros := congrArg Prod.snd h
      have hD : diffSet u v₁ = diffSet u v₂ := by
        calc diffSet u v₁
            = diffSet u v₁ ∩ (ones ∪ zeros) := by rw [hunion_oz, Finset.inter_univ]
          _ = (diffSet u v₁ ∩ ones) ∪ (diffSet u v₁ ∩ zeros) := Finset.inter_union_distrib_left _ _ _
          _ = (diffSet u v₂ ∩ ones) ∪ (diffSet u v₂ ∩ zeros) := by rw [h1, h2]
          _ = diffSet u v₂ ∩ (ones ∪ zeros) := (Finset.inter_union_distrib_left _ _ _).symm
          _ = diffSet u v₂ := by rw [hunion_oz, Finset.inter_univ]
      rw [← flip_diffSet u v₁, hD, flip_diffSet u v₂]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
      rcases Finset.mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
      rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
      let v := flip u (p.1 ∪ p.2)
      have hdisj_AB : Disjoint p.1 p.2 := hdisj_oz.mono hAsub hBsub
      have hdv : diffSet u v = p.1 ∪ p.2 := diffSet_flip u (p.1 ∪ p.2)
      have hones_v : (Finset.univ.filter fun i => v i = true) = (ones \ p.1) ∪ p.2 := by
        ext i
        simp only [v, flip, ones, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi1 : i ∈ p.1
        · have hiu : u i = true := by simpa [ones] using hAsub hi1
          have hi2 : i ∉ p.2 := Finset.disjoint_left.mp hdisj_AB hi1
          simp [hi1, hi2, hiu]
        · by_cases hi2 : i ∈ p.2
          · have hiu : u i = false := by simpa [zeros] using hBsub hi2
            simp [hi1, hi2, hiu]
          · simp [hi1, hi2]
      have hwt_v : wt v = w := by
        have hdisj_v : Disjoint (ones \ p.1) p.2 := hdisj_oz.mono Finset.sdiff_subset hBsub
        rw [wt, hones_v, Finset.card_union_of_disjoint hdisj_v]
        have := Finset.card_sdiff_of_subset hAsub
        have := Finset.card_le_card hAsub
        omega
      refine ⟨v, ?_, ?_⟩
      · rw [Finset.mem_filter, sphere, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hwt_v⟩, ?_⟩
        rw [distance_eq_diffSet_card, hdv, Finset.card_union_of_disjoint hdisj_AB, hAcard, hBcard]
        omega
      · ext i
        · simp only [hdv, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, ho⟩
            · exact h1
            · exact (Finset.disjoint_left.mp hdisj_oz ho (hBsub h2)).elim
          · intro h1; exact ⟨Or.inl h1, hAsub h1⟩
        · simp only [hdv, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hz⟩
            · exact (Finset.disjoint_left.mp hdisj_oz (hAsub h1) hz).elim
            · exact h2
          · intro h2; exact ⟨Or.inr h2, hBsub h2⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hones, hzeros]

private lemma sphere_dist_even {n w : ℕ} {u v : Fin n → Bool}
    (hu : wt u = w) (hv : wt v = w) : Even (distance u v) := by
  let ones : Finset (Fin n) := Finset.univ.filter fun i => u i = true
  let zeros : Finset (Fin n) := Finset.univ.filter fun i => u i = false
  let A := diffSet u v ∩ ones
  let B := diffSet u v ∩ zeros
  have hdisj_oz : Disjoint ones zeros := by
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    simp only [ones, zeros, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hunion_oz : ones ∪ zeros = Finset.univ := by
    ext i; simp only [ones, zeros, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases u i <;> simp
  have hAB_disj : Disjoint A B :=
    hdisj_oz.mono Finset.inter_subset_right Finset.inter_subset_right
  have hAB_union : A ∪ B = diffSet u v := by
    rw [← Finset.inter_union_distrib_left, hunion_oz, Finset.inter_univ]
  have hones_v : (Finset.univ.filter fun i => v i = true) = (ones \ A) ∪ B := by
    ext i
    simp only [A, B, ones, zeros, diffSet, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1 : u i <;> cases h2 : v i <;> simp
  have hdisj_v : Disjoint (ones \ A) B :=
    hdisj_oz.mono Finset.sdiff_subset Finset.inter_subset_right
  have hwv_eq : (ones \ A).card + B.card = w := by
    have := congrArg Finset.card hones_v
    rw [Finset.card_union_of_disjoint hdisj_v] at this
    exact this.symm.trans hv
  have hAs : A ⊆ ones := Finset.inter_subset_right
  have hAs_card := Finset.card_sdiff_of_subset hAs
  have hAl_le := Finset.card_le_card hAs
  have hones_c : ones.card = w := hu
  have hAeqB : A.card = B.card := by omega
  refine ⟨A.card, ?_⟩
  rw [distance_eq_diffSet_card, ← hAB_union, Finset.card_union_of_disjoint hAB_disj, hAeqB]

private lemma card_ball_sphere {n w r : ℕ} (u : Fin n → Bool) (hu : wt u = w) :
    (ball (sphere n w) u r).card =
      ∑ j ∈ Finset.range (r / 2 + 1), Nat.choose w j * Nat.choose (n - w) j := by
  have hpart : ball (sphere n w) u r =
      (Finset.range (r / 2 + 1)).biUnion fun j =>
        (sphere n w).filter fun v => distance u v = 2 * j := by
    ext v
    simp only [ball, sphere, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · rintro ⟨hv, hle⟩
      rcases sphere_dist_even hu hv with ⟨j, hj⟩
      exact ⟨j, by omega, hv, by omega⟩
    · rintro ⟨j, hj, hv, hdist⟩
      exact ⟨hv, by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (r / 2 + 1)) : Set ℕ) fun j =>
      (sphere n w).filter fun v => distance u v = 2 * j := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
    simp only [Finset.mem_filter] at hv₁ hv₂
    have : 2 * j₁ = 2 * j₂ := hv₁.2.symm.trans hv₂.2
    omega
  rw [hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun j _ => card_sphere_dist_eq u hu

private lemma const_weight_gv {n d D w : ℕ} (hd : 1 ≤ d) (hw : w ≤ n) (hD : 2 * w ≤ D) :
    ∃ C : Finset (Fin n → Bool), valid d D C ∧
      Nat.choose n w ≤
        C.card * ∑ j ∈ Finset.range ((d - 1) / 2 + 1),
          Nat.choose w j * Nat.choose (n - w) j := by
  let S := sphere n w
  have hdiam : ∀ u ∈ S, ∀ v ∈ S, distance u v ≤ D := by
    intro u hu v hv
    simp only [S, sphere, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have htri := distance_triangle u (fun _ => false) v
    rw [distance_symm u (fun _ => false), ← wt_eq_distance_false, ← wt_eq_distance_false] at htri
    omega
  obtain ⟨C, _, hCval, hCbd⟩ := gu_fuja S hd hdiam
  refine ⟨C, hCval, ?_⟩
  let q := ∑ j ∈ Finset.range ((d - 1) / 2 + 1), Nat.choose w j * Nat.choose (n - w) j
  have hScard : S.card = Nat.choose n w := card_sphere
  have hSpos : 0 < S.card := by rw [hScard]; exact Nat.choose_pos hw
  have hsum : ∑ x ∈ S, (ball S x (d - 1)).card = S.card * q := by
    calc ∑ x ∈ S, (ball S x (d - 1)).card
        = ∑ _x ∈ S, q := Finset.sum_congr rfl fun x hx => by
          have hwx : wt x = w := (Finset.mem_filter.mp hx).2
          exact card_ball_sphere x hwx
      _ = S.card * q := by simp
  rw [hsum] at hCbd
  have hmul : S.card * S.card ≤ S.card * (C.card * q) := by
    calc S.card * S.card = S.card ^ 2 := (sq _).symm
      _ ≤ C.card * (S.card * q) := hCbd
      _ = S.card * (C.card * q) := by ring
  rw [← hScard]
  exact Nat.le_of_mul_le_mul_left hmul hSpos

/-! ### Part 3: Binary entropy and elementary binomial bounds -/

private lemma binH_zero : binH 0 = 0 := by simp [binH]

private lemma binH_one : binH 1 = 0 := by simp [binH]

private lemma binH_symm (p : ℝ) : binH (1 - p) = binH p := by
  simp only [binH]; ring_nf

private lemma binH_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binH p := by
  unfold binH
  have hterm : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ -x * Real.logb 2 x := by
    intro x hx0 hx1
    rcases eq_or_lt_of_le hx0 with rfl | hpos
    · simp
    · have hlog : Real.logb 2 x ≤ 0 := Real.logb_nonpos (by norm_num) hpos.le hx1
      nlinarith
  linarith [hterm p h0 h1, hterm (1 - p) (by linarith) (by linarith)]

private lemma continuousOn_binH : ContinuousOn binH (Set.Icc 0 1) := by
  have hlog : ∀ x : ℝ, Real.logb 2 x = Real.log x / Real.log 2 := fun _ => rfl
  have hcont : Continuous (fun p : ℝ =>
      -(p * Real.log p) / Real.log 2 - ((1 - p) * Real.log (1 - p)) / Real.log 2) := by
    refine Continuous.sub ?_ ?_
    · exact (Real.continuous_mul_log.neg).div_const _
    · exact (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).div_const _
  refine (hcont.continuousOn).congr fun p _ => ?_
  simp only [binH, hlog]; ring

private lemma binH_mono_on_half : MonotoneOn binH (Set.Icc 0 (1 / 2)) := by
  have hdiff : ∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt binH (Real.log ((1 - p) / p) / Real.log 2) p := by
    intro p ⟨hp0, hp1⟩
    have hp1' : 0 < 1 - p := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => -x * Real.log x) (-Real.log p - 1) p := by
      refine ((hasDerivAt_id p).neg.fun_mul (Real.hasDerivAt_log hp0.ne')).congr_deriv ?_
      have hmul : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
      change -1 * Real.log p + -p * p⁻¹ = -Real.log p - 1
      rw [show -p * p⁻¹ = -(p * p⁻¹) by ring, hmul]; ring
    have hd2 : HasDerivAt (fun x : ℝ => -(1 - x) * Real.log (1 - x)) (Real.log (1 - p) + 1) p := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
        simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
      refine (hsub.neg.fun_mul ((Real.hasDerivAt_log hp1'.ne').comp p hsub)).congr_deriv ?_
      have hmul : (1 - p) * (1 - p)⁻¹ = 1 := mul_inv_cancel₀ hp1'.ne'
      change -(-1) * Real.log (1 - p) + -(1 - p) * ((1 - p)⁻¹ * -1) = Real.log (1 - p) + 1
      rw [show -(1 - p) * ((1 - p)⁻¹ * -1) = (1 - p) * (1 - p)⁻¹ by ring, hmul]; ring
    have hsum : HasDerivAt (fun x : ℝ => (-x * Real.log x + -(1 - x) * Real.log (1 - x)) / Real.log 2)
        (((-Real.log p - 1) + (Real.log (1 - p) + 1)) / Real.log 2) p :=
      (hd1.add hd2).div_const (Real.log 2)
    have hfn : (fun x : ℝ => (-x * Real.log x + -(1 - x) * Real.log (1 - x)) / Real.log 2) = binH := by
      ext x; simp only [binH, Real.logb]; ring
    rw [hfn] at hsum
    convert hsum using 1
    rw [Real.log_div hp1'.ne' hp0.ne']
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
  · exact continuousOn_binH.mono (Set.Icc_subset_Icc_right (by norm_num))
  · intro p hp
    rw [interior_Icc] at hp
    exact (hdiff p hp).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    rw [(hdiff p hp).deriv]
    refine div_nonneg ?_ (Real.log_nonneg (by norm_num))
    exact Real.log_nonneg (by rw [one_le_div hp.1]; linarith [hp.2])

private lemma rpow_two_binH {n k : ℕ} (hn : 1 ≤ n) (hk0 : 1 ≤ k) (hkn : k < n) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    p ^ k * (1 - p) ^ (n - k) = (2 : ℝ) ^ (-(n : ℝ) * binH p) := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have hp_pos : 0 < p := div_pos hk_pos hn_pos
  have h1p_eq : 1 - p = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hkn.le]; dsimp only [p]; field_simp [hn_pos.ne']
  have h1p_pos : 0 < 1 - p := by rw [h1p_eq]; exact div_pos hnk_pos hn_pos
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hlog : Real.logb 2 (p ^ k * (1 - p) ^ (n - k)) = -(n : ℝ) * binH p := by
    rw [Real.logb_mul (pow_pos hp_pos k).ne' (pow_pos h1p_pos (n - k)).ne',
      Real.logb_pow, Real.logb_pow, Nat.cast_sub hkn.le]
    dsimp only [binH, p]
    field_simp [hn_pos.ne']
    ring
  rw [← hlog, Real.rpow_logb h2_pos (by norm_num) (mul_pos (pow_pos hp_pos k) (pow_pos h1p_pos (n - k)))]

private lemma choose_le_two_pow_binH {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (Nat.choose n k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binH ((k : ℝ) / (n : ℝ))) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp [binH_zero]
  rcases eq_or_lt_of_le hkn with rfl | hk_lt
  · have hk0' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    simp [div_self hk0', binH_one]
  let p : ℝ := (k : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp_nn : 0 ≤ p := by positivity
  have h1p_nn : 0 ≤ 1 - p := by
    dsimp only [p]; rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hkn
  have hbin : (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) ≤ 1 := by
    calc (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k))
        = p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ) := mul_comm _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (Nat.choose n j : ℝ) :=
          Finset.single_le_sum
            (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg hp_nn j) (pow_nonneg h1p_nn _))
              (Nat.cast_nonneg _))
            (Finset.mem_range.mpr (by omega))
      _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
      _ = 1 := by ring
  have hpow := rpow_two_binH hn hk_pos hk_lt
  change p ^ k * (1 - p) ^ (n - k) = (2 : ℝ) ^ (-(n : ℝ) * binH p) at hpow
  rw [hpow] at hbin
  have hmul : (2 : ℝ) ^ ((n : ℝ) * binH p) * (2 : ℝ) ^ (-(n : ℝ) * binH p) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * binH p) := Real.rpow_pos_of_pos (by norm_num) _
  calc (Nat.choose n k : ℝ)
      = (Nat.choose n k : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) * binH p) * (2 : ℝ) ^ ((n : ℝ) * binH p)) := by
        rw [mul_comm ((2 : ℝ) ^ _), hmul, mul_one]
    _ = ((Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * binH p)) * (2 : ℝ) ^ ((n : ℝ) * binH p) := by ring
    _ ≤ 1 * (2 : ℝ) ^ ((n : ℝ) * binH p) := mul_le_mul_of_nonneg_right hbin hpos.le
    _ = (2 : ℝ) ^ ((n : ℝ) * binH p) := one_mul _

private lemma two_pow_binH_le_mul_choose {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * binH ((k : ℝ) / (n : ℝ))) ≤ ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp [binH_zero]
  rcases eq_or_lt_of_le hkn with rfl | hk_lt
  · have hk0' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    simp [div_self hk0', binH_one]
  let p : ℝ := (k : ℝ) / (n : ℝ)
  let t : ℕ → ℝ := fun j => p ^ j * (1 - p) ^ (n - j) * (Nat.choose n j : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1p_eq : 1 - p = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hkn]; dsimp only [p]; field_simp [hn_pos.ne']
  have hp_pos : 0 < p := div_pos (by exact_mod_cast hk_pos) hn_pos
  have h1p_pos : 0 < 1 - p := by
    rw [h1p_eq]; exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hk_lt) hn_pos
  have hstep : ∀ j < n, ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * t (j + 1) =
      ((n - j : ℕ) : ℝ) * (k : ℝ) * t j := by
    intro j hj
    dsimp only [t]
    have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ) =
        ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by
      have := Nat.choose_succ_right_eq n j
      have hcast : ((Nat.choose n (j + 1) * (j + 1) : ℕ) : ℝ) =
          ((Nat.choose n j * (n - j) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast ⊢
      rw [Nat.cast_sub hj.le] at hcast ⊢
      linarith
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ (1 - p), pow_succ p]
    have hp_k : (n : ℝ) * p = (k : ℝ) := by dsimp only [p]; field_simp [hn_pos.ne']
    have h1p_nk : (n : ℝ) * (1 - p) = ((n - k : ℕ) : ℝ) := by rw [h1p_eq]; field_simp [hn_pos.ne']
    calc ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) *
            (p ^ j * p * (1 - p) ^ (n - (j + 1)) * (Nat.choose n (j + 1) : ℝ))
        = ((n - k : ℕ) : ℝ) * p * p ^ j * (1 - p) ^ (n - (j + 1)) *
            (((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ)) := by ring
      _ = ((n - k : ℕ) : ℝ) * p * p ^ j * (1 - p) ^ (n - (j + 1)) *
            (((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ)) := by rw [hch]
      _ = ((n - j : ℕ) : ℝ) * (n : ℝ) * (1 - p) * p *
            (p ^ j * (1 - p) ^ (n - (j + 1)) * (Nat.choose n j : ℝ)) := by
            rw [← h1p_nk]; ring
      _ = ((n - j : ℕ) : ℝ) * ((n : ℝ) * p) *
            (p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p)) * (Nat.choose n j : ℝ)) := by ring
      _ = ((n - j : ℕ) : ℝ) * (k : ℝ) *
            (p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p)) * (Nat.choose n j : ℝ)) := by rw [hp_k]
      _ = ((n - (j + 1) + 1 : ℕ) : ℝ) * (k : ℝ) *
            (p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p)) * (Nat.choose n j : ℝ)) := by rw [hsub]
  have ht_le_up : ∀ j, j ≤ k → t j ≤ t k := by
    intro j hj
    induction hdiff : k - j generalizing j with
    | zero =>
      have : j = k := by omega
      subst this; exact le_rfl
    | succ m ih =>
      have hlt : j < k := by omega
      have h1 := hstep j (by omega)
      have hcoeff : ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) * (k : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn, Nat.cast_sub (by omega : j ≤ n)]
        have hj' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
        have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        nlinarith
      have hpos_c : 0 < ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos j) (Nat.sub_pos_of_lt hk_lt)
      have ht_nn : 0 ≤ t j := by dsimp only [t]; positivity
      have hle_next : t j ≤ t (j + 1) := by
        have hmul : ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * t j ≤
            ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * t (j + 1) := by
          calc ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * t j
              ≤ ((n - j : ℕ) : ℝ) * (k : ℝ) * t j := mul_le_mul_of_nonneg_right hcoeff ht_nn
            _ = ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * t (j + 1) := h1.symm
        exact le_of_mul_le_mul_left hmul hpos_c
      exact hle_next.trans (ih (j + 1) (by omega) (by omega))
  have ht_le_dn : ∀ j, k ≤ j → j ≤ n → t j ≤ t k := by
    intro j hkj hjn
    induction hdiff : j - k generalizing j with
    | zero =>
      have : j = k := by omega
      subst this; exact le_rfl
    | succ m ih =>
      have hgt : k < j := by omega
      let i := j - 1
      have hi_eq : j = i + 1 := by omega
      have h1 := hstep i (by omega)
      have hcoeff : ((n - i : ℕ) : ℝ) * (k : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn, Nat.cast_sub (by omega : i ≤ n)]
        have hi' : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show k ≤ i by omega)
        have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        nlinarith
      have hpos_c : 0 < ((i + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos i) (Nat.sub_pos_of_lt hk_lt)
      have ht_nn : 0 ≤ t i := by dsimp only [t]; positivity
      have hle_prev : t (i + 1) ≤ t i := by
        have hmul : ((i + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * t (i + 1) ≤
            ((i + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * t i := by
          calc ((i + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * t (i + 1)
              = ((n - i : ℕ) : ℝ) * (k : ℝ) * t i := h1
            _ ≤ ((i + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * t i :=
                mul_le_mul_of_nonneg_right hcoeff ht_nn
        exact le_of_mul_le_mul_left hmul hpos_c
      rw [hi_eq]
      exact hle_prev.trans (ih i (by omega) (by omega) (by omega))
  have hsum_le : 1 ≤ ((n + 1 : ℕ) : ℝ) * t k := by
    calc (1 : ℝ) = (p + (1 - p)) ^ n := by ring
      _ = ∑ j ∈ Finset.range (n + 1), t j := add_pow p (1 - p) n
      _ ≤ ∑ _j ∈ Finset.range (n + 1), t k := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rcases le_or_gt j k with hle | hgt
          · exact ht_le_up j hle
          · exact ht_le_dn j hgt.le hjn
      _ = ((n + 1 : ℕ) : ℝ) * t k := by simp
  have hpow := rpow_two_binH hn hk_pos hk_lt
  change p ^ k * (1 - p) ^ (n - k) = (2 : ℝ) ^ (-(n : ℝ) * binH p) at hpow
  have htk : t k = (2 : ℝ) ^ (-(n : ℝ) * binH p) * (Nat.choose n k : ℝ) := by
    dsimp only [t]; rw [hpow]
  rw [htk] at hsum_le
  have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * binH p) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : (2 : ℝ) ^ ((n : ℝ) * binH p) * (2 : ℝ) ^ (-(n : ℝ) * binH p) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
  calc (2 : ℝ) ^ ((n : ℝ) * binH p)
      = (2 : ℝ) ^ ((n : ℝ) * binH p) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * binH p) *
        (((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) * binH p) * (Nat.choose n k : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le hpos.le
    _ = ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) *
        ((2 : ℝ) ^ ((n : ℝ) * binH p) * (2 : ℝ) ^ (-(n : ℝ) * binH p)) := by ring
    _ = ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by rw [hmul, mul_one]

private lemma poly_le_rpow_two (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (c * (n : ℝ)) := by
  have htend : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (c * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hlog2 : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
    have hlin : Filter.Tendsto (fun x : ℝ => x ^ 2 / Real.exp (c * Real.log 2 * x))
        Filter.atTop (nhds 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have hscale : Filter.Tendsto (fun x : ℝ => c * Real.log 2 * x) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hlog2 Filter.tendsto_id
      have hcomp := (h.comp hscale).const_mul ((c * Real.log 2) ^ 2)⁻¹
      simp only [mul_zero] at hcomp
      refine hcomp.congr fun x => ?_
      dsimp only [Function.comp]
      rw [Real.exp_neg]
      field_simp [hlog2.ne']
    have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hsub := (hlin.comp hnat).const_mul (Real.exp (c * Real.log 2))
    simp only [mul_zero] at hsub
    refine hsub.congr fun n => ?_
    dsimp only [Function.comp]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_add, Nat.cast_one]
    have hexp : Real.exp (c * Real.log 2 * ((n : ℝ) + 1)) =
        Real.exp (c * Real.log 2) * Real.exp (Real.log 2 * (c * (n : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    field_simp [(Real.exp_pos _).ne']
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((n + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (c * (n : ℝ)) < 1 :=
    htend.eventually (gt_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun n hn => ?_⟩
  have h := (hN₀ n hn).le
  have hpos : 0 < (2 : ℝ) ^ (c * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  rwa [div_le_one hpos] at h

private lemma tendsto_floor_div (c : ℝ) (hc : 0 ≤ c) :
    Filter.Tendsto (fun n : ℕ => (Nat.floor (c * (n : ℝ)) : ℝ) / (n : ℝ))
      Filter.atTop (nhds c) := by
  have hlo : ∀ᶠ n : ℕ in Filter.atTop, c - 1 / (n : ℝ) ≤ (Nat.floor (c * (n : ℝ)) : ℝ) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfl : c * (n : ℝ) - 1 < (Nat.floor (c * (n : ℝ)) : ℝ) := Nat.sub_one_lt_floor _
    rw [le_div_iff₀ hn_pos]
    have : (c - 1 / (n : ℝ)) * (n : ℝ) = c * (n : ℝ) - 1 := by field_simp [hn_pos.ne']
    linarith
  have hhi : ∀ᶠ n : ℕ in Filter.atTop, (Nat.floor (c * (n : ℝ)) : ℝ) / (n : ℝ) ≤ c := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfl : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) :=
      Nat.floor_le (mul_nonneg hc (Nat.cast_nonneg n))
    rw [div_le_iff₀ hn_pos]; linarith
  have hlow_t : Filter.Tendsto (fun n : ℕ => c - 1 / (n : ℝ)) Filter.atTop (nhds c) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds hlo hhi

private lemma tendsto_ceil_sub_one_div (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => ((Nat.ceil (c * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds c) := by
  have hlo : ∀ᶠ n : ℕ in Filter.atTop,
      c - 1 / (n : ℝ) ≤ ((Nat.ceil (c * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hce_pos : 1 ≤ Nat.ceil (c * (n : ℝ)) := Nat.one_le_iff_ne_zero.mpr <| by
      intro h; have := Nat.ceil_eq_zero.mp h; nlinarith
    rw [Nat.cast_sub hce_pos, Nat.cast_one, le_div_iff₀ hn_pos]
    have hce : c * (n : ℝ) ≤ (Nat.ceil (c * (n : ℝ)) : ℝ) := Nat.le_ceil _
    have : (c - 1 / (n : ℝ)) * (n : ℝ) = c * (n : ℝ) - 1 := by field_simp [hn_pos.ne']
    linarith
  have hhi : ∀ᶠ n : ℕ in Filter.atTop,
      ((Nat.ceil (c * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ) ≤ c := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hce_pos : 1 ≤ Nat.ceil (c * (n : ℝ)) := Nat.one_le_iff_ne_zero.mpr <| by
      intro h; have := Nat.ceil_eq_zero.mp h; nlinarith
    rw [Nat.cast_sub hce_pos, Nat.cast_one, div_le_iff₀ hn_pos]
    have hce : (Nat.ceil (c * (n : ℝ)) : ℝ) < c * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hc.le (Nat.cast_nonneg n))
    linarith
  have hlow_t : Filter.Tendsto (fun n : ℕ => c - 1 / (n : ℝ)) Filter.atTop (nhds c) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds hlo hhi

private lemma tendsto_binH_at (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop (nhds c))
    (hmem : ∀ᶠ n in Filter.atTop, f n ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun n => binH (f n)) Filter.atTop (nhds (binH c)) := by
  exact (continuousOn_binH c ⟨hc0, hc1⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hf hmem)

private lemma choose_le_of_le_half {n t m : ℕ} (hm : 2 * m ≤ n) (htm : t ≤ m) :
    Nat.choose n t ≤ Nat.choose n m := by
  induction hdiff : m - t generalizing t with
  | zero =>
    have : t = m := by omega
    subst this; exact le_rfl
  | succ k ih =>
    have hlt : t < m := by omega
    have hstep := Nat.choose_succ_right_eq n t
    have hle_succ : Nat.choose n t ≤ Nat.choose n (t + 1) := by
      have hmul : Nat.choose n t * (t + 1) ≤ Nat.choose n (t + 1) * (t + 1) := by
        rw [hstep]
        exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos t)
    exact hle_succ.trans (ih (by omega) (by omega))

/-! ### Part 4: Asymptotic rate bounds -/

private lemma asymp_ball_gv :
    ∀ α δ ε : ℝ, 0 < α → α < δ / 2 → δ ≤ 1 → 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ C : Finset (Fin n → Bool),
        (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
          α * n ≤ (distance u v : ℝ) ∧ (distance u v : ℝ) ≤ δ * n) ∧
        (2 : ℝ) ^ ((binH (δ / 2) - binH α - ε) * n) ≤ (C.card : ℝ) := by
  intro α δ ε hα hαδ hδ1 hε
  have hδ_pos : 0 < δ := by linarith
  have hlim_r : Filter.Tendsto (fun n : ℕ => (Nat.floor (δ / 2 * (n : ℝ)) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (δ / 2)) := tendsto_floor_div (δ / 2) (by linarith)
  have hlim_m : Filter.Tendsto (fun n : ℕ => ((Nat.ceil (α * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds α) := tendsto_ceil_sub_one_div α hα
  have hmem_r : ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.floor (δ / 2 * (n : ℝ)) : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
    have := Nat.floor_le (show 0 ≤ δ / 2 * (n : ℝ) by positivity)
    nlinarith
  have hmem_m : ∀ᶠ n : ℕ in Filter.atTop,
      ((Nat.ceil (α * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hce_pos : 1 ≤ Nat.ceil (α * (n : ℝ)) := Nat.one_le_iff_ne_zero.mpr <| by
      intro h; have := Nat.ceil_eq_zero.mp h; nlinarith
    refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
    rw [Nat.cast_sub hce_pos, Nat.cast_one]
    have := Nat.ceil_lt_add_one (show 0 ≤ α * (n : ℝ) by positivity)
    nlinarith
  have hHr := tendsto_binH_at (δ / 2) (by linarith) (by linarith) hlim_r hmem_r
  have hHm := tendsto_binH_at α hα.le (by linarith) hlim_m hmem_m
  have hdiff : ∀ᶠ n : ℕ in Filter.atTop,
      binH (δ / 2) - binH α - ε / 2 <
        binH ((Nat.floor (δ / 2 * (n : ℝ)) : ℝ) / (n : ℝ)) -
        binH (((Nat.ceil (α * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ)) :=
    (hHr.sub hHm).eventually (lt_mem_nhds (by linarith))
  obtain ⟨N₁, hN₁⟩ := poly_le_rpow_two (ε / 2) (by linarith)
  have hα_half : ∀ᶠ n : ℕ in Filter.atTop, 2 * (Nat.ceil (α * (n : ℝ)) - 1) ≤ n := by
    have : ∀ᶠ n : ℕ in Filter.atTop,
        ((Nat.ceil (α * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ) < 1 / 2 :=
      hlim_m.eventually (gt_mem_nhds (by linarith))
    filter_upwards [this, Filter.eventually_ge_atTop 1] with n hn h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1
    rw [div_lt_iff₀ hn_pos] at hn
    exact_mod_cast (show (2 : ℝ) * ((Nat.ceil (α * (n : ℝ)) - 1 : ℕ) : ℝ) ≤ (n : ℝ) by linarith)
  have hcomb := hdiff.and (hα_half.and (Filter.eventually_ge_atTop (max 1 N₁)))
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨N₀, hN₀⟩ := hcomb
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hH, hm_half, hge⟩ := hN₀ n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hge
  have hnN₁ : N₁ ≤ n := le_trans (le_max_right _ _) hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let d := Nat.ceil (α * (n : ℝ))
  let D := Nat.floor (δ * (n : ℝ))
  let r := Nat.floor (δ / 2 * (n : ℝ))
  let m := d - 1
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr <| by
    intro h; have := Nat.ceil_eq_zero.mp h; nlinarith
  have hr_le_D2 : r ≤ D / 2 := by
    apply Nat.le_div_iff_mul_le (by norm_num : 0 < 2) |>.mpr
    have hr' : (r : ℝ) ≤ δ / 2 * (n : ℝ) := Nat.floor_le (by positivity)
    have : ((2 * r : ℕ) : ℝ) ≤ δ * (n : ℝ) := by push_cast; linarith
    have : 2 * r ≤ D := Nat.le_floor this
    linarith
  have hr_le_n : r ≤ n := by
    have hr' : (r : ℝ) ≤ δ / 2 * (n : ℝ) := Nat.floor_le (by positivity)
    have : (r : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hm_le_n : m ≤ n := by omega
  obtain ⟨C, hCval, hCbd⟩ := ball_gv (n := n) (d := d) (D := D) hd1
  refine ⟨C, fun u hu v hv huv => ?_, ?_⟩
  · obtain ⟨hlo, hhi⟩ := hCval u hu v hv huv
    refine ⟨?_, ?_⟩
    · exact (Nat.le_ceil _).trans (by exact_mod_cast hlo)
    · exact (by exact_mod_cast hhi : (distance u v : ℝ) ≤ (D : ℝ)).trans
        (Nat.floor_le (by positivity))
  · have hvol_lo : (Nat.choose n r : ℝ) ≤ (vol n (D / 2) : ℝ) := by
      have : Nat.choose n r ≤ vol n (D / 2) := by
        dsimp only [vol]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      exact_mod_cast this
    have hvol_hi : (vol n m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (Nat.choose n m : ℝ) := by
      have hnat : vol n m ≤ (n + 1) * Nat.choose n m := by
        calc vol n m = ∑ t ∈ Finset.range (m + 1), Nat.choose n t := rfl
          _ ≤ ∑ _t ∈ Finset.range (m + 1), Nat.choose n m := by
              refine Finset.sum_le_sum fun t ht => ?_
              have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
              exact choose_le_of_le_half (by omega) htm
          _ = (m + 1) * Nat.choose n m := by simp
          _ ≤ (n + 1) * Nat.choose n m := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast hnat
    have hch_lo := two_pow_binH_le_mul_choose hn1 hr_le_n
    have hch_hi := choose_le_two_pow_binH hn1 hm_le_n
    have hCbd_r : (vol n (D / 2) : ℝ) ≤ (C.card : ℝ) * (vol n m : ℝ) := by exact_mod_cast hCbd
    have hchain : (2 : ℝ) ^ ((n : ℝ) * binH ((r : ℝ) / (n : ℝ))) ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 * (C.card : ℝ) *
          (2 : ℝ) ^ ((n : ℝ) * binH ((m : ℝ) / (n : ℝ))) := by
      calc (2 : ℝ) ^ ((n : ℝ) * binH ((r : ℝ) / (n : ℝ)))
          ≤ ((n + 1 : ℕ) : ℝ) * (Nat.choose n r : ℝ) := hch_lo
        _ ≤ ((n + 1 : ℕ) : ℝ) * (vol n (D / 2) : ℝ) :=
            mul_le_mul_of_nonneg_left hvol_lo (Nat.cast_nonneg _)
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((C.card : ℝ) * (vol n m : ℝ)) :=
            mul_le_mul_of_nonneg_left hCbd_r (Nat.cast_nonneg _)
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((C.card : ℝ) * (((n + 1 : ℕ) : ℝ) * (Nat.choose n m : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol_hi (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((C.card : ℝ) * (((n + 1 : ℕ) : ℝ) *
              (2 : ℝ) ^ ((n : ℝ) * binH ((m : ℝ) / (n : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hch_hi (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
        _ = ((n + 1 : ℕ) : ℝ) ^ 2 * (C.card : ℝ) *
              (2 : ℝ) ^ ((n : ℝ) * binH ((m : ℝ) / (n : ℝ))) := by ring
    have hpoly : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) := hN₁ n hnN₁
    have h2pos : 0 < (2 : ℝ) ^ ((n : ℝ) * binH ((m : ℝ) / (n : ℝ))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have h2pos' : 0 < (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hbound : (2 : ℝ) ^ ((n : ℝ) * binH ((r : ℝ) / (n : ℝ))) ≤
        (C.card : ℝ) * (2 : ℝ) ^ ((ε / 2) * (n : ℝ) + (n : ℝ) * binH ((m : ℝ) / (n : ℝ))) := by
      calc (2 : ℝ) ^ ((n : ℝ) * binH ((r : ℝ) / (n : ℝ)))
          ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (C.card : ℝ) *
              (2 : ℝ) ^ ((n : ℝ) * binH ((m : ℝ) / (n : ℝ))) := hchain
        _ ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) * (C.card : ℝ) *
              (2 : ℝ) ^ ((n : ℝ) * binH ((m : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpoly (Nat.cast_nonneg _)) h2pos.le
        _ = (C.card : ℝ) * ((2 : ℝ) ^ ((ε / 2) * (n : ℝ)) *
              (2 : ℝ) ^ ((n : ℝ) * binH ((m : ℝ) / (n : ℝ)))) := by ring
        _ = (C.card : ℝ) * (2 : ℝ) ^ ((ε / 2) * (n : ℝ) + (n : ℝ) * binH ((m : ℝ) / (n : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : (binH (δ / 2) - binH α - ε) * (n : ℝ) +
        ((ε / 2) * (n : ℝ) + (n : ℝ) * binH ((m : ℝ) / (n : ℝ))) ≤
        (n : ℝ) * binH ((r : ℝ) / (n : ℝ)) := by nlinarith
    have hmon : (2 : ℝ) ^ ((binH (δ / 2) - binH α - ε) * (n : ℝ)) *
        (2 : ℝ) ^ ((ε / 2) * (n : ℝ) + (n : ℝ) * binH ((m : ℝ) / (n : ℝ))) ≤
        (C.card : ℝ) * (2 : ℝ) ^ ((ε / 2) * (n : ℝ) + (n : ℝ) * binH ((m : ℝ) / (n : ℝ))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hbound
    exact le_of_mul_le_mul_right hmon (Real.rpow_pos_of_pos (by norm_num) _)

private lemma asymp_cw_gv :
    ∀ α δ ε : ℝ, 0 < α → α ≤ δ / 2 → δ ≤ 1 → 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ C : Finset (Fin n → Bool),
        (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
          α * n ≤ (distance u v : ℝ) ∧ (distance u v : ℝ) ≤ δ * n) ∧
        (2 : ℝ) ^ ((binH (δ / 2) - (δ / 2) * binH (α / δ) -
          (1 - δ / 2) * binH (α / (2 - δ)) - ε) * n) ≤ (C.card : ℝ) := by
  intro α δ ε hα hαδ hδ1 hε
  have hδ_pos : 0 < δ := by linarith
  have h2δ_pos : 0 < 2 - δ := by linarith
  let wfn : ℕ → ℕ := fun n => Nat.floor (δ / 2 * (n : ℝ))
  let jfn : ℕ → ℕ := fun n => (Nat.ceil (α * (n : ℝ)) - 1) / 2
  have hlim_w : Filter.Tendsto (fun n : ℕ => (wfn n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (δ / 2)) := tendsto_floor_div (δ / 2) (by linarith)
  have hlim_nw : Filter.Tendsto (fun n : ℕ => ((n - wfn n : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 - δ / 2)) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hlim_w
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hw_le : wfn n ≤ n := by
      have : (wfn n : ℝ) ≤ δ / 2 * (n : ℝ) := Nat.floor_le (by positivity)
      exact_mod_cast (show (wfn n : ℝ) ≤ (n : ℝ) by nlinarith)
    rw [Nat.cast_sub hw_le]; field_simp [hn_pos.ne']
  have hlim_jn : Filter.Tendsto (fun n : ℕ => (jfn n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (α / 2)) := by
    have hlo : ∀ᶠ n : ℕ in Filter.atTop,
        α / 2 - 1 / (n : ℝ) ≤ (jfn n : ℝ) / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hce_pos : 1 ≤ Nat.ceil (α * (n : ℝ)) := Nat.one_le_iff_ne_zero.mpr <| by
        intro h; have := Nat.ceil_eq_zero.mp h; nlinarith
      have hdiv : Nat.ceil (α * (n : ℝ)) - 1 ≤ 2 * jfn n + 1 := by dsimp only [jfn]; omega
      have hce : α * (n : ℝ) ≤ (Nat.ceil (α * (n : ℝ)) : ℝ) := Nat.le_ceil _
      have hdivr : ((Nat.ceil (α * (n : ℝ)) - 1 : ℕ) : ℝ) ≤ 2 * (jfn n : ℝ) + 1 := by exact_mod_cast hdiv
      rw [Nat.cast_sub hce_pos, Nat.cast_one] at hdivr
      rw [le_div_iff₀ hn_pos]
      have : (α / 2 - 1 / (n : ℝ)) * (n : ℝ) = α / 2 * (n : ℝ) - 1 := by field_simp [hn_pos.ne']
      linarith
    have hhi : ∀ᶠ n : ℕ in Filter.atTop,
        (jfn n : ℝ) / (n : ℝ) ≤ α / 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hce_pos : 1 ≤ Nat.ceil (α * (n : ℝ)) := Nat.one_le_iff_ne_zero.mpr <| by
        intro h; have := Nat.ceil_eq_zero.mp h; nlinarith
      have hdiv : 2 * jfn n ≤ Nat.ceil (α * (n : ℝ)) - 1 := by dsimp only [jfn]; omega
      have hce : (Nat.ceil (α * (n : ℝ)) : ℝ) < α * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hdivr : 2 * (jfn n : ℝ) ≤ ((Nat.ceil (α * (n : ℝ)) - 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
      rw [Nat.cast_sub hce_pos, Nat.cast_one] at hdivr
      rw [div_le_iff₀ hn_pos]; linarith
    have hlow_t : Filter.Tendsto (fun n : ℕ => α / 2 - 1 / (n : ℝ)) Filter.atTop (nhds (α / 2)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds hlo hhi
  have hlim_jw : Filter.Tendsto (fun n : ℕ => (jfn n : ℝ) / (wfn n : ℝ))
      Filter.atTop (nhds (α / δ)) := by
    have h := hlim_jn.div hlim_w (by linarith)
    have hval : (α / 2) / (δ / 2) = α / δ := by field_simp [hδ_pos.ne']
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact div_div_div_cancel_right₀ hn_pos.ne' (jfn n : ℝ) (wfn n : ℝ)
  have hlim_jnw : Filter.Tendsto (fun n : ℕ => (jfn n : ℝ) / ((n - wfn n : ℕ) : ℝ))
      Filter.atTop (nhds (α / (2 - δ))) := by
    have h := hlim_jn.div hlim_nw (by linarith)
    have hval : (α / 2) / (1 - δ / 2) = α / (2 - δ) := by field_simp [h2δ_pos.ne']
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact div_div_div_cancel_right₀ hn_pos.ne' (jfn n : ℝ) ((n - wfn n : ℕ) : ℝ)
  have hw_pos_ev : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ wfn n := by
    have : ∀ᶠ n : ℕ in Filter.atTop, 0 < (wfn n : ℝ) / (n : ℝ) :=
      hlim_w.eventually (lt_mem_nhds (by linarith))
    filter_upwards [this, Filter.eventually_ge_atTop 1] with n hn h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1
    have : (0 : ℝ) < (wfn n : ℝ) := by rwa [div_pos_iff_of_pos_right hn_pos] at hn
    exact Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at this)
  have hjw_half : ∀ᶠ n : ℕ in Filter.atTop, 2 * jfn n ≤ wfn n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hce_pos : 1 ≤ Nat.ceil (α * (n : ℝ)) := Nat.one_le_iff_ne_zero.mpr <| by
      intro h; have := Nat.ceil_eq_zero.mp h; nlinarith
    have hce : (Nat.ceil (α * (n : ℝ)) : ℝ) < α * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2j : ((2 * jfn n : ℕ) : ℝ) ≤ δ / 2 * (n : ℝ) := by
      have hdiv : 2 * jfn n ≤ Nat.ceil (α * (n : ℝ)) - 1 := by dsimp only [jfn]; omega
      have hdivr : ((2 * jfn n : ℕ) : ℝ) ≤ ((Nat.ceil (α * (n : ℝ)) - 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
      rw [Nat.cast_sub hce_pos, Nat.cast_one] at hdivr
      nlinarith
    exact Nat.le_floor h2j
  have hmem_w : ∀ᶠ n : ℕ in Filter.atTop, (wfn n : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
    have := Nat.floor_le (show 0 ≤ δ / 2 * (n : ℝ) by positivity)
    nlinarith
  have hmem_jw : ∀ᶠ n : ℕ in Filter.atTop, (jfn n : ℝ) / (wfn n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hw_pos_ev, hjw_half] with n hwp h2j
    have hwpr : (0 : ℝ) < (wfn n : ℝ) := by exact_mod_cast hwp
    refine ⟨by positivity, (div_le_one hwpr).mpr ?_⟩
    exact_mod_cast (show jfn n ≤ wfn n by omega)
  have hmem_jnw : ∀ᶠ n : ℕ in Filter.atTop,
      (jfn n : ℝ) / ((n - wfn n : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hw_pos_ev, hjw_half, Filter.eventually_ge_atTop 1] with n hwp h2j h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1
    have hw_half : 2 * wfn n ≤ n := by
      have : (wfn n : ℝ) ≤ δ / 2 * (n : ℝ) := Nat.floor_le (by positivity)
      exact_mod_cast (show (2 : ℝ) * (wfn n : ℝ) ≤ (n : ℝ) by nlinarith)
    have hpos : (0 : ℝ) < ((n - wfn n : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - wfn n by omega)
    refine ⟨by positivity, (div_le_one hpos).mpr ?_⟩
    exact_mod_cast (show jfn n ≤ n - wfn n by omega)
  have hHw := tendsto_binH_at (δ / 2) (by linarith) (by linarith) hlim_w hmem_w
  have hHjw := tendsto_binH_at (α / δ) (by positivity)
    ((div_le_one hδ_pos).mpr (by linarith)) hlim_jw hmem_jw
  have hHjnw := tendsto_binH_at (α / (2 - δ)) (by positivity)
    ((div_le_one h2δ_pos).mpr (by linarith)) hlim_jnw hmem_jnw
  have hRate := hHw.sub ((hlim_w.mul hHjw).add (hlim_nw.mul hHjnw))
  have hdiff : ∀ᶠ n : ℕ in Filter.atTop,
      binH (δ / 2) - (δ / 2) * binH (α / δ) - (1 - δ / 2) * binH (α / (2 - δ)) - ε / 2 <
        binH ((wfn n : ℝ) / (n : ℝ)) -
          ((wfn n : ℝ) / (n : ℝ) * binH ((jfn n : ℝ) / (wfn n : ℝ)) +
            ((n - wfn n : ℕ) : ℝ) / (n : ℝ) * binH ((jfn n : ℝ) / ((n - wfn n : ℕ) : ℝ))) :=
    hRate.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N₁, hN₁⟩ := poly_le_rpow_two (ε / 2) (by linarith)
  have hcomb := hdiff.and (hw_pos_ev.and (hjw_half.and (Filter.eventually_ge_atTop (max 1 N₁))))
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨N₀, hN₀⟩ := hcomb
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hH, hwp, h2j, hge⟩ := hN₀ n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hge
  have hnN₁ : N₁ ≤ n := le_trans (le_max_right _ _) hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let d := Nat.ceil (α * (n : ℝ))
  let D := Nat.floor (δ * (n : ℝ))
  let w := wfn n
  let jmax := jfn n
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr <| by
    intro h; have := Nat.ceil_eq_zero.mp h; nlinarith
  have hw_half : 2 * w ≤ n := by
    have : (w : ℝ) ≤ δ / 2 * (n : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (show (2 : ℝ) * (w : ℝ) ≤ (n : ℝ) by nlinarith)
  have hw_le_n : w ≤ n := by omega
  have h2w_le_D : 2 * w ≤ D := by
    have : (w : ℝ) ≤ δ / 2 * (n : ℝ) := Nat.floor_le (by positivity)
    exact Nat.le_floor (show ((2 * w : ℕ) : ℝ) ≤ δ * (n : ℝ) by push_cast; linarith)
  have hnw_pos : 1 ≤ n - w := by omega
  obtain ⟨C, hCval, hCbd⟩ := const_weight_gv (n := n) (d := d) (D := D) (w := w) hd1 hw_le_n h2w_le_D
  refine ⟨C, fun u hu v hv huv => ?_, ?_⟩
  · obtain ⟨hlo, hhi⟩ := hCval u hu v hv huv
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hlo),
      (by exact_mod_cast hhi : (distance u v : ℝ) ≤ (D : ℝ)).trans (Nat.floor_le (by positivity))⟩
  · let q := ∑ j ∈ Finset.range (jmax + 1), Nat.choose w j * Nat.choose (n - w) j
    have hq_le : (q : ℝ) ≤ ((n + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ ((w : ℝ) * binH ((jmax : ℝ) / (w : ℝ)) +
          ((n - w : ℕ) : ℝ) * binH ((jmax : ℝ) / ((n - w : ℕ) : ℝ))) := by
      have hnat : q ≤ (jmax + 1) * (Nat.choose w jmax * Nat.choose (n - w) jmax) := by
        calc q = ∑ j ∈ Finset.range (jmax + 1), Nat.choose w j * Nat.choose (n - w) j := rfl
          _ ≤ ∑ _j ∈ Finset.range (jmax + 1), Nat.choose w jmax * Nat.choose (n - w) jmax := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjj : j ≤ jmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              exact Nat.mul_le_mul
                (choose_le_of_le_half (by omega) hjj)
                (choose_le_of_le_half (by omega) hjj)
          _ = (jmax + 1) * (Nat.choose w jmax * Nat.choose (n - w) jmax) := by simp
      have hj_le_w : jmax ≤ w := by omega
      have hj_le_nw : jmax ≤ n - w := by omega
      have hc1 := choose_le_two_pow_binH hwp hj_le_w
      have hc2 := choose_le_two_pow_binH hnw_pos hj_le_nw
      have hprod_le : (Nat.choose w jmax : ℝ) * (Nat.choose (n - w) jmax : ℝ) ≤
          (2 : ℝ) ^ ((w : ℝ) * binH ((jmax : ℝ) / (w : ℝ)) +
            ((n - w : ℕ) : ℝ) * binH ((jmax : ℝ) / ((n - w : ℕ) : ℝ))) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (by norm_num) _).le
      calc (q : ℝ) ≤ ((jmax + 1 : ℕ) : ℝ) * ((Nat.choose w jmax : ℝ) * (Nat.choose (n - w) jmax : ℝ)) := by
            exact_mod_cast hnat
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((Nat.choose w jmax : ℝ) * (Nat.choose (n - w) jmax : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show jmax + 1 ≤ n + 1 by omega)) (by positivity)
        _ ≤ ((n + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ ((w : ℝ) * binH ((jmax : ℝ) / (w : ℝ)) +
              ((n - w : ℕ) : ℝ) * binH ((jmax : ℝ) / ((n - w : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
    have hch_lo := two_pow_binH_le_mul_choose hn1 hw_le_n
    have hCbd_r : (Nat.choose n w : ℝ) ≤ (C.card : ℝ) * (q : ℝ) := by exact_mod_cast hCbd
    let E_q : ℝ := (w : ℝ) * binH ((jmax : ℝ) / (w : ℝ)) +
      ((n - w : ℕ) : ℝ) * binH ((jmax : ℝ) / ((n - w : ℕ) : ℝ))
    have hpoly : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) := hN₁ n hnN₁
    have hbound : (2 : ℝ) ^ ((n : ℝ) * binH ((w : ℝ) / (n : ℝ))) ≤
        (C.card : ℝ) * (2 : ℝ) ^ ((ε / 2) * (n : ℝ) + E_q) := by
      calc (2 : ℝ) ^ ((n : ℝ) * binH ((w : ℝ) / (n : ℝ)))
          ≤ ((n + 1 : ℕ) : ℝ) * (Nat.choose n w : ℝ) := hch_lo
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((C.card : ℝ) * (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hCbd_r (Nat.cast_nonneg _)
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((C.card : ℝ) * (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ E_q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
        _ = ((n + 1 : ℕ) : ℝ) ^ 2 * (C.card : ℝ) * (2 : ℝ) ^ E_q := by ring
        _ ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) * (C.card : ℝ) * (2 : ℝ) ^ E_q :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpoly (Nat.cast_nonneg _))
              (Real.rpow_pos_of_pos (by norm_num) _).le
        _ = (C.card : ℝ) * ((2 : ℝ) ^ ((ε / 2) * (n : ℝ)) * (2 : ℝ) ^ E_q) := by ring
        _ = (C.card : ℝ) * (2 : ℝ) ^ ((ε / 2) * (n : ℝ) + E_q) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hE_eq : E_q = (n : ℝ) * ((w : ℝ) / (n : ℝ) * binH ((jmax : ℝ) / (w : ℝ)) +
        ((n - w : ℕ) : ℝ) / (n : ℝ) * binH ((jmax : ℝ) / ((n - w : ℕ) : ℝ))) := by
      dsimp only [E_q]; field_simp [hn_pos.ne']
    have hexp : (binH (δ / 2) - (δ / 2) * binH (α / δ) -
        (1 - δ / 2) * binH (α / (2 - δ)) - ε) * (n : ℝ) +
        ((ε / 2) * (n : ℝ) + E_q) ≤ (n : ℝ) * binH ((w : ℝ) / (n : ℝ)) := by
      rw [hE_eq]; nlinarith
    have hmon : (2 : ℝ) ^ ((binH (δ / 2) - (δ / 2) * binH (α / δ) -
          (1 - δ / 2) * binH (α / (2 - δ)) - ε) * (n : ℝ)) *
        (2 : ℝ) ^ ((ε / 2) * (n : ℝ) + E_q) ≤
        (C.card : ℝ) * (2 : ℝ) ^ ((ε / 2) * (n : ℝ) + E_q) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hbound
    exact le_of_mul_le_mul_right hmon (Real.rpow_pos_of_pos (by norm_num) _)

/-! ### Part 5: Explicit [n/8, n/2] bound, packing/complement upper bounds, parent n = 2 -/

private lemma binH_quarter_sub_eighth_gt : (1 : ℝ) / 4 < binH (1 / 4) - binH (1 / 8) := by
  have hl2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have h14 : binH (1 / 4) = 2 - 3 / 4 * Real.logb 2 3 := by
    have hl1 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
      have : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
      rw [this, Real.logb_inv, Real.logb_pow, hl2]; norm_num
    have hl2' : Real.logb 2 (1 - 1 / 4 : ℝ) = Real.logb 2 3 - 2 := by
      have : (1 - 1 / 4 : ℝ) = 3 / (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_div (by norm_num) (by norm_num), Real.logb_pow, hl2]; norm_num
    unfold binH; rw [hl1, hl2']; ring
  have h18 : binH (1 / 8) = 3 - 7 / 8 * Real.logb 2 7 := by
    have hl1 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
      have : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
      rw [this, Real.logb_inv, Real.logb_pow, hl2]; norm_num
    have hl2' : Real.logb 2 (1 - 1 / 8 : ℝ) = Real.logb 2 7 - 3 := by
      have : (1 - 1 / 8 : ℝ) = 7 / (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, Real.logb_div (by norm_num) (by norm_num), Real.logb_pow, hl2]; norm_num
    unfold binH; rw [hl1, hl2']; ring
  rw [h14, h18]
  have hnum : ((2 : ℝ) ^ (10 : ℕ)) * (3 : ℝ) ^ (6 : ℕ) < (7 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlog : Real.logb 2 (((2 : ℝ) ^ (10 : ℕ)) * (3 : ℝ) ^ (6 : ℕ)) <
      Real.logb 2 ((7 : ℝ) ^ (7 : ℕ)) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hnum
  rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow, Real.logb_pow, Real.logb_pow,
    hl2] at hlog
  push_cast at hlog
  linarith

private lemma explicit_eighth_half :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ C : Finset (Fin n → Bool),
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → n ≤ 8 * distance u v ∧ 2 * distance u v ≤ n) ∧
      (2 : ℝ) ^ ((n : ℝ) / 4) ≤ (C.card : ℝ) := by
  let ε := binH (1 / 4) - binH (1 / 8) - 1 / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith [binH_quarter_sub_eighth_gt]
  obtain ⟨N₀, hN₀⟩ := asymp_ball_gv (1 / 8) (1 / 2) ε (by norm_num) (by norm_num) (by norm_num) hε
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨C, hdist, hcard⟩ := hN₀ n hn
  refine ⟨C, fun u hu v hv huv => ?_, ?_⟩
  · obtain ⟨hlo, hhi⟩ := hdist u hu v hv huv
    refine ⟨?_, ?_⟩
    · exact_mod_cast (show (n : ℝ) ≤ 8 * (distance u v : ℝ) by linarith)
    · exact_mod_cast (show 2 * (distance u v : ℝ) ≤ (n : ℝ) by linarith)
  · have heq : (binH ((1 / 2 : ℝ) / 2) - binH (1 / 8) - ε) * (n : ℝ) = (n : ℝ) / 4 := by
      have : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
      rw [this]; dsimp only [ε]; ring
    rwa [heq] at hcard

private lemma hamming_upper {n d D : ℕ} (hd : 1 ≤ d)
    (C : Finset (Fin n → Bool)) (hC : valid d D C) :
    C.card * vol n ((d - 1) / 2) ≤ 2 ^ n := by
  let r := (d - 1) / 2
  have hdisj : Set.PairwiseDisjoint (↑C : Set (Fin n → Bool)) fun c => ball Finset.univ c r := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => ?_
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    have htri := distance_triangle c₁ y c₂
    rw [distance_symm y c₂] at htri
    have hge := (hC c₁ hc₁ c₂ hc₂ hne).1
    omega
  have hsub : C.biUnion (fun c => ball Finset.univ c r) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_univ] at hle
  have hcard_univ : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [hcard_univ] at hle
  have hsum : ∑ c ∈ C, (ball Finset.univ c r).card = C.card * vol n r := by
    rw [Finset.sum_congr rfl fun c _ => card_ball_univ c r]; simp
  rwa [hsum] at hle

private lemma complement_upper {n d D : ℕ} (hD : D < n)
    (C : Finset (Fin n → Bool)) (hC : valid d D C) :
    C.card ≤ 2 ^ (n - 1) := by
  let comp : (Fin n → Bool) → (Fin n → Bool) := fun u i => !u i
  have hcomp_inj : Function.Injective comp := by
    intro u v h
    funext i
    have := congrFun h i
    dsimp only [comp] at this
    cases hu : u i <;> cases hv : v i <;> simp_all
  have hdisj : Disjoint C (C.image comp) := by
    refine Finset.disjoint_left.mpr fun x hxC hxI => ?_
    rcases Finset.mem_image.mp hxI with ⟨u, huC, rfl⟩
    have hne : u ≠ comp u := by
      intro h
      have hd_eq : distance u (comp u) = n := distance_comp u
      rw [← h, distance_self] at hd_eq
      omega
    have hle := (hC u huC (comp u) hxC hne).2
    have hd_eq : distance u (comp u) = n := distance_comp u
    omega
  have hle : (C ∪ C.image comp).card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hcomp_inj] at hle
  have hcard_univ : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [hcard_univ] at hle
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  omega

private lemma parent_n2 :
    (∀ s : Finset (Fin 2 → Bool), validParent s → s.card ≤ 2) ∧
    ∃ s : Finset (Fin 2 → Bool), validParent s ∧ s.card = 2 := by
  refine ⟨fun s hs => ?_, ?_⟩
  · have hle := complement_upper (n := 2) (d := 1) (D := 1) (by omega) s (fun u hu v hv huv => by
      obtain ⟨h1, h2⟩ := hs u hu v hv huv; omega)
    simpa using hle
  · let u0 : Fin 2 → Bool := fun _ => false
    let u1 : Fin 2 → Bool := fun i => if i = 0 then true else false
    refine ⟨{u0, u1}, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · have : distance u0 u1 = 1 := by decide
        omega
      · have : distance u1 u0 = 1 := by decide
        omega
      · exact (huv rfl).elim
    · have hne : u0 ≠ u1 := by
        intro h; have := congrFun h 0; simp [u0, u1] at this
      rw [Finset.card_pair hne]

end OMA.P_mo_457497_c2

theorem OMA.solution : type_of% @OMA.S_mo_457497_c2.main :=
  ⟨fun _ _ _ S hd hdiam => OMA.P_mo_457497_c2.gu_fuja S hd hdiam,
   fun _ _ _ hd => OMA.P_mo_457497_c2.ball_gv hd,
   fun _ _ _ _ hd hw hD => OMA.P_mo_457497_c2.const_weight_gv hd hw hD,
   OMA.P_mo_457497_c2.asymp_ball_gv,
   OMA.P_mo_457497_c2.asymp_cw_gv,
   OMA.P_mo_457497_c2.explicit_eighth_half,
   fun _ _ _ hd C hC => OMA.P_mo_457497_c2.hamming_upper hd C hC,
   fun _ _ _ hD C hC => OMA.P_mo_457497_c2.complement_upper hD C hC,
   OMA.P_mo_457497_c2.parent_n2⟩
