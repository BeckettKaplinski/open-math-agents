import OMAStatements.S_mo_489738_c2

namespace OMA.S_mo_489738_c2_Proof

open OMA.S_mo_489738_c2

/-! ### Common helpers for shifts, shuffles, and columns -/

private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hval : (1 : Fin n).val = (0 : Fin n).val := congrArg Fin.val h
  change 1 % n = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

private def rowShift {n m : ℕ} [NeZero n] [NeZero m] (i : Fin n) (d : Fin m) :
    Equiv.Perm (Grid n m) :=
  shift (.inl i) (0, d)

private def colShift {n m : ℕ} [NeZero n] [NeZero m] (j : Fin m) (d : Fin n) :
    Equiv.Perm (Grid n m) :=
  shift (.inr j) (d, 0)

private lemma shift_inl_apply {n m : ℕ} [NeZero n] [NeZero m]
    (i : Fin n) (s p : Grid n m) :
    shift (.inl i) s p = (p.1, if p.1 = i then p.2 + s.2 else p.2) := by
  cases p
  simp only [shift, Equiv.prodCongrRight_apply]
  ext
  · rfl
  · split_ifs <;> rfl

private lemma shift_inr_apply {n m : ℕ} [NeZero n] [NeZero m]
    (j : Fin m) (s p : Grid n m) :
    shift (.inr j) s p = (if p.2 = j then p.1 + s.1 else p.1, p.2) := by
  cases p
  simp only [shift, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongrRight_apply,
    Prod.swap_prod_mk]
  ext
  · split_ifs <;> rfl
  · rfl

private lemma rowShift_apply {n m : ℕ} [NeZero n] [NeZero m]
    (i : Fin n) (d : Fin m) (p : Grid n m) :
    rowShift i d p = (p.1, if p.1 = i then p.2 + d else p.2) := by
  simpa [rowShift] using shift_inl_apply i (0, d) p

private lemma colShift_apply {n m : ℕ} [NeZero n] [NeZero m]
    (j : Fin m) (d : Fin n) (p : Grid n m) :
    colShift j d p = (if p.2 = j then p.1 + d else p.1, p.2) := by
  simpa [colShift] using shift_inr_apply j (d, 0) p

private lemma rowShift_zero {n m : ℕ} [NeZero n] [NeZero m] (i : Fin n) :
    rowShift i (0 : Fin m) = 1 := by
  ext ⟨r, c⟩ <;> simp [rowShift_apply]

private lemma colShift_zero {n m : ℕ} [NeZero n] [NeZero m] (j : Fin m) :
    colShift j (0 : Fin n) = 1 := by
  ext ⟨r, c⟩ <;> simp [colShift_apply]

private lemma shift_zero {n m : ℕ} [NeZero n] [NeZero m] (line : Fin n ⊕ Fin m) :
    shift line (0, 0) = Equiv.refl _ := by
  cases line with
  | inl i => exact rowShift_zero i
  | inr j => exact colShift_zero j

private lemma rowShift_mul {n m : ℕ} [NeZero n] [NeZero m] (i : Fin n) (a b : Fin m) :
    rowShift i a * rowShift i b = rowShift i (a + b) := by
  ext ⟨r, c⟩
  · simp [Equiv.Perm.mul_apply, rowShift_apply]
  · simp only [Equiv.Perm.mul_apply, rowShift_apply]
    split_ifs
    · rw [add_assoc, add_comm b a]
    · rfl

private lemma colShift_mul {n m : ℕ} [NeZero n] [NeZero m] (j : Fin m) (a b : Fin n) :
    colShift j a * colShift j b = colShift j (a + b) := by
  ext ⟨r, c⟩
  · simp only [Equiv.Perm.mul_apply, colShift_apply]
    split_ifs
    · rw [add_assoc, add_comm b a]
    · rfl
  · simp [Equiv.Perm.mul_apply, colShift_apply]

private lemma rowShift_inv {n m : ℕ} [NeZero n] [NeZero m] (i : Fin n) (d : Fin m) :
    (rowShift i d)⁻¹ = rowShift i (-d) := by
  apply inv_eq_of_mul_eq_one_right
  rw [rowShift_mul, add_neg_cancel, rowShift_zero]

private lemma colShift_inv {n m : ℕ} [NeZero n] [NeZero m] (j : Fin m) (d : Fin n) :
    (colShift j d)⁻¹ = colShift j (-d) := by
  apply inv_eq_of_mul_eq_one_right
  rw [colShift_mul, add_neg_cancel, colShift_zero]

private lemma rowShift_pow {n m : ℕ} [NeZero n] [NeZero m] (i : Fin n) (k : ℕ) :
    (rowShift i (1 : Fin m)) ^ k = rowShift i (k • (1 : Fin m)) := by
  induction k with
  | zero => simp [rowShift_zero]
  | succ k ih =>
    rw [pow_succ, ih, rowShift_mul, succ_nsmul]

private lemma colShift_pow {n m : ℕ} [NeZero n] [NeZero m] (j : Fin m) (k : ℕ) :
    (colShift j (1 : Fin n)) ^ k = colShift j (k • (1 : Fin n)) := by
  induction k with
  | zero => simp [colShift_zero]
  | succ k ih =>
    rw [pow_succ, ih, colShift_mul, succ_nsmul]

private lemma fin_val_nsmul_one {n : ℕ} [NeZero n] (x : Fin n) : x.val • (1 : Fin n) = x := by
  have h : ∀ k : ℕ, (k • (1 : Fin n)).val = k % n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, Fin.val_add, ih]
      change (k % n + 1 % n) % n = (k + 1) % n
      simp [Nat.add_mod]
  ext
  rw [h, Nat.mod_eq_of_lt x.isLt]

private lemma rowShift_mem_shiftGroup {n m : ℕ} [NeZero n] [NeZero m] (i : Fin n) (d : Fin m) :
    rowShift i d ∈ shiftGroup n m :=
  Subgroup.subset_closure ⟨.inl i, (0, d), rfl⟩

private lemma colShift_mem_shiftGroup {n m : ℕ} [NeZero n] [NeZero m] (j : Fin m) (d : Fin n) :
    colShift j d ∈ shiftGroup n m :=
  Subgroup.subset_closure ⟨.inr j, (d, 0), rfl⟩

private lemma shift_inl_eq_rowShift {n m : ℕ} [NeZero n] [NeZero m] (i : Fin n) (s : Grid n m) :
    shift (.inl i) s = rowShift i s.2 := by
  ext ⟨r, c⟩ <;> simp [shift_inl_apply, rowShift_apply]

private lemma shift_inr_eq_colShift {n m : ℕ} [NeZero n] [NeZero m] (j : Fin m) (s : Grid n m) :
    shift (.inr j) s = colShift j s.1 := by
  ext ⟨r, c⟩ <;> simp [shift_inr_apply, colShift_apply]

private def colSet {n m : ℕ} (j : Fin m) : Finset (Grid n m) :=
  (Finset.univ : Finset (Fin n)).image (fun r => (r, j))

private lemma mem_colSet_iff {n m : ℕ} (j : Fin m) (p : Grid n m) :
    p ∈ colSet j ↔ p.2 = j := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    rfl
  · intro hp
    exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.symm⟩

private lemma card_colSet {n m : ℕ} (j : Fin m) : (colSet (n := n) j).card = n := by
  rw [colSet, Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ h
    exact congrArg Prod.fst h

private lemma card_nSubsets (n m : ℕ) : (nSubsets n m).card = Nat.choose (n * m) n := by
  simp [nSubsets, Finset.card_powersetCard, Fintype.card_prod]

private lemma mem_nSubsets_iff {n m : ℕ} (S : Finset (Grid n m)) :
    S ∈ nSubsets n m ↔ S.card = n := by
  simp [nSubsets, Finset.mem_powersetCard]

private lemma same_col_iff_exists_colSet {n m : ℕ} [NeZero n]
    {S : Finset (Grid n m)} (hS : S.card = n) (π : Equiv.Perm (Grid n m)) :
    (∀ a ∈ S, ∀ b ∈ S, (π a).2 = (π b).2) ↔ ∃ j : Fin m, S.image π = colSet j := by
  constructor
  · intro hall
    have hne : S.Nonempty :=
      Finset.card_pos.mp (by rw [hS]; exact Nat.pos_of_ne_zero (NeZero.ne n))
    obtain ⟨a₀, ha₀⟩ := hne
    refine ⟨(π a₀).2, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [mem_colSet_iff]
      exact hall a ha a₀ ha₀
    · rw [card_colSet, Finset.card_image_of_injective _ π.injective, hS]
  · rintro ⟨j, hj⟩ a ha b hb
    have hpa : π a ∈ colSet j := hj ▸ Finset.mem_image_of_mem π ha
    have hpb : π b ∈ colSet j := hj ▸ Finset.mem_image_of_mem π hb
    rw [(mem_colSet_iff j (π a)).mp hpa, (mem_colSet_iff j (π b)).mp hpb]

private lemma image_perm_eq_iff {α : Type*} [DecidableEq α] (S T : Finset α) (π : Equiv.Perm α) :
    S.image π = T ↔ S = T.image π.symm := by
  constructor
  · intro h
    subst h
    ext x
    simp only [Finset.mem_image]
    constructor
    · intro hx
      exact ⟨π x, ⟨x, hx, rfl⟩, π.symm_apply_apply x⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
      have hzx : z = x := by simpa using hy
      rwa [← hzx]
  · intro h
    subst h
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨π.symm y, ⟨y, hy, rfl⟩, π.apply_symm_apply y⟩

private lemma foldl_trans {α β : Type*} (l : List α) (f : α → Equiv.Perm β) (π₀ : Equiv.Perm β) :
    l.foldl (fun π i => π.trans (f i)) π₀ =
      π₀.trans (l.foldl (fun π i => π.trans (f i)) (Equiv.refl _)) := by
  induction l generalizing π₀ with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (π₀.trans (f a)), ih ((Equiv.refl _).trans (f a))]
    simp [Equiv.trans_assoc]

private lemma foldl_trans_append {α β : Type*} (l₁ l₂ : List α) (f : α → Equiv.Perm β) :
    (l₁ ++ l₂).foldl (fun π i => π.trans (f i)) (Equiv.refl _) =
      (l₁.foldl (fun π i => π.trans (f i)) (Equiv.refl _)).trans
        (l₂.foldl (fun π i => π.trans (f i)) (Equiv.refl _)) := by
  rw [List.foldl_append, foldl_trans]

private lemma finRange_add (a b : ℕ) :
    List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    by_cases hi : i < a
    · rw [List.getElem_append_left (by simp [hi])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
      apply Fin.ext
      simp only [Fin.val_natAdd, Fin.val_cast]
      omega

private lemma shuffle_append {n m t₁ t₂ : ℕ} [NeZero n] [NeZero m]
    (lines : Fin (t₁ + t₂) → Fin n ⊕ Fin m) (s : Fin (t₁ + t₂) → Grid n m) :
    shuffle lines s =
      (shuffle (fun i : Fin t₁ => lines (Fin.castAdd t₂ i))
               (fun i : Fin t₁ => s (Fin.castAdd t₂ i))).trans
      (shuffle (fun j : Fin t₂ => lines (Fin.natAdd t₁ j))
               (fun j : Fin t₂ => s (Fin.natAdd t₁ j))) := by
  unfold shuffle
  rw [finRange_add, foldl_trans_append, List.foldl_map, List.foldl_map]

private lemma foldl_trans_single {β : Type*} {N : ℕ} (f : Fin N → Equiv.Perm β) (k₀ : Fin N)
    (hother : ∀ k : Fin N, k ≠ k₀ → f k = Equiv.refl _) :
    (List.finRange N).foldl (fun π i => π.trans (f i)) (Equiv.refl _) = f k₀ := by
  suffices ∀ (l : List (Fin N)), l.Nodup →
      l.foldl (fun π i => π.trans (f i)) (Equiv.refl _) =
        if k₀ ∈ l then f k₀ else Equiv.refl _ by
    have h := this (List.finRange N) (List.nodup_finRange N)
    simpa using h
  intro l hnod
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnod
    rw [List.foldl_cons, foldl_trans, ih hnod.2]
    by_cases ha : a = k₀
    · subst ha
      have hnot : a ∉ t := hnod.1
      simp [hnot]
    · rw [hother a ha]
      simp [Ne.symm ha]

/-! ### Part 1: Shift-group classification and constructive `<= 3n` column-0 reachability -/

private def threeCycle {α : Type*} [DecidableEq α] (a b c : α) : Equiv.Perm α :=
  Equiv.swap a b * Equiv.swap b c

private lemma swap_conj {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (a b : α) :
    σ * Equiv.swap a b * σ⁻¹ = Equiv.swap (σ a) (σ b) := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  by_cases h1 : x = σ a
  · subst h1; simp
  · by_cases h2 : x = σ b
    · subst h2
      have hba : b ≠ a := fun h => h1 (by rw [h])
      simp [h1, hba]
    · have hne1 : σ.symm x ≠ a := fun h => h1 (by simpa using congrArg σ h)
      have hne2 : σ.symm x ≠ b := fun h => h2 (by simpa using congrArg σ h)
      simp [h1, h2, hne1, hne2]

private lemma threeCycle_conj {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (a b c : α) :
    σ * threeCycle a b c * σ⁻¹ = threeCycle (σ a) (σ b) (σ c) := by
  unfold threeCycle
  calc σ * (Equiv.swap a b * Equiv.swap b c) * σ⁻¹
      = (σ * Equiv.swap a b * σ⁻¹) * (σ * Equiv.swap b c * σ⁻¹) := by group
    _ = Equiv.swap (σ a) (σ b) * Equiv.swap (σ b) (σ c) := by rw [swap_conj, swap_conj]
    _ = threeCycle (σ a) (σ b) (σ c) := rfl

private lemma threeCycle_inv {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (threeCycle a b c)⁻¹ = threeCycle a c b := by
  ext x
  unfold threeCycle
  simp only [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma threeCycle_cycle {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    threeCycle b c a = threeCycle a b c := by
  ext x
  unfold threeCycle
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma threeCycle_mul_inv_eq {α : Type*} [DecidableEq α] {p₀ p₁ x y : α}
    (h01 : p₀ ≠ p₁) (h0x : p₀ ≠ x) (h0y : p₀ ≠ y)
    (h1x : p₁ ≠ x) (h1y : p₁ ≠ y) (hxy : x ≠ y) :
    threeCycle p₀ p₁ y * (threeCycle p₀ p₁ x)⁻¹ = threeCycle p₀ x y := by
  ext z
  rw [threeCycle_inv h01 h0x h1x]
  unfold threeCycle
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma threeCycle_mul_threeCycle_eq {α : Type*} [DecidableEq α] {p₀ a b c : α}
    (h0a : p₀ ≠ a) (h0b : p₀ ≠ b) (h0c : p₀ ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    threeCycle p₀ a b * threeCycle p₀ b c = threeCycle a b c := by
  ext z
  unfold threeCycle
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma commutator_eq_threeCycle {n m : ℕ} [NeZero n] [NeZero m]
    (r : Fin n) (c : Fin m) {dr : Fin n} {dc : Fin m}
    (hdr : dr ≠ 0) (hdc : dc ≠ 0) :
    rowShift r dc * colShift c dr * (rowShift r dc)⁻¹ * (colShift c dr)⁻¹ =
      threeCycle (r, c) (r, c + dc) (r + dr, c) := by
  have hsubr : r + -dr ≠ r := by
    intro h
    have h0 : -dr = 0 := add_left_cancel (a := r) (by simpa using h : r + -dr = r + 0)
    exact hdr (neg_eq_zero.mp h0)
  have hsubc : c + -dc ≠ c := by
    intro h
    have h0 : -dc = 0 := add_left_cancel (a := c) (by simpa using h : c + -dc = c + 0)
    exact hdc (neg_eq_zero.mp h0)
  have haddr : r + dr ≠ r := by
    intro h
    exact hdr (add_left_cancel (a := r) (by simpa using h : r + dr = r + 0))
  have haddc : c + dc ≠ c := by
    intro h
    exact hdc (add_left_cancel (a := c) (by simpa using h : c + dc = c + 0))
  rw [rowShift_inv, colShift_inv]
  apply Equiv.ext
  rintro ⟨x, y⟩
  simp only [Equiv.Perm.mul_apply, rowShift_apply, colShift_apply, threeCycle,
    Equiv.swap_apply_def, Prod.mk.injEq]
  by_cases hy : y = c
  · subst hy
    by_cases hx : x = r
    · subst hx
      simp [hsubr, haddr.symm, haddc.symm]
    · by_cases hxd : x = r + dr
      · subst hxd
        simp [hsubc, haddr, haddc]
      · have hsubx : x + -dr ≠ r := by
          intro h
          apply hxd
          have := congrArg (· + dr) h
          simpa [neg_add_cancel_right] using this
        simp [hx, hxd, hsubx, neg_add_cancel_right]
  · by_cases hx : x = r
    · subst hx
      by_cases hyd : y = c + dc
      · subst hyd
        simp [hy, haddr]
      · have hsuby : y + -dc ≠ c := by
          intro h
          apply hyd
          have := congrArg (· + dc) h
          simpa [neg_add_cancel_right] using this
        simp [hy, hyd, hsuby, neg_add_cancel_right]
    · simp [hx, hy]

private lemma threeCycle_base_mem_shiftGroup {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (w : Grid n m)
    (hw0 : w ≠ (0, 0)) (hw1 : w ≠ (0, 1)) :
    threeCycle (0, 0) (0, 1) w ∈ shiftGroup n m := by
  have h1n : (1 : Fin n) ≠ 0 := fin_one_ne_zero hn
  have h1m : (1 : Fin m) ≠ 0 := fin_one_ne_zero hm
  have hcomm : ∀ (dr : Fin n) (dc : Fin m), dr ≠ 0 → dc ≠ 0 →
      threeCycle (0, 0) (0, dc) (dr, 0) ∈ shiftGroup n m := by
    intro dr dc hdr hdc
    have h := commutator_eq_threeCycle (n := n) (m := m) 0 0 hdr hdc
    simp only [zero_add] at h
    rw [← h]
    exact mul_mem (mul_mem (mul_mem (rowShift_mem_shiftGroup 0 dc) (colShift_mem_shiftGroup 0 dr))
      (inv_mem (rowShift_mem_shiftGroup 0 dc))) (inv_mem (colShift_mem_shiftGroup 0 dr))
  rcases w with ⟨r, c⟩
  by_cases hr : r = 0
  · subst hr
    have hc0 : c ≠ 0 := fun h => hw0 (by subst h; rfl)
    have hc1 : c ≠ 1 := fun h => hw1 (by subst h; rfl)
    have hγ : threeCycle ((0 : Fin n), (0 : Fin m)) (0, c) (1, 0) ∈ shiftGroup n m :=
      hcomm 1 c h1n hc0
    have hτ : threeCycle ((0 : Fin n), (0 : Fin m)) (0, 1) (1, 0) ∈ shiftGroup n m :=
      hcomm 1 1 h1n h1m
    have hconj : threeCycle ((0 : Fin n), (0 : Fin m)) (0, 1) (1, 0) *
        threeCycle ((0 : Fin n), (0 : Fin m)) (0, c) (1, 0) *
        (threeCycle ((0 : Fin n), (0 : Fin m)) (0, 1) (1, 0))⁻¹ ∈ shiftGroup n m :=
      mul_mem (mul_mem hτ hγ) (inv_mem hτ)
    rw [threeCycle_conj] at hconj
    have hτ00 : threeCycle ((0 : Fin n), (0 : Fin m)) (0, 1) (1, 0) (0, 0) = (0, 1) := by
      simp only [threeCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have hτ0c : threeCycle ((0 : Fin n), (0 : Fin m)) (0, 1) (1, 0) (0, c) = (0, c) := by
      simp only [threeCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have hτ10 : threeCycle ((0 : Fin n), (0 : Fin m)) (0, 1) (1, 0) (1, 0) = (0, 0) := by
      simp only [threeCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [hτ00, hτ0c, hτ10] at hconj
    have hcyc : threeCycle ((0 : Fin n), (1 : Fin m)) (0, c) (0, 0) =
        threeCycle ((0 : Fin n), (0 : Fin m)) (0, 1) (0, c) := by
      have hab : ((0 : Fin n), (0 : Fin m)) ≠ (0, 1) := by simp [h1m.symm]
      have hac : ((0 : Fin n), (0 : Fin m)) ≠ (0, c) := by simp [hc0.symm]
      have hbc : ((0 : Fin n), (1 : Fin m)) ≠ (0, c) := by simp [hc1.symm]
      exact threeCycle_cycle hab hac hbc
    rwa [hcyc] at hconj
  · have hbase : threeCycle ((0 : Fin n), (0 : Fin m)) (0, 1) (r, 0) ∈ shiftGroup n m :=
      hcomm r 1 hr h1m
    have hconj : rowShift r c * threeCycle ((0 : Fin n), (0 : Fin m)) (0, 1) (r, 0) *
        (rowShift r c)⁻¹ ∈ shiftGroup n m :=
      mul_mem (mul_mem (rowShift_mem_shiftGroup r c) hbase) (inv_mem (rowShift_mem_shiftGroup r c))
    rw [threeCycle_conj] at hconj
    have hs00 : rowShift r c (0, 0) = (0, 0) := by simp [rowShift_apply, Ne.symm hr]
    have hs01 : rowShift r c (0, 1) = (0, 1) := by simp [rowShift_apply, Ne.symm hr]
    have hsr0 : rowShift r c (r, 0) = (r, c) := by simp [rowShift_apply]
    rwa [hs00, hs01, hsr0] at hconj

private lemma alternatingGroup_le_shiftGroup {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    alternatingGroup (Grid n m) ≤ shiftGroup n m := by
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ hσ
  have h1m : (1 : Fin m) ≠ 0 := fin_one_ne_zero hm
  set p₀ : Grid n m := (0, 0)
  set p₁ : Grid n m := (0, 1)
  have h01 : p₀ ≠ p₁ := by simp [p₀, p₁, h1m.symm]
  have hbase : ∀ w, w ≠ p₀ → w ≠ p₁ → threeCycle p₀ p₁ w ∈ shiftGroup n m :=
    threeCycle_base_mem_shiftGroup hn hm
  have hp0 : ∀ x y : Grid n m, x ≠ p₀ → y ≠ p₀ → x ≠ y →
      threeCycle p₀ x y ∈ shiftGroup n m := by
    intro x y hx0 hy0 hxy
    by_cases hx1 : x = p₁
    · subst hx1; exact hbase y hy0 hxy.symm
    · by_cases hy1 : y = p₁
      · subst hy1
        have hinv := threeCycle_inv h01 hx0.symm (Ne.symm hx1)
        rw [← hinv]
        exact inv_mem (hbase x hx0 hx1)
      · rw [← threeCycle_mul_inv_eq h01 hx0.symm hy0.symm (Ne.symm hx1) (Ne.symm hy1) hxy]
        exact mul_mem (hbase y hy0 hy1) (inv_mem (hbase x hx0 hx1))
  have hall : ∀ a b c : Grid n m, a ≠ b → a ≠ c → b ≠ c →
      threeCycle a b c ∈ shiftGroup n m := by
    intro a b c hab hac hbc
    by_cases ha : a = p₀
    · subst ha; exact hp0 b c hab.symm hac.symm hbc
    · by_cases hb : b = p₀
      · subst hb
        rw [← threeCycle_cycle hab hac hbc]
        exact hp0 c a hbc.symm hab hac.symm
      · by_cases hc : c = p₀
        · subst hc
          rw [threeCycle_cycle (Ne.symm ha) (Ne.symm hb) hab]
          exact hp0 a b ha hb hab
        · rw [← threeCycle_mul_threeCycle_eq (Ne.symm ha) (Ne.symm hb) (Ne.symm hc) hab hac hbc]
          exact mul_mem (hp0 a b ha hb hab) (hp0 b c hb hc hbc)
  obtain ⟨a, ha⟩ := hσ.isCycle.nonempty_support
  have heq : σ = threeCycle a (σ a) (σ (σ a)) :=
    (hσ.eq_swap_mul_swap_iff_mem_support).mpr ha
  have hnod := (hσ.nodup_iff_mem_support).mpr ha
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnod
  rw [heq]
  exact hall a (σ a) (σ (σ a)) hnod.1.1 hnod.1.2 hnod.2.1

private lemma isCycle_rowShift_one {n m : ℕ} [NeZero n] [NeZero m]
    (hm : 2 ≤ m) (i : Fin n) :
    (rowShift i (1 : Fin m)).IsCycle := by
  have h1m : (1 : Fin m) ≠ 0 := fin_one_ne_zero hm
  refine ⟨(i, 0), ?_, ?_⟩
  · intro h
    have hc : (0 : Fin m) + 1 = 0 := by simpa [rowShift_apply] using congrArg Prod.snd h
    exact h1m (by simpa using hc)
  · intro p hp
    rcases p with ⟨r, c⟩
    have hr : r = i := by
      by_contra hne
      exact hp (by simp [rowShift_apply, hne])
    subst hr
    refine ⟨(c.val : ℤ), ?_⟩
    simp only [zpow_natCast, rowShift_pow, rowShift_apply, zero_add, ite_true, fin_val_nsmul_one]

private lemma support_rowShift_one {n m : ℕ} [NeZero n] [NeZero m]
    (hm : 2 ≤ m) (i : Fin n) :
    (rowShift i (1 : Fin m)).support = (Finset.univ : Finset (Fin m)).image (fun c => (i, c)) := by
  have h1m : (1 : Fin m) ≠ 0 := fin_one_ne_zero hm
  ext ⟨r, c⟩
  simp only [Equiv.Perm.mem_support, Finset.mem_image, Finset.mem_univ, true_and,
    rowShift_apply, Prod.mk.injEq, ne_eq]
  constructor
  · intro h
    have hr : r = i := by
      by_contra hne
      simp [hne] at h
    exact ⟨c, hr.symm, rfl⟩
  · rintro ⟨c', rfl, rfl⟩
    simp only [ite_true]
    intro h
    exact h1m (by simpa using h)

private lemma sign_rowShift_one {n m : ℕ} [NeZero n] [NeZero m]
    (hm : 2 ≤ m) (i : Fin n) :
    Equiv.Perm.sign (rowShift i (1 : Fin m)) = -((-1 : ℤˣ) ^ m) := by
  rw [(isCycle_rowShift_one hm i).sign, support_rowShift_one hm i,
    Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    exact congrArg Prod.snd h

private lemma isCycle_colShift_one {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (j : Fin m) :
    (colShift j (1 : Fin n)).IsCycle := by
  have h1n : (1 : Fin n) ≠ 0 := fin_one_ne_zero hn
  refine ⟨(0, j), ?_, ?_⟩
  · intro h
    have hr : (0 : Fin n) + 1 = 0 := by simpa [colShift_apply] using congrArg Prod.fst h
    exact h1n (by simpa using hr)
  · intro p hp
    rcases p with ⟨r, c⟩
    have hc : c = j := by
      by_contra hne
      exact hp (by simp [colShift_apply, hne])
    subst hc
    refine ⟨(r.val : ℤ), ?_⟩
    simp only [zpow_natCast, colShift_pow, colShift_apply, zero_add, ite_true, fin_val_nsmul_one]

private lemma support_colShift_one {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (j : Fin m) :
    (colShift j (1 : Fin n)).support = (Finset.univ : Finset (Fin n)).image (fun r => (r, j)) := by
  have h1n : (1 : Fin n) ≠ 0 := fin_one_ne_zero hn
  ext ⟨r, c⟩
  simp only [Equiv.Perm.mem_support, Finset.mem_image, Finset.mem_univ, true_and,
    colShift_apply, Prod.mk.injEq, ne_eq]
  constructor
  · intro h
    have hc : c = j := by
      by_contra hne
      simp [hne] at h
    exact ⟨r, rfl, hc.symm⟩
  · rintro ⟨r', rfl, rfl⟩
    simp only [ite_true]
    intro h
    exact h1n (by simpa using h)

private lemma sign_colShift_one {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (j : Fin m) :
    Equiv.Perm.sign (colShift j (1 : Fin n)) = -((-1 : ℤˣ) ^ n) := by
  rw [(isCycle_colShift_one hn j).sign, support_colShift_one hn j,
    Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ h
    exact congrArg Prod.fst h

private lemma shiftGroup_eq_top_of_even {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (heven : Even n ∨ Even m) :
    shiftGroup n m = ⊤ := by
  have halt := alternatingGroup_le_shiftGroup hn hm
  have hex : ∃ τ ∈ shiftGroup n m, Equiv.Perm.sign τ = -1 := by
    rcases heven with hne | hme
    · refine ⟨colShift 0 1, colShift_mem_shiftGroup 0 1, ?_⟩
      rw [sign_colShift_one hn 0, hne.neg_one_pow]
    · refine ⟨rowShift 0 1, rowShift_mem_shiftGroup 0 1, ?_⟩
      rw [sign_rowShift_one hm 0, hme.neg_one_pow]
  obtain ⟨τ, hτ_mem, hτ_sign⟩ := hex
  rw [eq_top_iff]
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · exact halt (Equiv.Perm.mem_alternatingGroup.mpr hs)
  · have hmul : Equiv.Perm.sign (τ * σ) = 1 := by
      rw [map_mul, hτ_sign, hs]
      rfl
    have hmem : τ * σ ∈ shiftGroup n m := halt (Equiv.Perm.mem_alternatingGroup.mpr hmul)
    have hσ : σ = τ⁻¹ * (τ * σ) := by group
    rw [hσ]
    exact mul_mem (inv_mem hτ_mem) hmem

private lemma shiftGroup_eq_alternating_of_odd {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hodd : Odd n ∧ Odd m) :
    shiftGroup n m = alternatingGroup (Grid n m) := by
  apply le_antisymm
  · rw [shiftGroup, Subgroup.closure_le]
    rintro _ ⟨line, s, rfl⟩
    rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
    cases line with
    | inl i =>
      rw [shift_inl_eq_rowShift]
      have hpow : rowShift i s.2 = (rowShift i (1 : Fin m)) ^ s.2.val := by
        rw [rowShift_pow, fin_val_nsmul_one]
      rw [hpow, map_pow, sign_rowShift_one hm i, hodd.2.neg_one_pow]
      simp
    | inr j =>
      rw [shift_inr_eq_colShift]
      have hpow : colShift j s.1 = (colShift j (1 : Fin n)) ^ s.1.val := by
        rw [colShift_pow, fin_val_nsmul_one]
      rw [hpow, map_pow, sign_colShift_one hn j, hodd.1.neg_one_pow]
      simp
  · exact alternatingGroup_le_shiftGroup hn hm

/-- A 3-shift R-C-R gadget `(rowShift i d₁, colShift j d₂, rowShift r d₃)`. -/
private structure RCRGadget (n m : ℕ) where
  i : Fin n
  d₁ : Fin m
  j : Fin m
  d₂ : Fin n
  r : Fin n
  d₃ : Fin m

private def RCRGadget.perm {n m : ℕ} [NeZero n] [NeZero m] (g : RCRGadget n m) :
    Equiv.Perm (Grid n m) :=
  ((rowShift g.i g.d₁).trans (colShift g.j g.d₂)).trans (rowShift g.r g.d₃)

private def RCRGadget.inv {n m : ℕ} [NeZero n] [NeZero m] (g : RCRGadget n m) : RCRGadget n m :=
  ⟨g.r, -g.d₃, g.j, -g.d₂, g.i, -g.d₁⟩

private lemma RCRGadget.inv_perm {n m : ℕ} [NeZero n] [NeZero m] (g : RCRGadget n m) :
    g.inv.perm = g.perm⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  change (rowShift g.i (-g.d₁) * colShift g.j (-g.d₂) * rowShift g.r (-g.d₃)) *
      (rowShift g.r g.d₃ * colShift g.j g.d₂ * rowShift g.i g.d₁) = 1
  rw [← rowShift_inv, ← colShift_inv, ← rowShift_inv]
  group

private def gadgetListPerm {n m : ℕ} [NeZero n] [NeZero m] (gs : List (RCRGadget n m)) :
    Equiv.Perm (Grid n m) :=
  gs.foldl (fun π g => π.trans g.perm) (Equiv.refl _)

private lemma gadgetListPerm_append {n m : ℕ} [NeZero n] [NeZero m]
    (gs₁ gs₂ : List (RCRGadget n m)) :
    gadgetListPerm (gs₁ ++ gs₂) = (gadgetListPerm gs₁).trans (gadgetListPerm gs₂) := by
  unfold gadgetListPerm
  exact foldl_trans_append gs₁ gs₂ RCRGadget.perm

private lemma gadgetListPerm_rev_inv {n m : ℕ} [NeZero n] [NeZero m]
    (gs : List (RCRGadget n m)) :
    gadgetListPerm (gs.reverse.map RCRGadget.inv) = (gadgetListPerm gs)⁻¹ := by
  induction gs with
  | nil => rfl
  | cons g t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [gadgetListPerm_append, ih]
    have hsingle : gadgetListPerm [g.inv] = g.perm⁻¹ := by
      simp [gadgetListPerm, RCRGadget.inv_perm]
    rw [hsingle]
    have hcons : gadgetListPerm (g :: t) = g.perm.trans (gadgetListPerm t) := by
      simpa [gadgetListPerm] using foldl_trans t RCRGadget.perm g.perm
    rw [hcons]
    apply Equiv.ext
    intro p
    simp [Equiv.Perm.inv_def]

private lemma exists_gadgets_to_col0 {n m : ℕ} [NeZero n] [NeZero m]
    (hm : 2 ≤ m) (S : Finset (Grid n m)) (hS : S.card = n) :
    ∃ gs : List (RCRGadget n m), gs.length = n ∧ S.image (gadgetListPerm gs) = colSet 0 := by
  have h1m : (1 : Fin m) ≠ 0 := fin_one_ne_zero hm
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ gs : List (RCRGadget n m), gs.length = k ∧
        ∀ r : Fin n, r.val < k → (r, (0 : Fin m)) ∈ S.image (gadgetListPerm gs) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], rfl, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hkn
      obtain ⟨gs, hlen, hmem⟩ := ih (Nat.le_of_succ_le hkn)
      set T : Finset (Grid n m) := S.image (gadgetListPerm gs)
      have hTcard : T.card = n := by
        rw [Finset.card_image_of_injective _ (gadgetListPerm gs).injective, hS]
      set P : Finset (Grid n m) :=
        (Finset.univ.filter (fun r : Fin n => r.val < k)).image (fun r => (r, (0 : Fin m)))
      have hPsub : P ⊆ T := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        exact hmem r (Finset.mem_filter.mp hr).2
      have hPcard : P.card = k := by
        rw [Finset.card_image_of_injective]
        · have hfilt : (Finset.univ.filter (fun r : Fin n => r.val < k)) =
              (Finset.range k).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hr
              exact ⟨r.val, hr, rfl⟩
            · rintro ⟨a, ha, rfl⟩
              exact ha
          rw [hfilt, Finset.card_image_of_injective]
          · simp
          · intro a b hab
            ext
            exact congrArg Fin.val hab
        · intro r₁ r₂ h
          exact congrArg Prod.fst h
      have hlt : P.card < T.card := by omega
      obtain ⟨x, hxT, hxP⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rcases x with ⟨i, j⟩
      set target : Fin n := ⟨k, hkn⟩
      set d₁ : Fin m := if j = 0 then 1 else 0
      set j' : Fin m := j + d₁
      have hj'0 : j' ≠ 0 := by
        by_cases hj : j = 0
        · subst hj; simpa [j', d₁] using h1m
        · simp [j', d₁, hj]
      set g : RCRGadget n m := ⟨i, d₁, j', target - i, target, -j'⟩
      refine ⟨gs ++ [g], by simp [hlen], ?_⟩
      intro r hr
      rw [gadgetListPerm_append]
      have hg1 : gadgetListPerm [g] = g.perm := by simp [gadgetListPerm]
      rw [hg1]
      have himg : S.image ((gadgetListPerm gs).trans g.perm) = T.image g.perm := by
        ext y
        simp only [T, Finset.mem_image, Equiv.trans_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨gadgetListPerm gs a, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a, ha, rfl⟩
      rw [himg]
      by_cases hrk : r.val < k
      · have hrT : (r, (0 : Fin m)) ∈ T := hmem r hrk
        have hfix : g.perm (r, (0 : Fin m)) = (r, (0 : Fin m)) := by
          have hrt : r ≠ target := by
            intro h
            have hv := congrArg Fin.val h
            simp only [target] at hv
            omega
          have hstep1 : rowShift i d₁ (r, (0 : Fin m)) = (r, (0 : Fin m)) := by
            by_cases hj : j = 0
            · have hri : r ≠ i := by
                intro hri
                subst hri; subst hj
                apply hxP
                exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩, rfl⟩
              simp [rowShift_apply, hri]
            · simp [d₁, hj, rowShift_zero]
          have hstep2 : colShift j' (target - i) (r, (0 : Fin m)) = (r, (0 : Fin m)) := by
            simp [colShift_apply, hj'0.symm]
          have hstep3 : rowShift target (-j') (r, (0 : Fin m)) = (r, (0 : Fin m)) := by
            simp [rowShift_apply, hrt]
          simp [RCRGadget.perm, g, hstep1, hstep2, hstep3]
        exact Finset.mem_image.mpr ⟨(r, 0), hrT, hfix⟩
      · have hr_eq : r = target := by
          ext; simp only [target]; omega
        subst hr_eq
        have hmove : g.perm (i, j) = (target, (0 : Fin m)) := by
          have hstep1 : rowShift i d₁ (i, j) = (i, j') := by
            simp [rowShift_apply, j']
          have hstep2 : colShift j' (target - i) (i, j') = (target, j') := by
            simp [colShift_apply, add_sub_cancel]
          have hstep3 : rowShift target (-j') (target, j') = (target, (0 : Fin m)) := by
            simp [rowShift_apply, add_neg_cancel]
          simp [RCRGadget.perm, g, hstep1, hstep2, hstep3]
        exact Finset.mem_image.mpr ⟨(i, j), hxT, hmove⟩
  obtain ⟨gs, hlen, hmem⟩ := hind n le_rfl
  refine ⟨gs, hlen, ?_⟩
  have hsub : colSet 0 ⊆ S.image (gadgetListPerm gs) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    exact hmem r r.isLt
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_colSet, Finset.card_image_of_injective _ (gadgetListPerm gs).injective, hS])).symm

private lemma gadgetList_as_shuffle {n m : ℕ} [NeZero n] [NeZero m] (gs : List (RCRGadget n m)) :
    ∃ (lines : Fin (3 * gs.length) → Fin n ⊕ Fin m) (s : Fin (3 * gs.length) → Grid n m),
      shuffle lines s = gadgetListPerm gs := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨Fin.elim0, Fin.elim0, ?_⟩
    simp [shuffle, gadgetListPerm]
  | append_singleton gs g ih =>
    obtain ⟨lines₁, s₁, h₁⟩ := ih
    have hlen : 3 * (gs ++ [g]).length = 3 * gs.length + 3 := by simp [Nat.mul_succ]
    set lines₂ : Fin 3 → Fin n ⊕ Fin m := ![.inl g.i, .inr g.j, .inl g.r]
    set s₂ : Fin 3 → Grid n m := ![(0, g.d₁), (g.d₂, 0), (0, g.d₃)]
    have h₂ : shuffle lines₂ s₂ = g.perm := by
      simp only [shuffle, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.foldl_cons, List.foldl_nil, Equiv.refl_trans]
      rfl
    set linesCat : Fin (3 * gs.length + 3) → Fin n ⊕ Fin m :=
      Fin.addCases lines₁ lines₂
    set sCat : Fin (3 * gs.length + 3) → Grid n m :=
      Fin.addCases s₁ s₂
    have hcat : shuffle linesCat sCat = gadgetListPerm (gs ++ [g]) := by
      rw [shuffle_append]
      have hL : (fun i : Fin (3 * gs.length) => linesCat (Fin.castAdd 3 i)) = lines₁ := by
        funext i; simp [linesCat]
      have hsL : (fun i : Fin (3 * gs.length) => sCat (Fin.castAdd 3 i)) = s₁ := by
        funext i; simp [sCat]
      have hR : (fun j : Fin 3 => linesCat (Fin.natAdd (3 * gs.length) j)) = lines₂ := by
        funext j; simp [linesCat]
      have hsR : (fun j : Fin 3 => sCat (Fin.natAdd (3 * gs.length) j)) = s₂ := by
        funext j; simp [sCat]
      rw [hL, hsL, hR, hsR, h₁, h₂, gadgetListPerm_append]
      simp [gadgetListPerm]
    refine ⟨fun k => linesCat (Fin.cast hlen k), fun k => sCat (Fin.cast hlen k), ?_⟩
    have hcast : ∀ (a b : ℕ) (hab : a = b) (l : Fin b → Fin n ⊕ Fin m) (sd : Fin b → Grid n m),
        shuffle (fun k => l (Fin.cast hab k)) (fun k => sd (Fin.cast hab k)) = shuffle l sd := by
      rintro a _ rfl l sd; rfl
    rw [hcast _ _ hlen linesCat sCat, hcat]

private lemma exists_le_3n_to_col0 {n m : ℕ} [NeZero n] [NeZero m]
    (hm : 2 ≤ m) (S : Finset (Grid n m)) (hS : S.card = n) :
    ∃ (t : ℕ) (lines : Fin t → Fin n ⊕ Fin m) (s : Fin t → Grid n m),
      t ≤ 3 * n ∧ ∀ a ∈ S, (shuffle lines s a).2 = 0 := by
  obtain ⟨gs, hlen, himg⟩ := exists_gadgets_to_col0 hm S hS
  obtain ⟨lines, s, hsh⟩ := gadgetList_as_shuffle gs
  refine ⟨3 * gs.length, lines, s, by omega, ?_⟩
  intro a ha
  have hmem : shuffle lines s a ∈ colSet (n := n) (0 : Fin m) := by
    rw [hsh, ← himg]
    exact Finset.mem_image_of_mem _ ha
  exact (mem_colSet_iff 0 _).mp hmem

/-! ### Part 2: Universal exact-uniformity obstruction via Sylvester-Schur -/

private lemma sum_hits_eq {n m t : ℕ} [NeZero n] [NeZero m]
    (lines : Fin t → Fin n ⊕ Fin m) :
    ∑ S ∈ nSubsets n m, hits lines S = m * (n * m) ^ t := by
  unfold hits
  rw [Finset.sum_comm]
  have hinner : ∀ s : Fin t → Grid n m,
      (∑ S ∈ nSubsets n m,
        if ∀ a ∈ S, ∀ b ∈ S, (shuffle lines s a).2 = (shuffle lines s b).2 then 1 else 0) = m := by
    intro s
    set π := shuffle lines s
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (nSubsets n m).filter (fun S => ∀ a ∈ S, ∀ b ∈ S, (π a).2 = (π b).2) =
        (Finset.univ : Finset (Fin m)).image (fun j => (colSet j).image π.symm) := by
      ext S
      simp only [Finset.mem_filter, mem_nSubsets_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hcard, hall⟩
        obtain ⟨j, hj⟩ := (same_col_iff_exists_colSet hcard π).mp hall
        exact ⟨j, ((image_perm_eq_iff S (colSet j) π).mp hj).symm⟩
      · rintro ⟨j, rfl⟩
        have hcard : ((colSet j).image π.symm).card = n := by
          rw [Finset.card_image_of_injective _ π.symm.injective, card_colSet]
        refine ⟨hcard, (same_col_iff_exists_colSet hcard π).mpr ⟨j, ?_⟩⟩
        exact (image_perm_eq_iff ((colSet j).image π.symm) (colSet j) π).mpr rfl
    rw [hfilt, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      have hcol : colSet (n := n) j₁ = colSet (n := n) j₂ := by
        have h' := congrArg (fun X => X.image π) h
        have h1 : ((colSet (n := n) j₁).image π.symm).image π = colSet j₁ :=
          (image_perm_eq_iff _ _ π).mpr rfl
        have h2 : ((colSet (n := n) j₂).image π.symm).image π = colSet j₂ :=
          (image_perm_eq_iff _ _ π).mpr rfl
        rwa [h1, h2] at h'
      have hmem : ((0 : Fin n), j₁) ∈ colSet j₂ := by
        rw [← hcol, mem_colSet_iff]
      exact (mem_colSet_iff j₂ ((0 : Fin n), j₁)).mp hmem
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul]
  ring

private lemma choose_lower_pow {N k : ℕ} (hk : k ≤ N) :
    N ^ k ≤ k ^ k * Nat.choose N k := by
  have hprod : ∏ j ∈ Finset.range k, (N * (k - j)) ≤ ∏ j ∈ Finset.range k, (k * (N - j)) := by
    apply Finset.prod_le_prod'
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have h1 : N * (k - j) + N * j = N * k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hjk)]
    have h2 : k * (N - j) + k * j = k * N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h3 : k * j ≤ N * j := Nat.mul_le_mul_right j hk
    have hcomm : k * N = N * k := mul_comm k N
    omega
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range] at hprod
  have hfact : ∏ j ∈ Finset.range k, (k - j) = k.factorial := by
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
  have hdesc : ∏ j ∈ Finset.range k, (N - j) = N.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
  rw [hfact, hdesc, Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hpos : 0 < k.factorial := Nat.factorial_pos k
  have hprod' : N ^ k * k.factorial ≤ (k ^ k * Nat.choose N k) * k.factorial := by
    linarith
  exact Nat.le_of_mul_le_mul_right hprod' hpos

private lemma choose_3k_lower (k : ℕ) :
    27 ^ k ≤ (3 * k + 1) * 4 ^ k * Nat.choose (3 * k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Nat.choose (3 * (k + 1)) (k + 1) * ((k + 1) * (2 * k + 2) * (2 * k + 1)) =
        Nat.choose (3 * k) k * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 3 * k)
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 3 * (k + 1))
      have hsub1 : 3 * k - k = 2 * k := by omega
      have hsub2 : 3 * (k + 1) - (k + 1) = 2 * k + 2 := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hfac1 : (3 * (k + 1)).factorial = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := by
        have : 3 * (k + 1) = 3 * k + 3 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hfac3 : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hpos : 0 < k.factorial * (2 * k).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc Nat.choose (3 * (k + 1)) (k + 1) * ((k + 1) * (2 * k + 2) * (2 * k + 1)) *
              (k.factorial * (2 * k).factorial)
          = Nat.choose (3 * (k + 1)) (k + 1) * (k + 1).factorial * (2 * k + 2).factorial := by
            rw [hfac2, hfac3]; ring
        _ = (3 * (k + 1)).factorial := h2
        _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := hfac1
        _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
              (Nat.choose (3 * k) k * k.factorial * (2 * k).factorial) := by rw [← h1]
        _ = Nat.choose (3 * k) k * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1)) *
              (k.factorial * (2 * k).factorial) := by ring
    have hpoly : 27 * (3 * k + 1) * ((k + 1) * (2 * k + 2) * (2 * k + 1)) ≤
        4 * (3 * (k + 1) + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1)) := by
      have hdiff :
          27 * (3 * k + 1) * ((k + 1) * (2 * k + 2) * (2 * k + 1)) +
            3 * (k + 1) * (3 * k + 1) * (18 * k + 14) =
          4 * (3 * (k + 1) + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1)) := by ring
      omega
    have hdenom : 0 < (k + 1) * (2 * k + 2) * (2 * k + 1) := by positivity
    apply Nat.le_of_mul_le_mul_right _ hdenom
    calc 27 ^ (k + 1) * ((k + 1) * (2 * k + 2) * (2 * k + 1))
        = 27 * 27 ^ k * ((k + 1) * (2 * k + 2) * (2 * k + 1)) := by rw [pow_succ]; ring
      _ ≤ 27 * ((3 * k + 1) * 4 ^ k * Nat.choose (3 * k) k) *
            ((k + 1) * (2 * k + 2) * (2 * k + 1)) := by
          gcongr
      _ = 4 ^ k * Nat.choose (3 * k) k *
            (27 * (3 * k + 1) * ((k + 1) * (2 * k + 2) * (2 * k + 1))) := by ring
      _ ≤ 4 ^ k * Nat.choose (3 * k) k *
            (4 * (3 * (k + 1) + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1))) := by
          gcongr
      _ = (3 * (k + 1) + 1) * 4 ^ (k + 1) *
            (Nat.choose (3 * k) k * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1))) := by
          rw [pow_succ]; ring
      _ = (3 * (k + 1) + 1) * 4 ^ (k + 1) *
            (Nat.choose (3 * (k + 1)) (k + 1) * ((k + 1) * (2 * k + 2) * (2 * k + 1))) := by
          rw [← hstep]
      _ = (3 * (k + 1) + 1) * 4 ^ (k + 1) * Nat.choose (3 * (k + 1)) (k + 1) *
            ((k + 1) * (2 * k + 2) * (2 * k + 1)) := by ring

private lemma prime_count_le_div3_add_2 (x : ℕ) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ x / 3 + 2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 10
    · interval_cases x <;> decide
    · have hsub : ((Finset.range (x + 1)).filter Nat.Prime) =
          ((Finset.range ((x - 6) + 1)).filter Nat.Prime) ∪
          ((Finset.Icc (x - 5) x).filter Nat.Prime) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        constructor
        · rintro ⟨hp1, hp2⟩
          by_cases hlt : p < x - 6 + 1
          · exact Or.inl ⟨hlt, hp2⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hp2⟩
        · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨by omega, h2⟩
          · exact ⟨by omega, h3⟩
      have hblock : ((Finset.Icc (x - 5) x).filter Nat.Prime).card ≤ 2 := by
        set B := (Finset.Icc (x - 5) x).filter Nat.Prime
        have hinj : Set.InjOn (fun p : ℕ => p % 6) (B : Set ℕ) := by
          intro p hp q hq hmod
          dsimp only at hmod
          have hpI : p ∈ Finset.Icc (x - 5) x := (Finset.mem_filter.mp hp).1
          have hqI : q ∈ Finset.Icc (x - 5) x := (Finset.mem_filter.mp hq).1
          rw [Finset.mem_Icc] at hpI hqI
          omega
        have himg_sub : B.image (fun p => p % 6) ⊆ ({1, 5} : Finset ℕ) := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
          rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
          rw [Finset.mem_Icc] at hpI
          have h2 : ¬ 2 ∣ p := by
            intro h
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h
            omega
          have h3 : ¬ 3 ∣ p := by
            intro h
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h
            omega
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        calc B.card = (B.image (fun p => p % 6)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ({1, 5} : Finset ℕ).card := Finset.card_le_card himg_sub
          _ = 2 := by decide
      have hih := ih (x - 6) (by omega)
      calc ((Finset.range (x + 1)).filter Nat.Prime).card
          ≤ ((Finset.range ((x - 6) + 1)).filter Nat.Prime).card +
              ((Finset.Icc (x - 5) x).filter Nat.Prime).card := by
            rw [hsub]; exact Finset.card_union_le _ _
        _ ≤ ((x - 6) / 3 + 2) + 2 := Nat.add_le_add hih hblock
        _ = x / 3 + 2 := by omega

private lemma choose_eq_prod_small_primes {N k : ℕ} (hk : k ≤ N)
    (hno : ∀ p, p.Prime → k < p → ¬ p ∣ Nat.choose N k) :
    Nat.choose N k =
      ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (Nat.choose N k).factorization p := by
  have hprod := Nat.prod_pow_factorization_choose N k hk
  conv_lhs => rw [← hprod]
  symm
  apply Finset.prod_subset
  · intro p hp
    have h1 := (Finset.mem_filter.mp hp).1
    rw [Finset.mem_range] at h1 ⊢
    omega
  · intro p hp hnot
    by_cases hpr : p.Prime
    · have hgt : k < p := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd (hno p hpr hgt), pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hpr, pow_zero]

private lemma upper_bound_A {N k : ℕ} (hk : k ≤ N) (hN : 0 < N)
    (hno : ∀ p, p.Prime → k < p → ¬ p ∣ Nat.choose N k) :
    Nat.choose N k ≤ N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
  rw [choose_eq_prod_small_primes hk hno]
  calc ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (Nat.choose N k).factorization p
      ≤ ∏ _p ∈ (Finset.range (k + 1)).filter Nat.Prime, N := by
        apply Finset.prod_le_prod'
        intro p _
        exact Nat.pow_factorization_choose_le hN
    _ = N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
        rw [Finset.prod_const]

private lemma upper_bound_B {N k : ℕ} (hk : k ≤ N) (hN : 0 < N)
    (hno : ∀ p, p.Prime → k < p → ¬ p ∣ Nat.choose N k) :
    Nat.choose N k ≤
      N ^ ((Finset.range (Nat.sqrt N + 1)).filter Nat.Prime).card * 4 ^ k := by
  rw [choose_eq_prod_small_primes hk hno]
  set S := (Finset.range (k + 1)).filter Nat.Prime
  set S₁ := S.filter (fun p => p ≤ Nat.sqrt N)
  set S₂ := S.filter (fun p => ¬ p ≤ Nat.sqrt N)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ Nat.sqrt N)]
  have h1 : ∏ p ∈ S₁, p ^ (Nat.choose N k).factorization p ≤
      N ^ ((Finset.range (Nat.sqrt N + 1)).filter Nat.Prime).card := by
    calc ∏ p ∈ S₁, p ^ (Nat.choose N k).factorization p
        ≤ ∏ _p ∈ S₁, N := by
          apply Finset.prod_le_prod'
          intro p _
          exact Nat.pow_factorization_choose_le hN
      _ = N ^ S₁.card := Finset.prod_const _
      _ ≤ N ^ ((Finset.range (Nat.sqrt N + 1)).filter Nat.Prime).card := by
          apply Nat.pow_le_pow_right hN
          apply Finset.card_le_card
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpS, hple⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hpS).2⟩
  have h2 : ∏ p ∈ S₂, p ^ (Nat.choose N k).factorization p ≤ 4 ^ k := by
    calc ∏ p ∈ S₂, p ^ (Nat.choose N k).factorization p
        ≤ ∏ p ∈ S₂, p := by
          apply Finset.prod_le_prod'
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpS, hgt⟩
          have hpr : p.Prime := (Finset.mem_filter.mp hpS).2
          have hsq : N < p ^ 2 := by
            have := Nat.sqrt_lt'.mp (not_le.mp hgt)
            simpa [sq] using this
          have hle1 : (Nat.choose N k).factorization p ≤ 1 :=
            Nat.factorization_choose_le_one hsq
          calc p ^ (Nat.choose N k).factorization p
              ≤ p ^ 1 := Nat.pow_le_pow_right hpr.pos hle1
            _ = p := pow_one p
      _ ≤ ∏ p ∈ S, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ S)
          intro p hp _
          exact (Finset.mem_filter.mp hp).2.pos
      _ = primorial k := rfl
      _ ≤ 4 ^ k := primorial_le_four_pow k
  exact Nat.mul_le_mul h1 h2

private lemma prime_in_interval_dvd_choose {N k p : ℕ} (hp : p.Prime)
    (h2k : 2 * k ≤ N) (hlo : N - k < p) (hhi : p ≤ N) :
    k < p ∧ p ∣ Nat.choose N k := by
  refine ⟨by omega, ?_⟩
  have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ N)
  have hdvdN : p ∣ N.factorial := hp.dvd_factorial.mpr hhi
  rw [← hfac] at hdvdN
  have hnk : ¬ p ∣ k.factorial := by
    intro h
    have := hp.dvd_factorial.mp h
    omega
  have hnnk : ¬ p ∣ (N - k).factorial := by
    intro h
    have := hp.dvd_factorial.mp h
    omega
  rcases hp.dvd_mul.mp hdvdN with hleft | hright
  · rcases hp.dvd_mul.mp hleft with hc | hkfac
    · exact hc
    · exact absurd hkfac hnk
  · exact absurd hright hnnk

private lemma pow_9_lt_16_pow (k : ℕ) (hk : 11 ≤ k) : k ^ 9 < 16 ^ (k - 3) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsub : k + 1 - 3 = (k - 3) + 1 := by omega
    rw [hsub, pow_succ]
    have hmul : (k + 1) ^ 9 ≤ 16 * k ^ 9 := by
      have h1 : 11 * (k + 1) ≤ 12 * k := by omega
      have h2 : (11 * (k + 1)) ^ 9 ≤ (12 * k) ^ 9 := Nat.pow_le_pow_left h1 9
      have h3 : (12 : ℕ) ^ 9 ≤ 16 * 11 ^ 9 := by norm_num
      have h4 : 11 ^ 9 * (k + 1) ^ 9 ≤ 16 * 11 ^ 9 * k ^ 9 := by
        calc 11 ^ 9 * (k + 1) ^ 9 = (11 * (k + 1)) ^ 9 := by rw [mul_pow]
          _ ≤ (12 * k) ^ 9 := h2
          _ = 12 ^ 9 * k ^ 9 := by rw [mul_pow]
          _ ≤ (16 * 11 ^ 9) * k ^ 9 := Nat.mul_le_mul_right _ h3
          _ = 16 * 11 ^ 9 * k ^ 9 := by ring
      have h5 : 11 ^ 9 * (k + 1) ^ 9 ≤ 11 ^ 9 * (16 * k ^ 9) := by linarith
      exact Nat.le_of_mul_le_mul_left h5 (by positivity)
    have hlt : 16 * k ^ 9 < 16 ^ (k - 3) * 16 := by
      have := Nat.mul_lt_mul_of_pos_left ih (by omega : 0 < 16)
      linarith
    exact lt_of_le_of_lt hmul hlt

private lemma pow_4_le_two_pow (t : ℕ) (ht : 16 ≤ t) : t ^ 4 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ 2 t]
    have hstep : (t + 1) ^ 4 ≤ 2 * t ^ 4 := by
      have h1 : 16 * (t + 1) ≤ 17 * t := by omega
      have h2 : (16 * (t + 1)) ^ 4 ≤ (17 * t) ^ 4 := Nat.pow_le_pow_left h1 4
      have h3 : (17 : ℕ) ^ 4 ≤ 2 * 16 ^ 4 := by norm_num
      have h4 : 16 ^ 4 * (t + 1) ^ 4 ≤ 16 ^ 4 * (2 * t ^ 4) := by
        calc 16 ^ 4 * (t + 1) ^ 4 = (16 * (t + 1)) ^ 4 := by rw [mul_pow]
          _ ≤ (17 * t) ^ 4 := h2
          _ = 17 ^ 4 * t ^ 4 := by rw [mul_pow]
          _ ≤ (2 * 16 ^ 4) * t ^ 4 := Nat.mul_le_mul_right _ h3
          _ = 16 ^ 4 * (2 * t ^ 4) := by ring
      exact Nat.le_of_mul_le_mul_left h4 (by positivity)
    linarith

private lemma nat_pow_le_two_pow_of_div {A B M : ℕ} (hM : 0 < M)
    (h16 : 16 * M ≤ B) (hAM : A * M ^ 4 ≤ (B - M) ^ 4) :
    A ^ M ≤ 2 ^ B := by
  set t := B / M
  have ht16 : 16 ≤ t := (Nat.le_div_iff_mul_le hM).mpr h16
  have htM_le : t * M ≤ B := Nat.div_mul_le_self B M
  have hB_lt : B - M < t * M := by
    have hdiv : t * M + B % M = B := by rw [mul_comm]; exact Nat.div_add_mod B M
    have hmod := Nat.mod_lt B hM
    omega
  have hAt : A ≤ t ^ 4 := by
    have h1 : A * M ^ 4 ≤ (t * M) ^ 4 :=
      le_trans hAM (Nat.pow_le_pow_left (Nat.le_of_lt hB_lt) 4)
    rw [mul_pow] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  calc A ^ M ≤ (t ^ 4) ^ M := Nat.pow_le_pow_left hAt M
    _ ≤ (2 ^ t) ^ M := Nat.pow_le_pow_left (pow_4_le_two_pow t ht16) M
    _ = 2 ^ (t * M) := by rw [← pow_mul]
    _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) htM_le

private lemma sylvester_regime1 {N k : ℕ} (hk : 11 ≤ k) (hN : k ≤ N) (hsq : 16 * k ^ 3 ≤ N ^ 2) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ Nat.choose N k := by
  by_contra hno
  have hno' : ∀ p, p.Prime → k < p → ¬ p ∣ Nat.choose N k :=
    fun p hp hgt hd => hno ⟨p, hp, hgt, hd⟩
  have hNpos : 0 < N := by omega
  have hA := upper_bound_A hN hNpos hno'
  have hpi := prime_count_le_div3_add_2 k
  have hL := choose_lower_pow hN
  have h1 : N ^ k ≤ k ^ k * N ^ (k / 3 + 2) := by
    calc N ^ k ≤ k ^ k * Nat.choose N k := hL
      _ ≤ k ^ k * N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := Nat.mul_le_mul_left _ hA
      _ ≤ k ^ k * N ^ (k / 3 + 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hNpos hpi)
  have h3 : N ^ (3 * k) ≤ k ^ (3 * k) * N ^ (k + 6) := by
    have hpow := Nat.pow_le_pow_left h1 3
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
    have hexp : (k / 3 + 2) * 3 ≤ k + 6 := by omega
    calc N ^ (3 * k) = N ^ (k * 3) := by ring_nf
      _ ≤ k ^ (k * 3) * N ^ ((k / 3 + 2) * 3) := hpow
      _ ≤ k ^ (3 * k) * N ^ (k + 6) := by
        have hkeq : k * 3 = 3 * k := by ring
        rw [hkeq]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hNpos hexp)
  have hsplit : N ^ (3 * k) = N ^ (2 * (k - 3)) * N ^ (k + 6) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit] at h3
  have hcancel : N ^ (2 * (k - 3)) ≤ k ^ (3 * k) :=
    Nat.le_of_mul_le_mul_right h3 (pow_pos hNpos _)
  have hcontra : k ^ (3 * k) < N ^ (2 * (k - 3)) := by
    calc k ^ (3 * k) = k ^ 9 * k ^ (3 * (k - 3)) := by
          rw [← pow_add]; congr 1; omega
      _ < 16 ^ (k - 3) * k ^ (3 * (k - 3)) :=
          Nat.mul_lt_mul_of_pos_right (pow_9_lt_16_pow k hk) (by positivity)
      _ = (16 * k ^ 3) ^ (k - 3) := by rw [mul_pow, ← pow_mul]
      _ ≤ (N ^ 2) ^ (k - 3) := Nat.pow_le_pow_left hsq (k - 3)
      _ = N ^ (2 * (k - 3)) := by rw [← pow_mul]
  omega

private lemma sylvester_regime2 {N k : ℕ} (hk : 160 ≤ k) (hN : k ≤ N)
    (hupper : N ^ 2 < 16 * k ^ 3) (hlower : (4 * k) ^ 5 < N ^ 4) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ Nat.choose N k := by
  by_contra hno
  have hno' : ∀ p, p.Prime → k < p → ¬ p ∣ Nat.choose N k :=
    fun p hp hgt hd => hno ⟨p, hp, hgt, hd⟩
  have hNpos : 0 < N := by omega
  have hB := upper_bound_B hN hNpos hno'
  have hpi := prime_count_le_div3_add_2 (Nat.sqrt N)
  have hL := choose_lower_pow hN
  set s := Nat.sqrt N
  set m := s / 3 + 2
  have h1 : N ^ k ≤ (4 * k) ^ k * N ^ m := by
    calc N ^ k ≤ k ^ k * Nat.choose N k := hL
      _ ≤ k ^ k * (N ^ ((Finset.range (s + 1)).filter Nat.Prime).card * 4 ^ k) :=
          Nat.mul_le_mul_left _ hB
      _ ≤ k ^ k * (N ^ m * 4 ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hNpos hpi))
      _ = (4 * k) ^ k * N ^ m := by rw [mul_pow]; ring
  have h5m : 5 * m ≤ k := by
    have hs4 : s ^ 4 < 16 * k ^ 3 := by
      have hs2 : s ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ ≤ N ^ 2 := Nat.pow_le_pow_left hs2 2
        _ < 16 * k ^ 3 := hupper
    have hpoly : 10000 * k ^ 3 ≤ (3 * k - 30) ^ 4 := by
      have h160 : 0 ≤ (k : ℤ) - 160 := by omega
      have hz : (10000 : ℤ) * (k : ℤ) ^ 3 ≤ (3 * (k : ℤ) - 30) ^ 4 := by
        nlinarith [sq_nonneg ((k : ℤ) - 160), h160]
      have hcast : ((3 * k - 30 : ℕ) : ℤ) = 3 * (k : ℤ) - 30 := by omega
      zify
      rw [hcast]
      exact hz
    have h5s4 : (5 * s) ^ 4 < (3 * k - 30) ^ 4 := by
      calc (5 * s) ^ 4 = 625 * s ^ 4 := by ring
        _ < 625 * (16 * k ^ 3) := by omega
        _ = 10000 * k ^ 3 := by ring
        _ ≤ (3 * k - 30) ^ 4 := hpoly
    have h5s : 5 * s < 3 * k - 30 := by
      by_contra hge
      have hle : 3 * k - 30 ≤ 5 * s := by omega
      have := Nat.pow_le_pow_left hle 4
      omega
    omega
  have hpow5 := Nat.pow_le_pow_left h1 5
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow5
  have hsplit : N ^ (k * 5) = N ^ (5 * k - 5 * m) * N ^ (m * 5) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit] at hpow5
  have hcancel : N ^ (5 * k - 5 * m) ≤ (4 * k) ^ (k * 5) :=
    Nat.le_of_mul_le_mul_right hpow5 (pow_pos hNpos _)
  have hcontra : (4 * k) ^ (k * 5) < N ^ (5 * k - 5 * m) := by
    calc (4 * k) ^ (k * 5) = ((4 * k) ^ 5) ^ k := by rw [← pow_mul]; ring_nf
      _ < (N ^ 4) ^ k := Nat.pow_lt_pow_left hlower (by omega)
      _ = N ^ (4 * k) := by rw [← pow_mul]
      _ ≤ N ^ (5 * k - 5 * m) := Nat.pow_le_pow_right hNpos (by omega)
  omega

private lemma sylvester_regime3 {N k : ℕ} (hk : 178 ≤ k) (h16k : 16 * k ≤ N)
    (hupper : N ^ 4 ≤ (4 * k) ^ 5) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ Nat.choose N k := by
  by_contra hno
  have hno' : ∀ p, p.Prime → k < p → ¬ p ∣ Nat.choose N k :=
    fun p hp hgt hd => hno ⟨p, hp, hgt, hd⟩
  have hNpos : 0 < N := by omega
  have hkN : k ≤ N := by omega
  have hB := upper_bound_B hkN hNpos hno'
  have hpi := prime_count_le_div3_add_2 (Nat.sqrt N)
  have hL := choose_lower_pow hkN
  set s := Nat.sqrt N
  set m := s / 3 + 2
  have h1 : N ^ k ≤ (4 * k) ^ k * N ^ m := by
    calc N ^ k ≤ k ^ k * Nat.choose N k := hL
      _ ≤ k ^ k * (N ^ ((Finset.range (s + 1)).filter Nat.Prime).card * 4 ^ k) :=
          Nat.mul_le_mul_left _ hB
      _ ≤ k ^ k * (N ^ m * 4 ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hNpos hpi))
      _ = (4 * k) ^ k * N ^ m := by rw [mul_pow]; ring
  have h2 : 4 ^ k ≤ N ^ m := by
    have h4k : (4 * k) ^ k * 4 ^ k ≤ N ^ k := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega : 4 * k * 4 ≤ N) k
    have h3 : (4 * k) ^ k * 4 ^ k ≤ (4 * k) ^ k * N ^ m := le_trans h4k h1
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)
  have h8m : 8 * m ≤ k := by
    have hs8 : s ^ 8 ≤ 1024 * k ^ 5 := by
      have hs2 : s ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
      calc s ^ 8 = (s ^ 2) ^ 4 := by ring
        _ ≤ N ^ 4 := Nat.pow_le_pow_left hs2 4
        _ ≤ (4 * k) ^ 5 := hupper
        _ = 1024 * k ^ 5 := by ring
    have hpoly : (8 : ℕ) ^ 8 * 1024 * k ^ 5 ≤ (3 * k - 48) ^ 8 := by
      have hlin : 178 * (3 * k - 48) ≥ (3 * 178 - 48) * k := by omega
      have hpow8 : ((3 * 178 - 48) * k) ^ 8 ≤ (178 * (3 * k - 48)) ^ 8 :=
        Nat.pow_le_pow_left hlin 8
      have hconst : (8 : ℕ) ^ 8 * 1024 * 178 ^ 8 ≤ (3 * 178 - 48) ^ 8 * 178 ^ 3 := by norm_num
      have hscale : (8 ^ 8 * 1024 * k ^ 5) * 178 ^ 8 ≤ (3 * k - 48) ^ 8 * 178 ^ 8 := by
        calc (8 ^ 8 * 1024 * k ^ 5) * 178 ^ 8
            = ((8 ^ 8 * 1024 * 178 ^ 8) * k ^ 5) := by ring
          _ ≤ ((3 * 178 - 48) ^ 8 * 178 ^ 3) * k ^ 5 := Nat.mul_le_mul_right _ hconst
          _ ≤ ((3 * 178 - 48) ^ 8 * k ^ 3) * k ^ 5 := by
              have hk3 : 178 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
              gcongr
          _ = ((3 * 178 - 48) * k) ^ 8 := by rw [mul_pow]; ring
          _ ≤ (178 * (3 * k - 48)) ^ 8 := hpow8
          _ = (3 * k - 48) ^ 8 * 178 ^ 8 := by rw [mul_pow]; ring
      exact Nat.le_of_mul_le_mul_right hscale (by positivity)
    have h8s8 : (8 * s) ^ 8 ≤ (3 * k - 48) ^ 8 := by
      calc (8 * s) ^ 8 = 8 ^ 8 * s ^ 8 := by rw [mul_pow]
        _ ≤ 8 ^ 8 * (1024 * k ^ 5) := Nat.mul_le_mul_left _ hs8
        _ = 8 ^ 8 * 1024 * k ^ 5 := by ring
        _ ≤ (3 * k - 48) ^ 8 := hpoly
    have h8s : 8 * s ≤ 3 * k - 48 := by
      by_contra hgt
      have := Nat.pow_le_pow_left (by omega : 3 * k - 48 + 1 ≤ 8 * s) 8
      have hlt : (3 * k - 48) ^ 8 < (3 * k - 48 + 1) ^ 8 :=
        Nat.pow_lt_pow_left (by omega) (by omega)
      omega
    omega
  have hs40 : 40 ≤ s := by
    apply Nat.le_sqrt.mpr
    omega
  have h60m : 60 * m ≤ 23 * s := by omega
  have hm2 : 3600 * m ^ 2 ≤ 529 * N := by
    have hs2 : s ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    calc 3600 * m ^ 2 = (60 * m) ^ 2 := by ring
      _ ≤ (23 * s) ^ 2 := Nat.pow_le_pow_left h60m 2
      _ = 529 * s ^ 2 := by ring
      _ ≤ 529 * N := Nat.mul_le_mul_left _ hs2
  have hNM4 : N * m ^ 4 ≤ (2 * k - m) ^ 4 := by
    have h15k : 15 * k ≤ 8 * (2 * k - m) := by omega
    have hrhs : (15 ^ 16) * k ^ 16 ≤ (8 ^ 16) * (2 * k - m) ^ 16 := by
      calc (15 ^ 16) * k ^ 16 = (15 * k) ^ 16 := by rw [mul_pow]
        _ ≤ (8 * (2 * k - m)) ^ 16 := Nat.pow_le_pow_left h15k 16
        _ = (8 ^ 16) * (2 * k - m) ^ 16 := by rw [mul_pow]
    have hlhs : 3600 ^ 8 * (N * m ^ 4) ^ 4 ≤ 529 ^ 8 * 1024 ^ 3 * k ^ 15 := by
      have ha : 3600 ^ 2 * m ^ 4 ≤ 529 ^ 2 * N ^ 2 := by
        calc 3600 ^ 2 * m ^ 4 = (3600 * m ^ 2) ^ 2 := by ring
          _ ≤ (529 * N) ^ 2 := Nat.pow_le_pow_left hm2 2
          _ = 529 ^ 2 * N ^ 2 := by ring
      have hb : 3600 ^ 2 * (N * m ^ 4) ≤ 529 ^ 2 * N ^ 3 := by
        calc 3600 ^ 2 * (N * m ^ 4) = N * (3600 ^ 2 * m ^ 4) := by ring
          _ ≤ N * (529 ^ 2 * N ^ 2) := Nat.mul_le_mul_left _ ha
          _ = 529 ^ 2 * N ^ 3 := by ring
      have hc : (3600 ^ 2 * (N * m ^ 4)) ^ 4 ≤ (529 ^ 2 * N ^ 3) ^ 4 :=
        Nat.pow_le_pow_left hb 4
      calc 3600 ^ 8 * (N * m ^ 4) ^ 4 = (3600 ^ 2 * (N * m ^ 4)) ^ 4 := by ring
        _ ≤ (529 ^ 2 * N ^ 3) ^ 4 := hc
        _ = 529 ^ 8 * (N ^ 4) ^ 3 := by ring
        _ ≤ 529 ^ 8 * ((4 * k) ^ 5) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hupper 3)
        _ = 529 ^ 8 * 1024 ^ 3 * k ^ 15 := by ring
    have hconst : 529 ^ 8 * 1024 ^ 3 * 8 ^ 16 ≤ 3600 ^ 8 * 15 ^ 16 := by norm_num
    have h4 : (N * m ^ 4) ^ 4 ≤ ((2 * k - m) ^ 4) ^ 4 := by
      have hscaled : (3600 ^ 8 * 8 ^ 16) * (N * m ^ 4) ^ 4 ≤
          (3600 ^ 8 * 8 ^ 16) * ((2 * k - m) ^ 4) ^ 4 := by
        calc (3600 ^ 8 * 8 ^ 16) * (N * m ^ 4) ^ 4
            = 8 ^ 16 * (3600 ^ 8 * (N * m ^ 4) ^ 4) := by ring
          _ ≤ 8 ^ 16 * (529 ^ 8 * 1024 ^ 3 * k ^ 15) := Nat.mul_le_mul_left _ hlhs
          _ = (529 ^ 8 * 1024 ^ 3 * 8 ^ 16) * k ^ 15 := by ring
          _ ≤ (3600 ^ 8 * 15 ^ 16) * k ^ 15 := Nat.mul_le_mul_right _ hconst
          _ ≤ (3600 ^ 8 * 15 ^ 16) * k ^ 16 := by
              have : k ^ 15 ≤ k ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
              gcongr
          _ = 3600 ^ 8 * (15 ^ 16 * k ^ 16) := by ring
          _ ≤ 3600 ^ 8 * (8 ^ 16 * (2 * k - m) ^ 16) := Nat.mul_le_mul_left _ hrhs
          _ = (3600 ^ 8 * 8 ^ 16) * ((2 * k - m) ^ 4) ^ 4 := by ring
      exact Nat.le_of_mul_le_mul_left hscaled (by positivity)
    by_contra hgt
    have hlt : ((2 * k - m) ^ 4) ^ 4 < (N * m ^ 4) ^ 4 :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  have hstrict : N ^ m < 2 ^ (2 * k) := by
    set t := (2 * k) / m
    have ht16 : 16 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by omega)
    have htM_le : t * m ≤ 2 * k := Nat.div_mul_le_self (2 * k) m
    have hB_lt : 2 * k - m < t * m := by
      have hdiv : t * m + (2 * k) % m = 2 * k := by rw [mul_comm]; exact Nat.div_add_mod (2 * k) m
      have hmod := Nat.mod_lt (2 * k) (by omega : 0 < m)
      omega
    have hAt : N < t ^ 4 := by
      have h1 : N * m ^ 4 < (t * m) ^ 4 :=
        lt_of_le_of_lt hNM4 (Nat.pow_lt_pow_left hB_lt (by omega))
      rw [mul_pow] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
    calc N ^ m < (t ^ 4) ^ m := Nat.pow_lt_pow_left hAt (by omega)
      _ ≤ (2 ^ t) ^ m := Nat.pow_le_pow_left (pow_4_le_two_pow t ht16) m
      _ = 2 ^ (t * m) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) htM_le
  have h4eq : 4 ^ k = 2 ^ (2 * k) := by
    calc 4 ^ k = (2 ^ 2) ^ k := by norm_num
      _ = 2 ^ (2 * k) := by rw [← pow_mul]
  omega

private lemma sylvester_regime4 {N k : ℕ} (hk : 1164 ≤ k) (h3k : 3 * k + 1 ≤ N)
    (h16k : N < 16 * k) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ Nat.choose N k := by
  by_contra hno
  have hno' : ∀ p, p.Prime → k < p → ¬ p ∣ Nat.choose N k :=
    fun p hp hgt hd => hno ⟨p, hp, hgt, hd⟩
  have hNpos : 0 < N := by omega
  have hkN : k ≤ N := by omega
  have hB := upper_bound_B hkN hNpos hno'
  have hpi := prime_count_le_div3_add_2 (Nat.sqrt N)
  have h3kL := choose_3k_lower k
  have hmono : Nat.choose (3 * k) k ≤ Nat.choose N k := Nat.choose_le_choose k (by omega)
  set s := Nat.sqrt N
  set m := s / 3 + 2
  have h1 : 27 ^ k ≤ (3 * k + 1) * 16 ^ k * N ^ m := by
    calc 27 ^ k ≤ (3 * k + 1) * 4 ^ k * Nat.choose (3 * k) k := h3kL
      _ ≤ (3 * k + 1) * 4 ^ k * Nat.choose N k := Nat.mul_le_mul_left _ hmono
      _ ≤ (3 * k + 1) * 4 ^ k * (N ^ ((Finset.range (s + 1)).filter Nat.Prime).card * 4 ^ k) :=
          Nat.mul_le_mul_left _ hB
      _ ≤ (3 * k + 1) * 4 ^ k * (N ^ m * 4 ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hNpos hpi))
      _ = (3 * k + 1) * (4 ^ k * 4 ^ k) * N ^ m := by ring
      _ = (3 * k + 1) * 16 ^ k * N ^ m := by
          have h16 : 4 ^ k * 4 ^ k = 16 ^ k := by rw [← mul_pow]; norm_num
          rw [h16]
  set M := s + 9
  have h3m3 : 3 * m + 3 ≤ M := by omega
  have hcube : 27 ^ (3 * k) ≤ 16 ^ (3 * k) * N ^ M := by
    have hp3 := Nat.pow_le_pow_left h1 3
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hp3
    have h3k1 : (3 * k + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left h3k 3
    calc 27 ^ (3 * k) = 27 ^ (k * 3) := by ring_nf
      _ ≤ (3 * k + 1) ^ 3 * 16 ^ (k * 3) * N ^ (m * 3) := hp3
      _ ≤ N ^ 3 * 16 ^ (3 * k) * N ^ (3 * m) := by
          have hkeq : k * 3 = 3 * k := by ring
          have hmeq : m * 3 = 3 * m := by ring
          rw [hkeq, hmeq]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3k1)
      _ = 16 ^ (3 * k) * N ^ (3 * m + 3) := by rw [pow_add]; ring
      _ ≤ 16 ^ (3 * k) * N ^ M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hNpos h3m3)
  have h2pow : 2 ^ (2 * k) < N ^ M := by
    have h16lt : 16 ^ (3 * k) * 2 ^ (2 * k) < 27 ^ (3 * k) := by
      have hbase : 16 ^ 3 * 2 ^ 2 < 27 ^ 3 := by norm_num
      calc 16 ^ (3 * k) * 2 ^ (2 * k) = (16 ^ 3 * 2 ^ 2) ^ k := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
        _ < (27 ^ 3) ^ k := Nat.pow_lt_pow_left hbase (by omega)
        _ = 27 ^ (3 * k) := by rw [← pow_mul]
    have hlt : 16 ^ (3 * k) * 2 ^ (2 * k) < 16 ^ (3 * k) * N ^ M :=
      lt_of_lt_of_le h16lt hcube
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hs2 : s ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have h8M : 8 * M ≤ k := by
    have h64s : (8 * s) ^ 2 < (k - 72) ^ 2 := by
      have h1 : (8 * s) ^ 2 < 1024 * k := by
        calc (8 * s) ^ 2 = 64 * s ^ 2 := by ring
          _ ≤ 64 * N := Nat.mul_le_mul_left _ hs2
          _ < 64 * (16 * k) := by omega
          _ = 1024 * k := by ring
      have h2 : 1024 * k ≤ (k - 72) ^ 2 := by
        have hz : (1024 : ℤ) * (k : ℤ) ≤ ((k : ℤ) - 72) ^ 2 := by
          nlinarith [sq_nonneg ((k : ℤ) - 1164)]
        zify
        have hc : ((k - 72 : ℕ) : ℤ) = (k : ℤ) - 72 := by omega
        rw [hc]
        exact hz
      omega
    have h8s : 8 * s < k - 72 := by
      by_contra hge
      have := Nat.pow_le_pow_left (by omega : k - 72 ≤ 8 * s) 2
      omega
    omega
  have hs54 : 54 ≤ s := by
    apply Nat.le_sqrt.mpr
    omega
  have h6M : 6 * M ≤ 7 * s := by omega
  have hNM4 : N * M ^ 4 ≤ (2 * k - M) ^ 4 := by
    have h36M : 36 * M ^ 2 ≤ 784 * k := by
      calc 36 * M ^ 2 = (6 * M) ^ 2 := by ring
        _ ≤ (7 * s) ^ 2 := Nat.pow_le_pow_left h6M 2
        _ = 49 * s ^ 2 := by ring
        _ ≤ 49 * N := Nat.mul_le_mul_left _ hs2
        _ ≤ 49 * (16 * k) := by omega
        _ = 784 * k := by ring
    have hlhs : 1296 * (N * M ^ 4) ≤ 16 * 784 ^ 2 * k ^ 3 := by
      have hm4 : 1296 * M ^ 4 ≤ 784 ^ 2 * k ^ 2 := by
        calc 1296 * M ^ 4 = (36 * M ^ 2) ^ 2 := by ring
          _ ≤ (784 * k) ^ 2 := Nat.pow_le_pow_left h36M 2
          _ = 784 ^ 2 * k ^ 2 := by ring
      calc 1296 * (N * M ^ 4) = N * (1296 * M ^ 4) := by ring
        _ ≤ (16 * k) * (784 ^ 2 * k ^ 2) := Nat.mul_le_mul (by omega) hm4
        _ = 16 * 784 ^ 2 * k ^ 3 := by ring
    have h15k : 15 * k ≤ 8 * (2 * k - M) := by omega
    have hrhs : 15 ^ 4 * k ^ 4 ≤ 4096 * (2 * k - M) ^ 4 := by
      calc 15 ^ 4 * k ^ 4 = (15 * k) ^ 4 := by rw [mul_pow]
        _ ≤ (8 * (2 * k - M)) ^ 4 := Nat.pow_le_pow_left h15k 4
        _ = 4096 * (2 * k - M) ^ 4 := by ring
    have hconst : 16 * 784 ^ 2 * 4096 ≤ 1296 * 15 ^ 4 * 1164 := by norm_num
    have hscaled : (1296 * 4096) * (N * M ^ 4) ≤ (1296 * 4096) * (2 * k - M) ^ 4 := by
      calc (1296 * 4096) * (N * M ^ 4) = 4096 * (1296 * (N * M ^ 4)) := by ring
        _ ≤ 4096 * (16 * 784 ^ 2 * k ^ 3) := Nat.mul_le_mul_left _ hlhs
        _ = (16 * 784 ^ 2 * 4096) * k ^ 3 := by ring
        _ ≤ (1296 * 15 ^ 4 * 1164) * k ^ 3 := Nat.mul_le_mul_right _ hconst
        _ ≤ (1296 * 15 ^ 4 * k) * k ^ 3 := by gcongr
        _ = 1296 * (15 ^ 4 * k ^ 4) := by ring
        _ ≤ 1296 * (4096 * (2 * k - M) ^ 4) := Nat.mul_le_mul_left _ hrhs
        _ = (1296 * 4096) * (2 * k - M) ^ 4 := by ring
    exact Nat.le_of_mul_le_mul_left hscaled (by positivity)
  have hle := nat_pow_le_two_pow_of_div (A := N) (B := 2 * k) (M := M) (by omega)
    (by omega) hNM4
  omega

private def smallPrimes33 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137]

private lemma prime_mem_smallPrimes33 {q : ℕ} (hq : q.Prime) (hle : q ≤ 137) :
    q ∈ smallPrimes33 := by
  have hchk : (List.range 138).all (fun n =>
      decide (n < 2) || smallPrimes33.contains n ||
        smallPrimes33.any (fun d => decide (1 < d ∧ d < n ∧ n % d = 0))) = true := by
    decide
  have h := List.all_eq_true.mp hchk q (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.any_eq_true] at h
  rcases h with (hsmall | hmem) | ⟨d, _, hd1, hdq, hdvd⟩
  · have := hq.two_le; omega
  · exact hmem
  · have hd : d ∣ q := Nat.dvd_of_mod_eq_zero hdvd
    rcases hq.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega

private def isPrimeFast (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 19321) &&
    smallPrimes33.all (fun q => decide (p ≤ q) || decide (p % q ≠ 0))

private lemma prime_of_isPrimeFast {p : ℕ} (h : isPrimeFast p = true) : p.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  rcases h with ⟨⟨hp2, hpmax⟩, hall⟩
  by_contra hnotpr
  set r := p.minFac
  have hrpr : r.Prime := Nat.minFac_prime (by omega)
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hr2 : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnotpr
  have hr137 : r ≤ 137 := by
    have hr138 : r ≤ 138 := by nlinarith
    have hne138 : r ≠ 138 := by
      intro heq; rw [heq] at hrpr; exact absurd hrpr (by decide)
    omega
  have hr_lt_p : r < p := by
    have hrle : r ≤ p := Nat.le_of_dvd (by omega) hrp
    have hrne : r ≠ p := fun heq => hnotpr (heq ▸ hrpr)
    omega
  rcases hall r (prime_mem_smallPrimes33 hrpr hr137) with hle | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hrp)

private def checkGap (d : ℕ) : List ℕ → Bool
  | [] => false
  | [_] => true
  | p :: q :: rest =>
      if decide (p < q ∧ q ≤ p + d) then checkGap d (q :: rest) else false

private lemma exists_prime_of_ladder {d k N : ℕ} {L : List ℕ}
    (hall : L.all isPrimeFast = true) (hgap : checkGap d L = true)
    (hd : 0 < d) (hdk : d ≤ k)
    (hlo : match L with | [] => False | p₀ :: _ => p₀ ≤ N)
    (hhi : N ≤ L.getLast (by cases L <;> simp [checkGap] at hgap ⊢)) :
    ∃ p : ℕ, p.Prime ∧ N - k < p ∧ p ≤ N := by
  induction L with
  | nil => simp [checkGap] at hgap
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hall
      simp only [List.getLast_singleton] at hhi
      have hEq : p = N := by omega
      subst hEq
      have hpr : p.Prime := prime_of_isPrimeFast hall
      exact ⟨p, hpr, by have := hpr.two_le; omega, le_rfl⟩
    | cons q rest' =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hpr : p.Prime := prime_of_isPrimeFast hall.1
      have hrest_all : (q :: rest').all isPrimeFast = true := by
        simpa [List.all_cons] using hall.2
      unfold checkGap at hgap
      split at hgap
      · rename_i hcond
        simp only [decide_eq_true_eq] at hcond
        have hpq : p < q := hcond.1
        have hstep : q ≤ p + d := hcond.2
        by_cases hNq : N < q
        · exact ⟨p, hpr, by have := hpr.two_le; omega, hlo⟩
        · have hqN : q ≤ N := by omega
          exact ih hrest_all hgap hqN (by simpa using hhi)
      · contradiction

private def ladder1 : List ℕ :=
  [523, 701, 877, 1051, 1229, 1399, 1571, 1747, 1913, 2089, 2267, 2441, 2617, 2791, 2969,
   3137, 3313, 3491, 3659, 3833, 4007, 4177, 4349, 4523, 4691, 4861, 5039, 5209, 5387, 5563,
   5741, 5903, 6079, 6257, 6427, 6599, 6763, 6917, 7079, 7253, 7417, 7591, 7759, 7937, 8111,
   8287, 8461, 8629, 8807, 8971, 9137, 9311, 9479, 9649, 9817, 9973, 10151, 10321, 10499,
   10667, 10837, 11003, 11177, 11353, 11527, 11701, 11867, 12043, 12211, 12379, 12553, 12721,
   12899, 13063, 13241, 13417, 13591, 13763, 13933, 14107, 14281, 14449, 14627, 14797, 14969,
   15139, 15313, 15473, 15649, 15823, 16001, 16141, 16319, 16493, 16661, 16831, 16993, 17167,
   17341, 17519, 17683, 17851, 18013, 18191, 18367, 18541, 18719]

private def ladder2 : List ℕ :=
  [199, 263, 331, 397, 463, 523, 587, 653, 719, 787, 853, 919, 983, 1051, 1117, 1181, 1249,
   1307, 1373, 1439, 1499, 1567, 1627, 1693, 1759, 1823, 1889, 1951, 2017, 2083, 2143, 2207,
   2273, 2341, 2399, 2467, 2531, 2593, 2659, 2719, 2777, 2843, 2909, 2971, 3037, 3089, 3137,
   3203, 3271, 3331, 3391, 3457, 3517, 3583, 3643, 3709, 3769, 3833, 3889, 3947, 4013, 4079,
   4139, 4201, 4261, 4327, 4391, 4457, 4523, 4591, 4657, 4723, 4789, 4831, 4889, 4957, 5023,
   5087, 5153, 5209, 5273, 5333, 5399, 5449, 5507, 5573, 5641, 5701, 5749, 5813, 5881, 5939,
   6007, 6073, 6133, 6199, 6263, 6329, 6397, 6451, 6491, 6553, 6619, 6679, 6737, 6803, 6871,
   6917, 6983, 7043, 7109, 7177, 7243, 7309, 7369, 7433, 7499, 7561, 7621, 7687, 7753, 7817,
   7883, 7951, 8017, 8081, 8147, 8209, 8273, 8329, 8389, 8447, 8513, 8581, 8647, 8713, 8779,
   8839, 8893, 8951, 9013, 9067, 9133, 9199, 9257, 9323, 9391, 9439, 9497, 9551]

private def ladder3 : List ℕ :=
  [103, 137, 167, 199, 233, 263, 293, 317, 349, 383, 409, 443, 467, 499, 523, 557, 587, 619,
   653, 683, 709, 743, 773, 797, 829, 863, 887, 919, 953, 983, 1013, 1039, 1069, 1103, 1129,
   1163, 1193, 1223, 1249, 1283, 1307, 1327, 1361, 1381, 1409, 1439, 1471, 1499, 1531, 1559,
   1583, 1613, 1637, 1669, 1699, 1733, 1759, 1789, 1823, 1847, 1879, 1913, 1933, 1951, 1979,
   2011, 2039, 2069, 2099, 2131, 2161, 2179, 2213, 2243]

private def ladder4 : List ℕ :=
  [53, 71, 89, 107, 113, 131, 149, 167, 181, 199, 211, 229, 241, 257, 271, 283, 293, 311, 317,
   331, 349, 367, 383, 401, 419, 433, 449, 467, 479, 491, 509, 523, 541, 557, 571, 587, 601,
   619, 631, 647, 661, 677, 691, 709, 727, 743, 761, 773, 787, 797, 811, 829]

private lemma ladder1_all : ladder1.all isPrimeFast = true := by decide
private lemma ladder1_gap : checkGap 178 ladder1 = true := by decide
private lemma ladder1_last : ladder1.getLast (by decide) = 18719 := by decide
private lemma ladder2_all : ladder2.all isPrimeFast = true := by decide
private lemma ladder2_gap : checkGap 68 ladder2 = true := by decide
private lemma ladder2_last : ladder2.getLast (by decide) = 9551 := by decide
private lemma ladder3_all : ladder3.all isPrimeFast = true := by decide
private lemma ladder3_gap : checkGap 35 ladder3 = true := by decide
private lemma ladder3_last : ladder3.getLast (by decide) = 2243 := by decide
private lemma ladder4_all : ladder4.all isPrimeFast = true := by decide
private lemma ladder4_gap : checkGap 18 ladder4 = true := by decide
private lemma ladder4_last : ladder4.getLast (by decide) = 829 := by decide

private def smallN0 : ℕ → ℕ
  | 1 => 2
  | 2 => 5
  | 3 => 28
  | 4 => 17
  | 5 => 56
  | 6 => 37
  | 7 => 94
  | 8 => 65
  | 9 => 53
  | 10 => 47
  | 11 => 82
  | 12 => 71
  | 13 => 118
  | 14 => 102
  | 15 => 92
  | 16 => 85
  | 17 => 124
  | _ => 0

private def checkSmallInterval (k N : ℕ) : Bool :=
  (smallPrimes33.any (fun p => decide (N - k < p ∧ p ≤ N) && isPrimeFast p)) ||
  (decide (k = 3) && decide (N = 10 ∨ N = 16 ∨ N = 22 ∨ N = 26 ∨ N = 27)) ||
  (decide (k = 5) && decide (N = 28 ∨ N = 36 ∨ N = 52))

private lemma checkSmallRange_ok :
    (List.range 18).all (fun k =>
      if k == 0 then true
      else (List.range (smallN0 k)).all (fun N =>
        if N < 2 * k + 1 then true else checkSmallInterval k N)) = true := by
  decide

private lemma sylvester_small_k {N k : ℕ} (hk1 : 1 ≤ k) (hk17 : k ≤ 17) (h2k : 2 * k + 1 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ Nat.choose N k := by
  by_cases hbig : smallN0 k ≤ N
  · by_contra hno
    have hno' : ∀ p, p.Prime → k < p → ¬ p ∣ Nat.choose N k :=
      fun p hp hgt hd => hno ⟨p, hp, hgt, hd⟩
    have hNpos : 0 < N := by omega
    have hkN : k ≤ N := by omega
    have hA := upper_bound_A hkN hNpos hno'
    have hL := choose_lower_pow hkN
    have h1 : N ^ k ≤ k ^ k * N ^ ((Finset.range (k + 1)).filter Nat.Prime).card :=
      le_trans hL (Nat.mul_le_mul_left _ hA)
    have hkey : ∀ (pi_val : ℕ),
        ((Finset.range (k + 1)).filter Nat.Prime).card = pi_val →
        pi_val < k →
        k ^ k < (smallN0 k) ^ (k - pi_val) → False := by
      intro pi_val hpi hlt hpow
      rw [hpi] at h1
      have hsplit : N ^ k = N ^ (k - pi_val) * N ^ pi_val := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at h1
      have hcancel : N ^ (k - pi_val) ≤ k ^ k :=
        Nat.le_of_mul_le_mul_right h1 (pow_pos hNpos _)
      have hmono : (smallN0 k) ^ (k - pi_val) ≤ N ^ (k - pi_val) :=
        Nat.pow_le_pow_left hbig _
      omega
    interval_cases k
    · exact hkey 0 (by decide) (by omega) (by decide)
    · exact hkey 1 (by decide) (by omega) (by decide)
    · exact hkey 2 (by decide) (by omega) (by decide)
    · exact hkey 2 (by decide) (by omega) (by decide)
    · exact hkey 3 (by decide) (by omega) (by decide)
    · exact hkey 3 (by decide) (by omega) (by decide)
    · exact hkey 4 (by decide) (by omega) (by decide)
    · exact hkey 4 (by decide) (by omega) (by decide)
    · exact hkey 4 (by decide) (by omega) (by decide)
    · exact hkey 4 (by decide) (by omega) (by decide)
    · exact hkey 5 (by decide) (by omega) (by decide)
    · exact hkey 5 (by decide) (by omega) (by decide)
    · exact hkey 6 (by decide) (by omega) (by decide)
    · exact hkey 6 (by decide) (by omega) (by decide)
    · exact hkey 6 (by decide) (by omega) (by decide)
    · exact hkey 6 (by decide) (by omega) (by decide)
    · exact hkey 7 (by decide) (by omega) (by decide)
  · have hlt : N < smallN0 k := by omega
    have hchk : checkSmallInterval k N = true := by
      have h1 := List.all_eq_true.mp checkSmallRange_ok k (List.mem_range.mpr (by omega))
      have hk0 : (k == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; omega
      rw [hk0] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have h2 := List.all_eq_true.mp h1 N (List.mem_range.mpr hlt)
      have hNge : ¬ N < 2 * k + 1 := by omega
      simpa [hNge] using h2
    simp only [checkSmallInterval, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq] at hchk
    rcases hchk with (⟨p, _, ⟨hlo, hhi⟩, hpf⟩ | ⟨rfl, hN3⟩) | ⟨rfl, hN5⟩
    · have hpr : p.Prime := prime_of_isPrimeFast hpf
      exact ⟨p, hpr, prime_in_interval_dvd_choose hpr (by omega) hlo hhi⟩
    · rcases hN3 with rfl | rfl | rfl | rfl | rfl
      · exact ⟨5, by decide, by omega, by decide⟩
      · exact ⟨5, by decide, by omega, by decide⟩
      · exact ⟨5, by decide, by omega, by decide⟩
      · exact ⟨5, by decide, by omega, by decide⟩
      · exact ⟨5, by decide, by omega, by decide⟩
    · rcases hN5 with rfl | rfl | rfl
      · exact ⟨7, by decide, by omega, by decide⟩
      · exact ⟨7, by decide, by omega, by decide⟩
      · exact ⟨7, by decide, by omega, by decide⟩

private lemma exists_prime_gt_dvd_choose_nm {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ n - 1 < p ∧ p ∣ Nat.choose (n * m - 1) (n - 1) := by
  set k := n - 1
  set N := n * m - 1
  have hk1 : 1 ≤ k := by omega
  by_cases hm2 : m = 2
  · have hN2 : N = 2 * k + 1 := by
      have : n * m = 2 * n := by subst hm2; ring
      omega
    obtain ⟨p, hpr, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k + 1) (by omega)
    have hp_le_N : p ≤ N := by
      have hne : p ≠ 2 * (k + 1) := by
        intro heq
        have hdvd : 2 ∣ p := ⟨k + 1, heq⟩
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp hdvd
        omega
      omega
    exact ⟨p, hpr, prime_in_interval_dvd_choose hpr (by omega) (by omega) hp_le_N⟩
  · have hm3 : 3 ≤ m := by omega
    have h3k : 3 * k + 2 ≤ N := by
      have : n * 3 ≤ n * m := Nat.mul_le_mul_left n hm3
      omega
    by_cases hk17 : k ≤ 17
    · exact sylvester_small_k hk1 hk17 (by omega)
    · by_cases hreg1 : 16 * k ^ 3 ≤ N ^ 2
      · exact sylvester_regime1 (by omega) (by omega) hreg1
      · have hreg1' : N ^ 2 < 16 * k ^ 3 := Nat.lt_of_not_ge hreg1
        by_cases hk178 : k < 178
        · by_cases hk35 : k < 35
          · have hN829 : N ≤ 829 := by
              by_contra hgt
              have h1 : 830 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
              have h2 : 16 * k ^ 3 ≤ 16 * 34 ^ 3 :=
                Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 3)
              have h3 : 16 * 34 ^ 3 < 830 ^ 2 := by norm_num
              omega
            obtain ⟨p, hpr, hlo, hhi⟩ := exists_prime_of_ladder (N := N) ladder4_all ladder4_gap
              (by omega) (by omega : 18 ≤ k) (by simp [ladder4]; omega) (by rw [ladder4_last]; omega)
            exact ⟨p, hpr, prime_in_interval_dvd_choose hpr (by omega) hlo hhi⟩
          · by_cases hk68 : k < 68
            · have hN2243 : N ≤ 2243 := by
                by_contra hgt
                have h1 : 2244 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
                have h2 : 16 * k ^ 3 ≤ 16 * 67 ^ 3 :=
                  Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 3)
                have h3 : 16 * 67 ^ 3 < 2244 ^ 2 := by norm_num
                omega
              obtain ⟨p, hpr, hlo, hhi⟩ := exists_prime_of_ladder (N := N) ladder3_all ladder3_gap
                (by omega) (by omega : 35 ≤ k) (by simp [ladder3]; omega) (by rw [ladder3_last]; omega)
              exact ⟨p, hpr, prime_in_interval_dvd_choose hpr (by omega) hlo hhi⟩
            · have hN9551 : N ≤ 9551 := by
                by_contra hgt
                have h1 : 9552 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
                have h2 : 16 * k ^ 3 ≤ 16 * 177 ^ 3 :=
                  Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 3)
                have h3 : 16 * 177 ^ 3 < 9552 ^ 2 := by norm_num
                omega
              obtain ⟨p, hpr, hlo, hhi⟩ := exists_prime_of_ladder (N := N) ladder2_all ladder2_gap
                (by omega) (by omega : 68 ≤ k) (by simp [ladder2]; omega) (by rw [ladder2_last]; omega)
              exact ⟨p, hpr, prime_in_interval_dvd_choose hpr (by omega) hlo hhi⟩
        · have hk178' : 178 ≤ k := Nat.le_of_not_lt hk178
          by_cases hreg2 : (4 * k) ^ 5 < N ^ 4
          · exact sylvester_regime2 (by omega) (by omega) hreg1' hreg2
          · have hreg2' : N ^ 4 ≤ (4 * k) ^ 5 := Nat.le_of_not_gt hreg2
            by_cases h16k : 16 * k ≤ N
            · exact sylvester_regime3 hk178' h16k hreg2'
            · have h16k' : N < 16 * k := Nat.lt_of_not_ge h16k
              by_cases hk1164 : 1164 ≤ k
              · exact sylvester_regime4 hk1164 (by omega) h16k'
              · obtain ⟨p, hpr, hlo, hhi⟩ := exists_prime_of_ladder (N := N) ladder1_all ladder1_gap
                  (by omega) hk178' (by simp [ladder1]; omega) (by rw [ladder1_last]; omega)
                exact ⟨p, hpr, prime_in_interval_dvd_choose hpr (by omega) hlo hhi⟩

private lemma no_exact_uniformity {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ¬ ∃ (t : ℕ) (lines : Fin t → Fin n ⊕ Fin m),
      ∀ S T : Finset (Grid n m), S.card = n → T.card = n →
        hits lines S = hits lines T := by
  rintro ⟨t, lines, hunif⟩
  set S₀ : Finset (Grid n m) := colSet 0
  set c : ℕ := hits lines S₀
  have hS₀ : S₀.card = n := card_colSet 0
  have hsum : ∑ S ∈ nSubsets n m, hits lines S = Nat.choose (n * m) n * c := by
    have hconst : ∀ S ∈ nSubsets n m, hits lines S = c := fun S hS =>
      hunif S S₀ ((mem_nSubsets_iff S).mp hS) hS₀
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_nSubsets]
  have htot := sum_hits_eq lines
  rw [hsum] at htot
  have hchoose_eq : Nat.choose (n * m) n = m * Nat.choose (n * m - 1) (n - 1) := by
    have hnm_ge_n : n ≤ n * m := Nat.le_mul_of_pos_right n (by omega)
    have hsub_eq : n * m - 1 - (n - 1) = n * m - n := by omega
    have h1 := Nat.choose_mul_factorial_mul_factorial hnm_ge_n
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : n - 1 ≤ n * m - 1)
    rw [hsub_eq] at h2
    have hfac_nm : (n * m).factorial = (n * m) * (n * m - 1).factorial := by
      have : n * m = (n * m - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.factorial_succ, ← this]
    have hfac_n : n.factorial = n * (n - 1).factorial := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.factorial_succ, ← this]
    have hpos : 0 < n * (n - 1).factorial * (n * m - n).factorial :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc Nat.choose (n * m) n * (n * (n - 1).factorial * (n * m - n).factorial)
        = Nat.choose (n * m) n * n.factorial * (n * m - n).factorial := by rw [hfac_n]; ring
      _ = (n * m).factorial := h1
      _ = (n * m) * (n * m - 1).factorial := hfac_nm
      _ = (n * m) * (Nat.choose (n * m - 1) (n - 1) * (n - 1).factorial * (n * m - n).factorial) := by
          rw [← h2]
      _ = m * Nat.choose (n * m - 1) (n - 1) * (n * (n - 1).factorial * (n * m - n).factorial) := by
          ring
  rw [hchoose_eq, mul_assoc] at htot
  have hdiv_eq : Nat.choose (n * m - 1) (n - 1) * c = (n * m) ^ t :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) htot
  have hdvd : Nat.choose (n * m - 1) (n - 1) ∣ (n * m) ^ t := ⟨c, hdiv_eq.symm⟩
  obtain ⟨p, hpr, hpgt, hpC⟩ := exists_prime_gt_dvd_choose_nm hn hm
  have hp_nm : p ∣ n * m := hpr.dvd_of_dvd_pow (dvd_trans hpC hdvd)
  have hp_desc : p ∣ (n * m - 1).descFactorial (n - 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hpC _
  rw [Nat.descFactorial_eq_prod_range] at hp_desc
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hp_desc
  have hi_lt : i < n - 1 := Finset.mem_range.mp hi
  have hsub : n * m - 1 - i + (i + 1) = n * m := by
    have : n ≤ n * m := Nat.le_mul_of_pos_right n (by omega)
    omega
  have hp_j : p ∣ i + 1 := (Nat.dvd_add_right hpi).mp (hsub.symm ▸ hp_nm)
  have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hp_j
  omega

/-! ### Part 3: Periodic round schedule and quantitative exponential TV convergence -/

private lemma roundLines_castAdd {n m : ℕ} (i : Fin n) :
    roundLines n m (Fin.castAdd m i) = .inl i := by
  unfold roundLines
  simp [i.isLt]

private lemma roundLines_natAdd {n m : ℕ} (j : Fin m) :
    roundLines n m (Fin.natAdd n j) = .inr j := by
  unfold roundLines
  have hnot : ¬ n + j.val < n := by omega
  simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
  congr 1
  ext
  simp

private lemma round_row_col {n m : ℕ} [NeZero n] [NeZero m]
    (i : Fin n) (dr : Fin m) (j : Fin m) (dc : Fin n) :
    ∃ s : Fin (n + m) → Grid n m,
      shuffle (roundLines n m) s = (rowShift i dr).trans (colShift j dc) := by
  set s : Fin (n + m) → Grid n m := fun k =>
    if k.val = i.val then (0, dr)
    else if k.val = n + j.val then (dc, 0)
    else (0, 0)
  refine ⟨s, ?_⟩
  rw [shuffle_append]
  have hL : shuffle (fun r : Fin n => roundLines n m (Fin.castAdd m r))
      (fun r : Fin n => s (Fin.castAdd m r)) = rowShift i dr := by
    unfold shuffle
    have h := foldl_trans_single (N := n)
      (fun r : Fin n => shift (roundLines n m (Fin.castAdd m r)) (s (Fin.castAdd m r))) i
      (fun r hr => by
        have hval : r.val ≠ i.val := fun hv => hr (Fin.ext hv)
        have hne2 : r.val ≠ n + j.val := by have := r.isLt; omega
        simp [s, hval, hne2, shift_zero])
    rw [h, roundLines_castAdd]
    simp [s, rowShift]
  have hR : shuffle (fun c : Fin m => roundLines n m (Fin.natAdd n c))
      (fun c : Fin m => s (Fin.natAdd n c)) = colShift j dc := by
    unfold shuffle
    have h := foldl_trans_single (N := m)
      (fun c : Fin m => shift (roundLines n m (Fin.natAdd n c)) (s (Fin.natAdd n c))) j
      (fun c hc => by
        have hval : c.val ≠ j.val := fun hv => hc (Fin.ext hv)
        have hne1 : n + c.val ≠ i.val := by have := i.isLt; omega
        simp [s, Fin.val_natAdd, hval, hne1, shift_zero])
    rw [h, roundLines_natAdd]
    have hne1 : n + j.val ≠ i.val := by have := i.isLt; omega
    simp [s, Fin.val_natAdd, hne1, colShift]
  rw [hL, hR]

private lemma iterRoundLines_append {n m r₁ r₂ : ℕ} [NeZero n] [NeZero m] (hpos : 0 < n + m)
    (s : Fin ((r₁ + r₂) * (n + m)) → Grid n m) :
    shuffle (iterRoundLines n m (r₁ + r₂) hpos) s =
      (shuffle (iterRoundLines n m r₁ hpos)
        (fun i : Fin (r₁ * (n + m)) =>
          s (Fin.cast (add_mul r₁ r₂ (n + m)).symm (Fin.castAdd (r₂ * (n + m)) i)))).trans
      (shuffle (iterRoundLines n m r₂ hpos)
        (fun j : Fin (r₂ * (n + m)) =>
          s (Fin.cast (add_mul r₁ r₂ (n + m)).symm (Fin.natAdd (r₁ * (n + m)) j)))) := by
  have hmul : (r₁ + r₂) * (n + m) = r₁ * (n + m) + r₂ * (n + m) := add_mul r₁ r₂ (n + m)
  have hcast : ∀ (a b : ℕ) (hab : a = b) (l : Fin b → Fin n ⊕ Fin m) (sd : Fin b → Grid n m),
      shuffle (fun k : Fin a => l (Fin.cast hab k)) (fun k : Fin a => sd (Fin.cast hab k)) =
        shuffle l sd := by
    rintro a _ rfl l sd; rfl
  have hsh := shuffle_append
    (fun k : Fin (r₁ * (n + m) + r₂ * (n + m)) =>
      iterRoundLines n m (r₁ + r₂) hpos (Fin.cast hmul.symm k))
    (fun k : Fin (r₁ * (n + m) + r₂ * (n + m)) => s (Fin.cast hmul.symm k))
  rw [hcast _ _ hmul.symm (iterRoundLines n m (r₁ + r₂) hpos) s] at hsh
  rw [hsh]
  have hL : (fun i : Fin (r₁ * (n + m)) =>
      iterRoundLines n m (r₁ + r₂) hpos (Fin.cast hmul.symm (Fin.castAdd (r₂ * (n + m)) i))) =
      iterRoundLines n m r₁ hpos := by
    funext i
    simp [iterRoundLines]
  have hR : (fun j : Fin (r₂ * (n + m)) =>
      iterRoundLines n m (r₁ + r₂) hpos (Fin.cast hmul.symm (Fin.natAdd (r₁ * (n + m)) j))) =
      iterRoundLines n m r₂ hpos := by
    funext j
    simp only [iterRoundLines, Fin.val_cast, Fin.val_natAdd, Nat.mul_add_mod_self_right]
  rw [hL, hR]

private lemma iterRoundLines_one {n m : ℕ} [NeZero n] [NeZero m] (hpos : 0 < n + m)
    (s : Fin (n + m) → Grid n m) :
    ∃ s' : Fin (1 * (n + m)) → Grid n m,
      shuffle (iterRoundLines n m 1 hpos) s' = shuffle (roundLines n m) s := by
  have h1 : 1 * (n + m) = n + m := one_mul (n + m)
  refine ⟨fun k => s (Fin.cast h1 k), ?_⟩
  have hcast : ∀ (a b : ℕ) (hab : a = b) (l : Fin b → Fin n ⊕ Fin m) (sd : Fin b → Grid n m),
      shuffle (fun k : Fin a => l (Fin.cast hab k)) (fun k : Fin a => sd (Fin.cast hab k)) =
        shuffle l sd := by
    rintro a _ rfl l sd; rfl
  have hL : iterRoundLines n m 1 hpos = fun k => roundLines n m (Fin.cast h1 k) := by
    funext k
    simp only [iterRoundLines, Fin.cast]
    congr 1
    ext
    exact Nat.mod_eq_of_lt (by simpa using k.isLt)
  rw [hL]
  exact hcast _ _ h1 (roundLines n m) s

private lemma iterRoundLines_concat_exists {n m r₁ r₂ : ℕ} [NeZero n] [NeZero m] (hpos : 0 < n + m)
    {π₁ π₂ : Equiv.Perm (Grid n m)}
    (h₁ : ∃ s₁ : Fin (r₁ * (n + m)) → Grid n m, shuffle (iterRoundLines n m r₁ hpos) s₁ = π₁)
    (h₂ : ∃ s₂ : Fin (r₂ * (n + m)) → Grid n m, shuffle (iterRoundLines n m r₂ hpos) s₂ = π₂) :
    ∃ s : Fin ((r₁ + r₂) * (n + m)) → Grid n m,
      shuffle (iterRoundLines n m (r₁ + r₂) hpos) s = π₁.trans π₂ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  have hmul : (r₁ + r₂) * (n + m) = r₁ * (n + m) + r₂ * (n + m) := add_mul r₁ r₂ (n + m)
  set s : Fin ((r₁ + r₂) * (n + m)) → Grid n m := fun k =>
    Fin.addCases s₁ s₂ (Fin.cast hmul k)
  refine ⟨s, ?_⟩
  rw [iterRoundLines_append hpos s]
  have hleft : (fun i : Fin (r₁ * (n + m)) =>
      s (Fin.cast hmul.symm (Fin.castAdd (r₂ * (n + m)) i))) = s₁ := by
    funext i; simp [s]
  have hright : (fun j : Fin (r₂ * (n + m)) =>
      s (Fin.cast hmul.symm (Fin.natAdd (r₁ * (n + m)) j))) = s₂ := by
    funext j; simp [s]
  rw [hleft, hright, hs₁, hs₂]

private lemma gadget_in_two_rounds {n m : ℕ} [NeZero n] [NeZero m] (hpos : 0 < n + m)
    (g : RCRGadget n m) :
    ∃ s : Fin (2 * (n + m)) → Grid n m,
      shuffle (iterRoundLines n m 2 hpos) s = g.perm := by
  obtain ⟨s₁, hs₁⟩ := round_row_col g.i g.d₁ g.j g.d₂
  obtain ⟨s₂, hs₂⟩ := round_row_col g.r g.d₃ 0 0
  have hr1 : ∃ s' : Fin (1 * (n + m)) → Grid n m,
      shuffle (iterRoundLines n m 1 hpos) s' = (rowShift g.i g.d₁).trans (colShift g.j g.d₂) := by
    obtain ⟨s', hs'⟩ := iterRoundLines_one hpos s₁
    exact ⟨s', hs'.trans hs₁⟩
  have hr2 : ∃ s' : Fin (1 * (n + m)) → Grid n m,
      shuffle (iterRoundLines n m 1 hpos) s' = rowShift g.r g.d₃ := by
    obtain ⟨s', hs'⟩ := iterRoundLines_one hpos s₂
    refine ⟨s', hs'.trans ?_⟩
    rw [hs₂, colShift_zero]
    rfl
  exact iterRoundLines_concat_exists hpos hr1 hr2

private lemma gadgetList_in_rounds {n m : ℕ} [NeZero n] [NeZero m] (hpos : 0 < n + m)
    (gs : List (RCRGadget n m)) :
    ∃ s : Fin (2 * gs.length * (n + m)) → Grid n m,
      shuffle (iterRoundLines n m (2 * gs.length) hpos) s = gadgetListPerm gs := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => (0, 0), ?_⟩
    simp only [shuffle, gadgetListPerm, List.foldl_nil, shift_zero, Equiv.trans_refl]
    induction List.finRange (2 * [].length * (n + m)) with
    | nil => rfl
    | cons _ _ ih => exact ih
  | append_singleton gs g ih =>
    have hlen : 2 * (gs ++ [g]).length = 2 * gs.length + 2 := by simp [Nat.mul_succ]
    rw [hlen]
    have hcat := iterRoundLines_concat_exists hpos ih (gadget_in_two_rounds hpos g)
    obtain ⟨s, hs⟩ := hcat
    refine ⟨s, ?_⟩
    rw [hs, gadgetListPerm_append]
    simp [gadgetListPerm]

private lemma exists_4n_rounds_map {n m : ℕ} [NeZero n] [NeZero m]
    (hm : 2 ≤ m) (hpos : 0 < n + m) {S T : Finset (Grid n m)}
    (hS : S.card = n) (hT : T.card = n) :
    ∃ s : Fin (4 * n * (n + m)) → Grid n m,
      S.image (shuffle (iterRoundLines n m (4 * n) hpos) s) = T := by
  obtain ⟨gs₁, hlen₁, himg₁⟩ := exists_gadgets_to_col0 hm S hS
  obtain ⟨gs₂, hlen₂, himg₂⟩ := exists_gadgets_to_col0 hm T hT
  set gs := gs₁ ++ gs₂.reverse.map RCRGadget.inv
  have hlen : 2 * gs.length = 4 * n := by simp [gs, hlen₁, hlen₂]; omega
  obtain ⟨s₀, hs₀⟩ := gadgetList_in_rounds hpos gs
  have htransfer : ∀ (a b : ℕ), a = b →
      (∃ s : Fin (a * (n + m)) → Grid n m, shuffle (iterRoundLines n m a hpos) s = gadgetListPerm gs) →
      ∃ s : Fin (b * (n + m)) → Grid n m, shuffle (iterRoundLines n m b hpos) s = gadgetListPerm gs := by
    rintro a _ rfl h; exact h
  obtain ⟨s, hs⟩ := htransfer (2 * gs.length) (4 * n) hlen ⟨s₀, hs₀⟩
  refine ⟨s, ?_⟩
  rw [hs, gadgetListPerm_append, gadgetListPerm_rev_inv]
  have himg : S.image ((gadgetListPerm gs₁).trans (gadgetListPerm gs₂)⁻¹) =
      (S.image (gadgetListPerm gs₁)).image (gadgetListPerm gs₂).symm := by
    ext x
    simp only [Finset.mem_image, Equiv.trans_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨gadgetListPerm gs₁ a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
  rw [himg, himg₁]
  exact ((image_perm_eq_iff T (colSet 0) (gadgetListPerm gs₂)).mp himg₂).symm

private noncomputable def roundKernel (n m k : ℕ) [NeZero n] [NeZero m] (hpos : 0 < n + m)
    (S T : Finset (Grid n m)) : ℝ :=
  open Classical in
  (((Finset.univ.filter (fun s : Fin (k * (n + m)) → Grid n m =>
      S.image (shuffle (iterRoundLines n m k hpos) s) = T)).card : ℝ) /
    ((n * m : ℝ) ^ (k * (n + m))))

private lemma roundKernel_nonneg {n m k : ℕ} [NeZero n] [NeZero m] (hpos : 0 < n + m)
    (S T : Finset (Grid n m)) :
    0 ≤ roundKernel n m k hpos S T := by
  unfold roundKernel
  positivity

private lemma roundKernel_row_sum {n m k : ℕ} [NeZero n] [NeZero m] (hpos : 0 < n + m)
    {S : Finset (Grid n m)} (hS : S ∈ nSubsets n m) :
    ∑ T ∈ nSubsets n m, roundKernel n m k hpos S T = 1 := by
  classical
  have hcardS : S.card = n := (mem_nSubsets_iff S).mp hS
  have hden : (0 : ℝ) < ((n * m : ℝ) ^ (k * (n + m))) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    positivity
  unfold roundKernel
  rw [← Finset.sum_div, div_eq_one_iff_eq hden.ne']
  norm_cast
  have hsum_nat :
      ∑ T ∈ nSubsets n m,
        (Finset.univ.filter (fun s : Fin (k * (n + m)) → Grid n m =>
          S.image (shuffle (iterRoundLines n m k hpos) s) = T)).card =
      (n * m) ^ (k * (n + m)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin (k * (n + m)) → Grid n m,
        (∑ T ∈ nSubsets n m,
          if S.image (shuffle (iterRoundLines n m k hpos) s) = T then 1 else 0) = 1 := by
      intro s
      have hmem : S.image (shuffle (iterRoundLines n m k hpos) s) ∈ nSubsets n m := by
        rw [mem_nSubsets_iff, Finset.card_image_of_injective _ (shuffle _ s).injective, hcardS]
      simp [Finset.sum_ite_eq, hmem]
    simp [hinner, Fintype.card_prod]
  exact hsum_nat

private lemma roundKernel_col_sum {n m k : ℕ} [NeZero n] [NeZero m] (hpos : 0 < n + m)
    {T : Finset (Grid n m)} (hT : T ∈ nSubsets n m) :
    ∑ S ∈ nSubsets n m, roundKernel n m k hpos S T = 1 := by
  classical
  have hcardT : T.card = n := (mem_nSubsets_iff T).mp hT
  have hden : (0 : ℝ) < ((n * m : ℝ) ^ (k * (n + m))) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    positivity
  unfold roundKernel
  rw [← Finset.sum_div, div_eq_one_iff_eq hden.ne']
  norm_cast
  have hsum_nat :
      ∑ S ∈ nSubsets n m,
        (Finset.univ.filter (fun s : Fin (k * (n + m)) → Grid n m =>
          S.image (shuffle (iterRoundLines n m k hpos) s) = T)).card =
      (n * m) ^ (k * (n + m)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin (k * (n + m)) → Grid n m,
        (∑ S ∈ nSubsets n m,
          if S.image (shuffle (iterRoundLines n m k hpos) s) = T then 1 else 0) = 1 := by
      intro s
      set π := shuffle (iterRoundLines n m k hpos) s
      have hmem : T.image π.symm ∈ nSubsets n m := by
        rw [mem_nSubsets_iff, Finset.card_image_of_injective _ π.symm.injective, hcardT]
      have heq : ∀ S : Finset (Grid n m), (S.image π = T) ↔ (S = T.image π.symm) := fun S =>
        image_perm_eq_iff S T π
      simp only [heq, Finset.sum_ite_eq', hmem, ↓reduceIte]
    simp [hinner, Fintype.card_prod]
  exact hsum_nat

private lemma roundKernel_4n_lower {n m : ℕ} [NeZero n] [NeZero m]
    (hm : 2 ≤ m) (hpos : 0 < n + m) {S T : Finset (Grid n m)}
    (hS : S ∈ nSubsets n m) (hT : T ∈ nSubsets n m) :
    1 / ((n * m : ℝ) ^ (4 * n * (n + m))) ≤ roundKernel n m (4 * n) hpos S T := by
  classical
  obtain ⟨s₀, hs₀⟩ := exists_4n_rounds_map hm hpos ((mem_nSubsets_iff S).mp hS)
    ((mem_nSubsets_iff T).mp hT)
  unfold roundKernel
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hposCard : 1 ≤ (Finset.univ.filter (fun s : Fin (4 * n * (n + m)) → Grid n m =>
      S.image (shuffle (iterRoundLines n m (4 * n) hpos) s) = T)).card :=
    Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
  exact_mod_cast hposCard

private lemma colDist_chapman {n m r₁ r₂ : ℕ} [NeZero n] [NeZero m] (hpos : 0 < n + m)
    {S : Finset (Grid n m)} (hS : S ∈ nSubsets n m) :
    colDist (iterRoundLines n m (r₁ + r₂) hpos) S =
      ∑ T ∈ nSubsets n m,
        roundKernel n m r₁ hpos S T * colDist (iterRoundLines n m r₂ hpos) T := by
  classical
  have hcardS : S.card = n := (mem_nSubsets_iff S).mp hS
  have hhits : hits (iterRoundLines n m (r₁ + r₂) hpos) S =
      ∑ T ∈ nSubsets n m,
        (Finset.univ.filter (fun s₁ : Fin (r₁ * (n + m)) → Grid n m =>
          S.image (shuffle (iterRoundLines n m r₁ hpos) s₁) = T)).card *
        hits (iterRoundLines n m r₂ hpos) T := by
    have hmul : (r₁ + r₂) * (n + m) = r₁ * (n + m) + r₂ * (n + m) := add_mul r₁ r₂ (n + m)
    let e : (Fin ((r₁ + r₂) * (n + m)) → Grid n m) ≃
        (Fin (r₁ * (n + m)) → Grid n m) × (Fin (r₂ * (n + m)) → Grid n m) :=
      { toFun := fun s =>
          (fun i => s (Fin.cast hmul.symm (Fin.castAdd (r₂ * (n + m)) i)),
           fun j => s (Fin.cast hmul.symm (Fin.natAdd (r₁ * (n + m)) j)))
        invFun := fun p k => Fin.addCases p.1 p.2 (Fin.cast hmul k)
        left_inv := by
          intro s
          funext k
          dsimp only
          by_cases hk : k.val < r₁ * (n + m)
          · have heq : Fin.cast hmul k = Fin.castAdd (r₂ * (n + m)) ⟨k.val, hk⟩ := by
              ext; rfl
            rw [heq, Fin.addCases_left]
            rfl
          · have hlt : k.val - r₁ * (n + m) < r₂ * (n + m) := by
              have := k.isLt; omega
            have heq : Fin.cast hmul k = Fin.natAdd (r₁ * (n + m)) ⟨k.val - r₁ * (n + m), hlt⟩ := by
              ext; simp; omega
            rw [heq, Fin.addCases_right]
            congr 1; ext; simp; omega
        right_inv := by
          rintro ⟨s₁, s₂⟩
          apply Prod.ext
          · funext i; simp
          · funext j; simp }
    have hsum1 : hits (iterRoundLines n m (r₁ + r₂) hpos) S =
        ∑ s₁ : Fin (r₁ * (n + m)) → Grid n m,
          hits (iterRoundLines n m r₂ hpos)
            (S.image (shuffle (iterRoundLines n m r₁ hpos) s₁)) := by
      unfold hits
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ (fun s => ?_)
      rw [iterRoundLines_append hpos s]
      set π₁ := shuffle (iterRoundLines n m r₁ hpos) (e s).1
      set π₂ := shuffle (iterRoundLines n m r₂ hpos) (e s).2
      have hiff : (∀ a ∈ S, ∀ b ∈ S, ((π₁.trans π₂) a).2 = ((π₁.trans π₂) b).2) ↔
          (∀ a ∈ S.image π₁, ∀ b ∈ S.image π₁, (π₂ a).2 = (π₂ b).2) := by
        constructor
        · intro h a ha b hb
          rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
          exact h a' ha' b' hb'
        · intro h a ha b hb
          exact h (π₁ a) (Finset.mem_image_of_mem π₁ ha) (π₁ b) (Finset.mem_image_of_mem π₁ hb)
      exact if_congr hiff rfl rfl
    rw [hsum1]
    have hfib : ∀ s₁ : Fin (r₁ * (n + m)) → Grid n m,
        hits (iterRoundLines n m r₂ hpos)
          (S.image (shuffle (iterRoundLines n m r₁ hpos) s₁)) =
        ∑ T ∈ nSubsets n m,
          if S.image (shuffle (iterRoundLines n m r₁ hpos) s₁) = T then
            hits (iterRoundLines n m r₂ hpos) T
          else 0 := by
      intro s₁
      have hmem : S.image (shuffle (iterRoundLines n m r₁ hpos) s₁) ∈ nSubsets n m := by
        rw [mem_nSubsets_iff, Finset.card_image_of_injective _ (shuffle _ s₁).injective, hcardS]
      simp [Finset.sum_ite_eq, hmem]
    simp_rw [hfib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    simp [Finset.sum_ite, Finset.sum_const, smul_eq_mul]
  unfold colDist roundKernel
  rw [hhits]
  have hexp : (r₁ + r₂) * (n + m) = r₁ * (n + m) + r₂ * (n + m) := add_mul r₁ r₂ (n + m)
  rw [hexp, pow_add]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro T _
  ring

private lemma sum_colDist_eq_one {n m t : ℕ} [NeZero n] [NeZero m]
    (lines : Fin t → Fin n ⊕ Fin m) :
    ∑ S ∈ nSubsets n m, colDist lines S = 1 := by
  have hden : (0 : ℝ) < (m : ℝ) * ((n * m : ℝ) ^ t) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    positivity
  unfold colDist
  rw [← Finset.sum_div, div_eq_one_iff_eq hden.ne']
  norm_cast
  exact sum_hits_eq lines

private lemma sum_unifProb_eq_one {n m : ℕ} [NeZero n] [NeZero m] :
    ∑ _S ∈ nSubsets n m, unifProb n m = 1 := by
  have hpos : 0 < Nat.choose (n * m) n := by
    apply Nat.choose_pos
    exact Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne m))
  unfold unifProb
  rw [Finset.sum_const, card_nSubsets, nsmul_eq_mul]
  have hne : (Nat.choose (n * m) n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

private lemma tvDist_le_one {n m t : ℕ} [NeZero n] [NeZero m]
    (lines : Fin t → Fin n ⊕ Fin m) :
    tvDist lines ≤ 1 := by
  unfold tvDist
  have hsum : ∑ S ∈ nSubsets n m, |colDist lines S - unifProb n m| ≤ 2 := by
    calc ∑ S ∈ nSubsets n m, |colDist lines S - unifProb n m|
        ≤ ∑ S ∈ nSubsets n m, (|colDist lines S| + |unifProb n m|) := by
          apply Finset.sum_le_sum
          intro S _
          exact abs_sub _ _
      _ = ∑ S ∈ nSubsets n m, (colDist lines S + unifProb n m) := by
          apply Finset.sum_congr rfl
          intro S _
          have h1 : 0 ≤ colDist lines S := by unfold colDist; positivity
          have h2 : 0 ≤ unifProb n m := by unfold unifProb; positivity
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
      _ = (∑ S ∈ nSubsets n m, colDist lines S) + (∑ S ∈ nSubsets n m, unifProb n m) :=
          Finset.sum_add_distrib
      _ = 1 + 1 := by rw [sum_colDist_eq_one, sum_unifProb_eq_one]
      _ = 2 := by norm_num
  linarith

private lemma doeblin_step {n m r : ℕ} [NeZero n] [NeZero m]
    (hm : 2 ≤ m) (hpos : 0 < n + m) :
    tvDist (iterRoundLines n m (4 * n + r) hpos) ≤
      (1 - 1 / ((n * m : ℝ) ^ (4 * n * (n + m)))) *
        tvDist (iterRoundLines n m r hpos) := by
  set α : ℝ := 1 / ((n * m : ℝ) ^ (4 * n * (n + m)))
  have hα_nonneg : 0 ≤ α := by positivity
  set Ω := nSubsets n m
  set f : Finset (Grid n m) → ℝ := colDist (iterRoundLines n m r hpos)
  set f' : Finset (Grid n m) → ℝ := colDist (iterRoundLines n m (4 * n + r) hpos)
  set u : ℝ := unifProb n m
  have hzero : ∑ T ∈ Ω, (f T - u) = 0 := by
    rw [Finset.sum_sub_distrib, sum_colDist_eq_one, sum_unifProb_eq_one, sub_self]
  have hcard1 : (1 : ℝ) ≤ (Ω.card : ℝ) := by
    have hposC : 1 ≤ Ω.card := by
      rw [card_nSubsets]
      exact Nat.choose_pos (Nat.le_mul_of_pos_right n (by omega))
    exact_mod_cast hposC
  have hL1 : ∑ S ∈ Ω, |f' S - u| ≤ (1 - α) * ∑ T ∈ Ω, |f T - u| := by
    have hrew : ∀ S ∈ Ω,
        f' S - u = ∑ T ∈ Ω, (roundKernel n m (4 * n) hpos S T - α) * (f T - u) := by
      intro S hS
      have hch := colDist_chapman (r₁ := 4 * n) (r₂ := r) hpos hS
      have hrow := roundKernel_row_sum (k := 4 * n) hpos hS
      calc f' S - u
          = (∑ T ∈ Ω, roundKernel n m (4 * n) hpos S T * f T) -
              (∑ T ∈ Ω, roundKernel n m (4 * n) hpos S T) * u := by
            dsimp only [f', f, u, Ω]
            rw [hch, hrow, one_mul]
        _ = ∑ T ∈ Ω, roundKernel n m (4 * n) hpos S T * (f T - u) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro T _; ring
        _ = (∑ T ∈ Ω, roundKernel n m (4 * n) hpos S T * (f T - u)) -
              α * (∑ T ∈ Ω, (f T - u)) := by
            rw [hzero, mul_zero, sub_zero]
        _ = ∑ T ∈ Ω, (roundKernel n m (4 * n) hpos S T - α) * (f T - u) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro T _; ring
    calc ∑ S ∈ Ω, |f' S - u|
        = ∑ S ∈ Ω, |∑ T ∈ Ω, (roundKernel n m (4 * n) hpos S T - α) * (f T - u)| := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [hrew S hS]
      _ ≤ ∑ S ∈ Ω, ∑ T ∈ Ω, |(roundKernel n m (4 * n) hpos S T - α) * (f T - u)| := by
          apply Finset.sum_le_sum
          intro S _
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ Ω, ∑ T ∈ Ω, (roundKernel n m (4 * n) hpos S T - α) * |f T - u| := by
          apply Finset.sum_congr rfl
          intro S hS
          apply Finset.sum_congr rfl
          intro T hT
          have hsub : 0 ≤ roundKernel n m (4 * n) hpos S T - α :=
            sub_nonneg.mpr (roundKernel_4n_lower hm hpos hS hT)
          rw [abs_mul, abs_of_nonneg hsub]
      _ = ∑ T ∈ Ω, (∑ S ∈ Ω, (roundKernel n m (4 * n) hpos S T - α)) * |f T - u| := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro T _
          rw [Finset.sum_mul]
      _ = ∑ T ∈ Ω, (1 - (Ω.card : ℝ) * α) * |f T - u| := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [Finset.sum_sub_distrib, roundKernel_col_sum hpos hT, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ Ω, (1 - α) * |f T - u| := by
          apply Finset.sum_le_sum
          intro T _
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          nlinarith
      _ = (1 - α) * ∑ T ∈ Ω, |f T - u| := by
          rw [Finset.mul_sum]
  unfold tvDist
  change (1 / 2 : ℝ) * ∑ S ∈ Ω, |f' S - u| ≤ (1 - α) * ((1 / 2 : ℝ) * ∑ T ∈ Ω, |f T - u|)
  linarith

private lemma tvDist_iterRoundLines_bound {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (r : ℕ) (hpos : 0 < n + m) :
    tvDist (iterRoundLines n m r hpos) ≤
      (1 - 1 / ((n * m : ℝ) ^ (4 * n * (n + m)))) ^ (r / (4 * n)) := by
  set α : ℝ := 1 / ((n * m : ℝ) ^ (4 * n * (n + m)))
  have h1mα : 0 ≤ 1 - α := by
    have hge1 : (1 : ℝ) ≤ (n * m : ℝ) ^ (4 * n * (n + m)) := by
      have hnm : (1 : ℝ) ≤ (n * m : ℝ) := by
        have : 1 ≤ n * m := by nlinarith
        exact_mod_cast this
      exact one_le_pow₀ hnm
    have hle1 : α ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
    linarith
  have htv_eq : ∀ a b : ℕ, a = b →
      tvDist (iterRoundLines n m a hpos) = tvDist (iterRoundLines n m b hpos) := by
    rintro a _ rfl; rfl
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hlt : r < 4 * n
    · have hdiv : r / (4 * n) = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv, pow_zero]
      exact tvDist_le_one _
    · set r' := r - 4 * n
      have hreq : r = 4 * n + r' := by omega
      have hdiv : r / (4 * n) = r' / (4 * n) + 1 := by
        have hpos4n : 0 < 4 * n := by omega
        calc r / (4 * n) = (r' + 4 * n) / (4 * n) := by congr 1; omega
          _ = r' / (4 * n) + 1 := Nat.add_div_right r' hpos4n
      have hstep := doeblin_step (n := n) (m := m) (r := r') hm hpos
      have hih := ih r' (by omega)
      rw [htv_eq r (4 * n + r') hreq, hdiv, pow_succ']
      exact le_trans hstep (mul_le_mul_of_nonneg_left hih h1mα)

private lemma tvDist_iterRoundLines_eventually_le {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ (r : ℕ) (hpos : 0 < n + m),
      tvDist (iterRoundLines n m r hpos) ≤ ε := by
  have hpos : 0 < n + m := by omega
  set α : ℝ := 1 / ((n * m : ℝ) ^ (4 * n * (n + m)))
  have hα_pos : 0 < α := by
    have hn0 : (0 : ℝ) < n := by positivity
    have hm0 : (0 : ℝ) < m := by positivity
    positivity
  have hα_le1 : α ≤ 1 := by
    have hge1 : (1 : ℝ) ≤ (n * m : ℝ) ^ (4 * n * (n + m)) := by
      have hnm : (1 : ℝ) ≤ (n * m : ℝ) := by
        have : 1 ≤ n * m := by nlinarith
        exact_mod_cast this
      exact one_le_pow₀ hnm
    exact div_le_one_of_le₀ hge1 (by positivity)
  have htend : Filter.Tendsto (fun q : ℕ => (1 - α) ^ q) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hev : ∀ᶠ q : ℕ in Filter.atTop, (1 - α) ^ q < ε :=
    htend.eventually (gt_mem_nhds hε)
  obtain ⟨q, hq⟩ := hev.exists
  refine ⟨4 * n * q, hpos, ?_⟩
  have hb := tvDist_iterRoundLines_bound hn hm (4 * n * q) hpos
  have hdiv : (4 * n * q) / (4 * n) = q := Nat.mul_div_cancel_left q (by omega)
  rw [hdiv] at hb
  exact le_trans hb (le_of_lt hq)

/-! ### Part 4: Information-theoretic support-size lower bound -/

private def StepSeed {n m : ℕ} : Fin n ⊕ Fin m → Type
  | .inl _ => Fin m
  | .inr _ => Fin n

private instance {n m : ℕ} (l : Fin n ⊕ Fin m) : Fintype (StepSeed l) := by
  cases l <;> dsimp only [StepSeed] <;> infer_instance

private lemma card_stepSeed {n m : ℕ} (l : Fin n ⊕ Fin m) :
    Fintype.card (StepSeed l) = if l.isLeft then m else n := by
  cases l <;> simp [StepSeed]

private def ReducedSeed {n m t : ℕ} (lines : Fin t → Fin n ⊕ Fin m) : Type :=
  ∀ i : Fin t, StepSeed (lines i)

private instance {n m t : ℕ} (lines : Fin t → Fin n ⊕ Fin m) :
    Fintype (ReducedSeed lines) := by
  unfold ReducedSeed
  infer_instance

private lemma card_reducedSeed {n m t : ℕ} (lines : Fin t → Fin n ⊕ Fin m) :
    Fintype.card (ReducedSeed lines) = m ^ rowShiftCount lines * n ^ colShiftCount lines := by
  have hpi : Fintype.card (ReducedSeed lines) =
      ∏ i : Fin t, Fintype.card (StepSeed (lines i)) :=
    Fintype.card_pi
  rw [hpi]
  simp_rw [card_stepSeed]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin t => (lines i).isLeft)]
  have hL : (∏ i ∈ Finset.univ.filter (fun i : Fin t => (lines i).isLeft),
      if (lines i).isLeft then m else n) = m ^ rowShiftCount lines := by
    have heq : ∀ i ∈ Finset.univ.filter (fun i : Fin t => (lines i).isLeft),
        (if (lines i).isLeft then m else n) = m := by
      intro i hi
      simp [(Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl heq, Finset.prod_const, rowShiftCount]
  have hR : (∏ i ∈ Finset.univ.filter (fun i : Fin t => ¬ (lines i).isLeft),
      if (lines i).isLeft then m else n) = n ^ colShiftCount lines := by
    have hfilt : Finset.univ.filter (fun i : Fin t => ¬ (lines i).isLeft) =
        Finset.univ.filter (fun i : Fin t => (lines i).isRight) := by
      ext i
      cases lines i <;> simp
    have heq : ∀ i ∈ Finset.univ.filter (fun i : Fin t => ¬ (lines i).isLeft),
        (if (lines i).isLeft then m else n) = n := by
      intro i hi
      simp [(Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl heq, Finset.prod_const, hfilt, colShiftCount]
  rw [hL, hR]

private def shiftRed {n m : ℕ} [NeZero n] [NeZero m] :
    (line : Fin n ⊕ Fin m) → StepSeed line → Equiv.Perm (Grid n m)
  | .inl i, d => rowShift i d
  | .inr j, d => colShift j d

private def projVal {n m : ℕ} :
    (line : Fin n ⊕ Fin m) → Grid n m → StepSeed line
  | .inl _, s => s.2
  | .inr _, s => s.1

private lemma shiftRed_projVal {n m : ℕ} [NeZero n] [NeZero m]
    (line : Fin n ⊕ Fin m) (s : Grid n m) :
    shiftRed line (projVal line s) = shift line s := by
  cases line with
  | inl i => exact (shift_inl_eq_rowShift i s).symm
  | inr j => exact (shift_inr_eq_colShift j s).symm

private def shuffleRed {n m t : ℕ} [NeZero n] [NeZero m]
    (lines : Fin t → Fin n ⊕ Fin m) (r : ReducedSeed lines) : Equiv.Perm (Grid n m) :=
  (List.finRange t).foldl (fun π i => π.trans (shiftRed (lines i) (r i))) (Equiv.refl _)

private lemma shuffle_eq_shuffleRed {n m t : ℕ} [NeZero n] [NeZero m]
    (lines : Fin t → Fin n ⊕ Fin m) (s : Fin t → Grid n m) :
    shuffle lines s = shuffleRed lines (fun i => projVal (lines i) (s i)) := by
  unfold shuffle shuffleRed
  congr 1
  funext π i
  rw [shiftRed_projVal]

private lemma info_theoretic_lower_bound {n m t : ℕ} [NeZero n] [NeZero m]
    (lines : Fin t → Fin n ⊕ Fin m) (ε : ℝ)
    (_hn : 2 ≤ n) (hm : 2 ≤ m) (_hε : 0 ≤ ε) (htv : tvDist lines ≤ ε) :
    (1 - ε) * (Nat.choose (n * m) n : ℝ) ≤
      (m : ℝ) * ((m : ℝ) ^ rowShiftCount lines) * ((n : ℝ) ^ colShiftCount lines) := by
  classical
  set Ω := nSubsets n m
  set Supp := Ω.filter (fun S => 0 < hits lines S)
  have hSupp_sub : Supp ⊆
      (Finset.univ : Finset (ReducedSeed lines × Fin m)).image
        (fun p => (colSet p.2).image (shuffleRed lines p.1).symm) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSΩ, hpos⟩
    have hcardS : S.card = n := (mem_nSubsets_iff S).mp hSΩ
    unfold hits at hpos
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hall : ∀ a ∈ S, ∀ b ∈ S, (shuffle lines s a).2 = (shuffle lines s b).2 := by
      simpa using hs
    obtain ⟨j, hj⟩ := (same_col_iff_exists_colSet hcardS (shuffle lines s)).mp hall
    refine Finset.mem_image.mpr ⟨(fun i => projVal (lines i) (s i), j), Finset.mem_univ _, ?_⟩
    rw [← shuffle_eq_shuffleRed lines s]
    exact ((image_perm_eq_iff S (colSet j) (shuffle lines s)).mp hj).symm
  have hSupp_card : Supp.card ≤ m * (m ^ rowShiftCount lines * n ^ colShiftCount lines) := by
    calc Supp.card
        ≤ ((Finset.univ : Finset (ReducedSeed lines × Fin m)).image
            (fun p => (colSet p.2).image (shuffleRed lines p.1).symm)).card :=
          Finset.card_le_card hSupp_sub
      _ ≤ (Finset.univ : Finset (ReducedSeed lines × Fin m)).card := Finset.card_image_le
      _ = Fintype.card (ReducedSeed lines) * m := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ = m * (m ^ rowShiftCount lines * n ^ colShiftCount lines) := by
          rw [card_reducedSeed]; ring
  set U : ℝ := unifProb n m
  have hU_nonneg : 0 ≤ U := by unfold U unifProb; positivity
  have hC_pos : (0 : ℝ) < (Nat.choose (n * m) n : ℝ) := by
    have : 0 < Nat.choose (n * m) n := Nat.choose_pos (Nat.le_mul_of_pos_right n (by omega))
    exact_mod_cast this
  have hzero : ∑ S ∈ Ω, (U - colDist lines S) = 0 := by
    rw [Finset.sum_sub_distrib, sum_unifProb_eq_one, sum_colDist_eq_one, sub_self]
  have hL1 : 2 * ((Ω \ Supp).card : ℝ) * U ≤ ∑ S ∈ Ω, |colDist lines S - U| := by
    have hadd : ∑ S ∈ Ω, |colDist lines S - U| =
        ∑ S ∈ Ω, (|colDist lines S - U| + (U - colDist lines S)) := by
      rw [Finset.sum_add_distrib, hzero, add_zero]
    rw [hadd]
    have hsub : Ω \ Supp ⊆ Ω := Finset.sdiff_subset
    have hge : ∑ S ∈ Ω \ Supp, (|colDist lines S - U| + (U - colDist lines S)) ≤
        ∑ S ∈ Ω, (|colDist lines S - U| + (U - colDist lines S)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro S _ _
      have hneg : -(U - colDist lines S) ≤ |colDist lines S - U| := by
        rw [neg_sub]
        exact le_abs_self _
      linarith
    have hval : ∑ S ∈ Ω \ Supp, (|colDist lines S - U| + (U - colDist lines S)) =
        2 * ((Ω \ Supp).card : ℝ) * U := by
      have hterm : ∀ S ∈ Ω \ Supp,
          |colDist lines S - U| + (U - colDist lines S) = 2 * U := by
        intro S hS
        rcases Finset.mem_sdiff.mp hS with ⟨hSΩ, hnot⟩
        have hhit0 : hits lines S = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hSΩ, Nat.pos_of_ne_zero hne⟩)
        have hcd0 : colDist lines S = 0 := by simp [colDist, hhit0]
        rw [hcd0, zero_sub, abs_neg, abs_of_nonneg hU_nonneg, sub_zero]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have htv_lower : ((Ω.card : ℝ) - (Supp.card : ℝ)) * U ≤ tvDist lines := by
    have hsdiff : ((Ω \ Supp).card : ℝ) = (Ω.card : ℝ) - (Supp.card : ℝ) := by
      have hnat : (Ω \ Supp).card = Ω.card - Supp.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ Ω)]
      have hle : Supp.card ≤ Ω.card := Finset.card_le_card (Finset.filter_subset _ Ω)
      rw [hnat, Nat.cast_sub hle]
    rw [hsdiff] at hL1
    unfold tvDist
    linarith
  have hstep : (1 - ε) * (Nat.choose (n * m) n : ℝ) ≤ (Supp.card : ℝ) := by
    have h1 : ((Nat.choose (n * m) n : ℝ) - (Supp.card : ℝ)) * (1 / (Nat.choose (n * m) n : ℝ)) ≤ ε := by
      have hΩ : (Ω.card : ℝ) = (Nat.choose (n * m) n : ℝ) := by
        exact_mod_cast card_nSubsets n m
      rw [← hΩ]
      dsimp only [U, unifProb] at htv_lower
      rw [← hΩ] at htv_lower
      exact le_trans htv_lower htv
    have h2 : ((Nat.choose (n * m) n : ℝ) - (Supp.card : ℝ)) ≤ ε * (Nat.choose (n * m) n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h1 hC_pos.le
      have hsimp : ((Nat.choose (n * m) n : ℝ) - (Supp.card : ℝ)) *
          (1 / (Nat.choose (n * m) n : ℝ)) * (Nat.choose (n * m) n : ℝ) =
          (Nat.choose (n * m) n : ℝ) - (Supp.card : ℝ) := by
        field_simp [hC_pos.ne']
      linarith
    linarith
  have hcard_real : (Supp.card : ℝ) ≤
      (m : ℝ) * ((m : ℝ) ^ rowShiftCount lines) * ((n : ℝ) ^ colShiftCount lines) := by
    have hcast : (Supp.card : ℝ) ≤
        ((m * (m ^ rowShiftCount lines * n ^ colShiftCount lines) : ℕ) : ℝ) := by
      exact_mod_cast hSupp_card
    push_cast at hcast
    linarith
  exact le_trans hstep hcard_real

/-! ### Section 5: a Poincaré inequality for swaps on `k`-subsets -/

section SwapPoincare

variable {α : Type*} [DecidableEq α]

/-- Mean of `f` over a finite family of finsets. -/
noncomputable def avgOn (Ω : Finset (Finset α)) (f : Finset α → ℝ) : ℝ :=
  (∑ S ∈ Ω, f S) / Ω.card

/-- Unnormalized variance of `f` over a finite family of finsets. -/
noncomputable def varOn (Ω : Finset (Finset α)) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ Ω, (f S - avgOn Ω f) ^ 2

/-- Swap energy: replace one element `x` of `S` by one element `y` of `U` outside `S`. -/
noncomputable def swapEnergy (U : Finset α) (k : ℕ) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ U.powersetCard k, ∑ x ∈ S, ∑ y ∈ U \ S, (f S - f (insert y (S.erase x))) ^ 2

lemma swapEnergy_nonneg (U : Finset α) (k : ℕ) (f : Finset α → ℝ) : 0 ≤ swapEnergy U k f := by
  unfold swapEnergy
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_sq_sub_eq (Ω : Finset (Finset α)) (f : Finset α → ℝ) (c : ℝ) :
    ∑ S ∈ Ω, (f S - c) ^ 2 = varOn Ω f + Ω.card * (avgOn Ω f - c) ^ 2 := by
  unfold varOn
  set μ := avgOn Ω f
  by_cases h : Ω.card = 0
  · rw [Finset.card_eq_zero.mp h]; simp
  have hμ : ∑ S ∈ Ω, f S = Ω.card * μ := by
    simp only [μ, avgOn]
    field_simp
  have h1 : ∀ S ∈ Ω, (f S - c) ^ 2 = (f S - μ) ^ 2 + 2 * (μ - c) * (f S - μ) + (μ - c) ^ 2 :=
    fun S _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, hμ, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_const, nsmul_eq_mul]
  ring

lemma varOn_le_sum_sq (Ω : Finset (Finset α)) (f : Finset α → ℝ) (c : ℝ) :
    varOn Ω f ≤ ∑ S ∈ Ω, (f S - c) ^ 2 := by
  rw [sum_sq_sub_eq Ω f c]
  have : 0 ≤ (Ω.card : ℝ) * (avgOn Ω f - c) ^ 2 := by positivity
  linarith

lemma varOn_singleton (S : Finset α) (f : Finset α → ℝ) : varOn {S} f = 0 := by
  unfold varOn avgOn
  simp

/-- Double counting: pairs `(S', y)` with `S'` a `k`-subset of `U` and `y ∈ U \ S'` correspond
`(k + 1)`-to-one to `(k + 1)`-subsets. -/
lemma sum_insert_pairs (U : Finset α) (k : ℕ) (g : Finset α → ℝ) :
    ∑ S ∈ U.powersetCard k, ∑ y ∈ U \ S, g (insert y S) =
      (k + 1 : ℝ) * ∑ T ∈ U.powersetCard (k + 1), g T := by
  have hR : (k + 1 : ℝ) * ∑ T ∈ U.powersetCard (k + 1), g T =
      ∑ T ∈ U.powersetCard (k + 1), ∑ y ∈ T, g T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
    push_cast; ring
  rw [hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, y⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
    obtain ⟨⟨hSU, hSk⟩, hyU, hyS⟩ := hp
    refine ⟨⟨Finset.insert_subset hyU hSU, ?_⟩, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hyS, hSk]
  · rintro ⟨T, y⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
    obtain ⟨⟨hTU, hTk⟩, hyT⟩ := hp
    refine ⟨⟨(Finset.erase_subset _ _).trans hTU, ?_⟩, hTU hyT, Finset.notMem_erase _ _⟩
    rw [Finset.card_erase_of_mem hyT, hTk]; rfl
  · rintro ⟨S, y⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
    simp [Finset.erase_insert hp.2.2]
  · rintro ⟨T, y⟩ hp
    simp only [Finset.mem_sigma] at hp
    simp [Finset.insert_erase hp.2]
  · rintro ⟨S, y⟩ _
    rfl

lemma card_pairs (U : Finset α) (k : ℕ) :
    ((U.powersetCard k).card : ℝ) * ((U.card : ℝ) - k) =
      (k + 1 : ℝ) * (U.powersetCard (k + 1)).card := by
  have h := sum_insert_pairs U k (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hSU, hSk⟩ := Finset.mem_powersetCard.mp hS
  rw [Finset.card_sdiff_of_subset hSU, hSk, Nat.cast_sub (by rw [← hSk]; exact Finset.card_le_card hSU)]
  push_cast; ring

lemma varOn_empty (f : Finset α → ℝ) : varOn (∅ : Finset (Finset α)) f = 0 := by
  simp [varOn]

lemma varOn_union_le (Ω₀ Ω₁ : Finset (Finset α)) (h : Disjoint Ω₀ Ω₁) (f : Finset α → ℝ)
    (c : ℝ) :
    varOn (Ω₀ ∪ Ω₁) f ≤ varOn Ω₀ f + Ω₀.card * (avgOn Ω₀ f - c) ^ 2 +
      (varOn Ω₁ f + Ω₁.card * (avgOn Ω₁ f - c) ^ 2) := by
  calc varOn (Ω₀ ∪ Ω₁) f ≤ ∑ S ∈ Ω₀ ∪ Ω₁, (f S - c) ^ 2 := varOn_le_sum_sq _ _ _
    _ = _ := by rw [Finset.sum_union h, sum_sq_sub_eq, sum_sq_sub_eq]

lemma insert_injOn {a : α} (F : Finset (Finset α)) (hF : ∀ S ∈ F, a ∉ S) :
    Set.InjOn (insert a) (F : Set (Finset α)) := by
  intro S hS T hT hST
  have h1 := Finset.erase_insert (hF S hS)
  have h2 := Finset.erase_insert (hF T hT)
  rw [← h1, ← h2]
  exact congrArg (fun X => Finset.erase X a) hST

lemma sum_image_insert {a : α} (F : Finset (Finset α)) (hF : ∀ S ∈ F, a ∉ S)
    (g : Finset α → ℝ) :
    ∑ S ∈ F.image (insert a), g S = ∑ S ∈ F, g (insert a S) :=
  Finset.sum_image (insert_injOn F hF)

lemma avgOn_image_insert {a : α} (F : Finset (Finset α)) (hF : ∀ S ∈ F, a ∉ S)
    (f : Finset α → ℝ) :
    avgOn (F.image (insert a)) f = avgOn F (fun S => f (insert a S)) := by
  unfold avgOn
  rw [sum_image_insert F hF, Finset.card_image_of_injOn (insert_injOn F hF)]

lemma varOn_image_insert {a : α} (F : Finset (Finset α)) (hF : ∀ S ∈ F, a ∉ S)
    (f : Finset α → ℝ) :
    varOn (F.image (insert a)) f = varOn F (fun S => f (insert a S)) := by
  unfold varOn
  rw [avgOn_image_insert F hF, sum_image_insert F hF (fun S => (f S - _) ^ 2)]

lemma notMem_of_mem_powersetCard {a : α} {U : Finset α} (ha : a ∉ U) {k : ℕ} :
    ∀ S ∈ U.powersetCard k, a ∉ S :=
  fun S hS haS => ha ((Finset.mem_powersetCard.mp hS).1 haS)

/-- The cross term of the induction: replace `a` by an element `y` of `U`. -/
noncomputable def crossEnergy (U : Finset α) (a : α) (k : ℕ) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ U.powersetCard k, ∑ y ∈ U \ S, (f (insert a S) - f (insert y S)) ^ 2

lemma swapEnergy_insert_ge {a : α} {U : Finset α} (ha : a ∉ U) (k : ℕ) (f : Finset α → ℝ) :
    swapEnergy U (k + 1) f + swapEnergy U k (fun S => f (insert a S)) + crossEnergy U a k f ≤
      swapEnergy (insert a U) (k + 1) f := by
  have hdisj : Disjoint (U.powersetCard (k + 1)) ((U.powersetCard k).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hS'
    exact ha ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self a T))
  unfold swapEnergy
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj,
    sum_image_insert _ (notMem_of_mem_powersetCard ha)]
  rw [add_assoc]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun x _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    exact Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) le_rfl
  · unfold crossEnergy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := notMem_of_mem_powersetCard ha S hS
    have hsd : insert a U \ insert a S = U \ S := by
      ext y
      by_cases hy : y = a
      · subst hy; simp [ha]
      · simp [hy]
    rw [hsd, Finset.sum_insert haS, Finset.erase_insert haS, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
    have hxa : a ≠ x := fun h => haS (h ▸ hx)
    rw [Finset.erase_insert_of_ne hxa, Finset.insert_comm]

/-- The between-blocks term is controlled by the cross term (Cauchy-Schwarz over the pairs). -/
lemma between_le_cross {a : α} {U : Finset α} (k : ℕ) (hk : k < U.card) (f : Finset α → ℝ) :
    ((U.powersetCard k).card : ℝ) *
        (avgOn (U.powersetCard k) (fun S => f (insert a S)) -
          avgOn (U.powersetCard (k + 1)) f) ^ 2 ≤ crossEnergy U a k f := by
  set A := U.powersetCard k
  set B := U.powersetCard (k + 1)
  set M : ℝ := (U.card : ℝ) - k with hM
  have hM1 : 1 ≤ M := by
    have : ((k : ℕ) : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hk
    linarith
  have hcard := card_pairs U k
  rcases Nat.eq_zero_or_pos A.card with hA | hA
  · simp [A, hA]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAr : (0 : ℝ) < A.card := by exact_mod_cast hA
  have hBr : (0 : ℝ) < B.card := by
    have : (0 : ℝ) < (k + 1 : ℝ) * B.card := by rw [← hcard]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  set μ₁ := avgOn A (fun S => f (insert a S))
  set μ₀ := avgOn B f
  have hs1 : ∑ S ∈ A, f (insert a S) = A.card * μ₁ := by
    simp only [μ₁, avgOn]; field_simp
  have hs0 : ∑ S ∈ B, f S = B.card * μ₀ := by
    simp only [μ₀, avgOn]; field_simp
  have hins : ∀ S ∈ A, ((U \ S).card : ℝ) = M := by
    intro S hS
    obtain ⟨hSU, hSk⟩ := Finset.mem_powersetCard.mp hS
    rw [Finset.card_sdiff_of_subset hSU, hSk,
      Nat.cast_sub (by rw [← hSk]; exact Finset.card_le_card hSU)]
  -- the sum of the differences over all pairs
  have hsum : ∑ S ∈ A, ∑ y ∈ U \ S, (f (insert a S) - f (insert y S)) =
      A.card * M * (μ₁ - μ₀) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [sum_insert_pairs U k f]
    rw [Finset.sum_congr rfl fun S hS => by rw [hins S hS], ← Finset.mul_sum, hs1,
      show ∑ T ∈ Finset.powersetCard (k + 1) U, f T = B.card * μ₀ from hs0]
    have : (k + 1 : ℝ) * B.card = A.card * M := by rw [← hcard]
    linear_combination (-μ₀) * this
  have hcs := sq_sum_le_card_mul_sum_sq (s := A.sigma fun S => U \ S)
    (f := fun p => f (insert a p.1) - f (insert p.2 p.1))
  have hsig : ((A.sigma fun S => U \ S).card : ℝ) = A.card * M := by
    rw [Finset.card_sigma, Nat.cast_sum, Finset.sum_congr rfl hins, Finset.sum_const,
      nsmul_eq_mul]
  rw [Finset.sum_sigma, Finset.sum_sigma, hsum, hsig] at hcs
  -- hcs : (A M (μ₁-μ₀))^2 ≤ A M * cross
  have hAM : (0 : ℝ) < A.card * M := by positivity
  have key : (A.card : ℝ) * M * (μ₁ - μ₀) ^ 2 ≤ crossEnergy U a k f := by
    have h2 : (A.card * M) * ((A.card * M) * (μ₁ - μ₀) ^ 2) ≤
        (A.card * M) * crossEnergy U a k f := by
      unfold crossEnergy; nlinarith [hcs]
    exact le_of_mul_le_mul_left h2 hAM
  have : (A.card : ℝ) * (μ₁ - μ₀) ^ 2 ≤ A.card * M * (μ₁ - μ₀) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hAr.le (sq_nonneg (μ₁ - μ₀))) (sub_nonneg.mpr hM1)]
  linarith

/-- Poincaré inequality for swaps on `k`-subsets of `U`, with constant one. -/
lemma varOn_le_swapEnergy (U : Finset α) :
    ∀ (k : ℕ) (f : Finset α → ℝ), varOn (U.powersetCard k) f ≤ swapEnergy U k f := by
  induction U using Finset.induction_on with
  | empty =>
    intro k f
    rcases k with _ | k
    · simp only [Finset.powersetCard_zero, varOn_singleton]
      exact swapEnergy_nonneg _ _ _
    · rw [Finset.powersetCard_eq_empty.mpr (by simp), varOn_empty]
      exact swapEnergy_nonneg _ _ _
  | @insert a U ha ih =>
    intro k f
    rcases k with _ | k
    · simp only [Finset.powersetCard_zero, varOn_singleton]
      exact swapEnergy_nonneg _ _ _
    have hdisj : Disjoint (U.powersetCard (k + 1)) ((U.powersetCard k).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS hS'
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hS'
      exact ha ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self a T))
    have hF := notMem_of_mem_powersetCard (k := k) ha
    have hE := swapEnergy_insert_ge ha k f
    have h0 := ih (k + 1) f
    have h1 := ih k (fun S => f (insert a S))
    have hC : 0 ≤ crossEnergy U a k f :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hD0 := swapEnergy_nonneg U (k + 1) f
    rw [Finset.powersetCard_succ_insert ha]
    by_cases hk : k < U.card
    · have hu := varOn_union_le _ _ hdisj f (avgOn (U.powersetCard (k + 1)) f)
      rw [varOn_image_insert _ hF, avgOn_image_insert _ hF, sub_self] at hu
      have hb := between_le_cross (a := a) k hk f
      rw [Finset.card_image_of_injOn (insert_injOn _ hF)] at hu
      nlinarith
    · have hemp : U.powersetCard (k + 1) = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
      have hu := varOn_union_le _ _ hdisj f
        (avgOn ((U.powersetCard k).image (insert a)) f)
      rw [sub_self, hemp, varOn_empty] at hu
      rw [hemp, varOn_image_insert _ hF] at *
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, zero_add,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hu
      rw [Finset.empty_union, varOn_image_insert _ hF]
      linarith

end SwapPoincare

/-! ### Section 6: averaging over a group of permutations, and transport costs -/

section Averaging

variable {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)

/-- Squared norm of a function on the `k`-subsets of `α`. -/
noncomputable def sqN (g : Finset α → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset α).powersetCard k, g S ^ 2

/-- Transport cost of a permutation for `g`: squared norm of `g - g ∘ π`. -/
noncomputable def cost (g : Finset α → ℝ) (π : Equiv.Perm α) : ℝ :=
  sqN k (fun S => g S - g (S.image π))

lemma sqN_nonneg (g : Finset α → ℝ) : 0 ≤ sqN k g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_image_perm (π : Equiv.Perm α) (F : Finset α → ℝ) :
    ∑ S ∈ (Finset.univ : Finset α).powersetCard k, F (S.image π) =
      ∑ S ∈ (Finset.univ : Finset α).powersetCard k, F S := by
  refine Finset.sum_nbij' (fun S => S.image π) (fun S => S.image π.symm) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ π.injective, hS.2]⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ π.symm.injective, hS.2]⟩
  · intro S _
    simp [Finset.image_image]
  · intro S _
    simp [Finset.image_image]
  · intro S _
    rfl

lemma sqN_comp (π : Equiv.Perm α) (g : Finset α → ℝ) :
    sqN k (fun S => g (S.image π)) = sqN k g :=
  sum_image_perm k π (fun S => g S ^ 2)

lemma sqN_add_le (a b : Finset α → ℝ) :
    sqN k (fun S => a S + b S) ≤ 2 * sqN k a + 2 * sqN k b := by
  unfold sqN
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun S _ => by nlinarith [sq_nonneg (a S - b S)]

lemma sqN_add3_le (a b c : Finset α → ℝ) :
    sqN k (fun S => a S + b S + c S) ≤ 3 * sqN k a + 3 * sqN k b + 3 * sqN k c := by
  unfold sqN
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun S _ => by
    nlinarith [sq_nonneg (a S - b S), sq_nonneg (a S - c S), sq_nonneg (b S - c S)]

lemma image_trans (S : Finset α) (σ τ : Equiv.Perm α) :
    S.image (σ.trans τ) = (S.image σ).image τ := by
  rw [Finset.image_image, Equiv.coe_trans]

lemma cost_trans (g : Finset α → ℝ) (σ τ : Equiv.Perm α) :
    cost k g (σ.trans τ) ≤ 2 * cost k g σ + 2 * cost k g τ := by
  unfold cost
  have h := sqN_add_le k (fun S => g S - g (S.image σ))
    (fun S => g (S.image σ) - g ((S.image σ).image τ))
  have h2 : sqN k (fun S => g (S.image σ) - g ((S.image σ).image τ)) =
      sqN k (fun S => g S - g (S.image τ)) :=
    sqN_comp k σ (fun S => g S - g (S.image τ))
  rw [h2] at h
  simp only [image_trans]
  convert h using 3
  ring

lemma cost_mul (g : Finset α → ℝ) (σ τ : Equiv.Perm α) :
    cost k g (σ * τ) ≤ 2 * cost k g σ + 2 * cost k g τ := by
  rw [Equiv.Perm.mul_def]
  linarith [cost_trans k g τ σ]

lemma cost_one (g : Finset α → ℝ) : cost k g 1 = 0 := by
  unfold cost sqN
  simp

lemma cost_nonneg (g : Finset α → ℝ) (π : Equiv.Perm α) : 0 ≤ cost k g π :=
  sqN_nonneg k _

variable {ι : Type*} [Fintype ι] [AddGroup ι]

/-- Average of `g` over the images of a set under a uniformly random group element. -/
noncomputable def avgP (φ : ι → Equiv.Perm α) (g : Finset α → ℝ) : Finset α → ℝ :=
  fun S => (∑ u, g (S.image (φ u))) / Fintype.card ι

lemma avgP_image (φ : ι → Equiv.Perm α) (hφ : ∀ u v, φ (u + v) = (φ u).trans (φ v))
    (g : Finset α → ℝ) (S : Finset α) (u₀ : ι) :
    avgP φ g (S.image (φ u₀)) = avgP φ g S := by
  unfold avgP
  congr 1
  simp only [← image_trans, ← hφ]
  exact Fintype.sum_equiv (Equiv.addLeft u₀) _ _ (fun _ => rfl)

lemma sqN_avgP_pythag (φ : ι → Equiv.Perm α) (hφ : ∀ u v, φ (u + v) = (φ u).trans (φ v))
    (g : Finset α → ℝ) :
    sqN k g = sqN k (avgP φ g) + sqN k (fun S => g S - avgP φ g S) := by
  set P := avgP φ g
  have hcard : (0 : ℝ) < Fintype.card ι := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast this
  have hcross : ∑ S ∈ (Finset.univ : Finset α).powersetCard k, P S * g S =
      ∑ S ∈ (Finset.univ : Finset α).powersetCard k, P S ^ 2 := by
    have h1 : ∀ S, P S ^ 2 = (∑ u, P (S.image (φ u)) * g (S.image (φ u))) / Fintype.card ι := by
      intro S
      have : ∀ u, P (S.image (φ u)) = P S := fun u => avgP_image φ hφ g S u
      simp only [this, ← Finset.mul_sum]
      simp only [P, avgP]
      ring
    simp only [h1]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [sum_image_perm k _ (fun S => P S * g S)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  unfold sqN
  rw [← Finset.sum_add_distrib]
  have : ∑ S ∈ (Finset.univ : Finset α).powersetCard k, g S ^ 2 =
      ∑ S ∈ (Finset.univ : Finset α).powersetCard k,
        (P S ^ 2 + (g S - P S) ^ 2 + 2 * (P S * g S - P S ^ 2)) :=
    Finset.sum_congr rfl fun S _ => by ring
  rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hcross]
  ring

lemma cost_le_avgP (φ : ι → Equiv.Perm α) (hφ : ∀ u v, φ (u + v) = (φ u).trans (φ v))
    (g : Finset α → ℝ) (u₀ : ι) :
    cost k g (φ u₀) ≤ 4 * sqN k (fun S => g S - avgP φ g S) := by
  set P := avgP φ g
  unfold cost
  have h := sqN_add_le k (fun S => g S - P S) (fun S => -(g (S.image (φ u₀)) - P (S.image (φ u₀))))
  have h2 : sqN k (fun S => -(g (S.image (φ u₀)) - P (S.image (φ u₀)))) =
      sqN k (fun S => g S - P S) := by
    rw [← sqN_comp k (φ u₀) (fun S => g S - P S)]
    unfold sqN
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h2] at h
  have h3 : (fun S => g S - g (S.image (φ u₀))) =
      fun S => (g S - P S) + -(g (S.image (φ u₀)) - P (S.image (φ u₀))) := by
    funext S
    have e : P (S.image (φ u₀)) = P S := avgP_image φ hφ g S u₀
    rw [e]
    ring
  rw [h3]
  linarith

end Averaging

/-! ### Section 7: the swap energy is controlled by transport costs -/

section SwapCost

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma swapEnergy_le_costs (k : ℕ) (g : Finset α → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (τ₁ τ₂ : α → α → Equiv.Perm α)
    (hc : ∀ x y, cost k g (τ₁ x y) ≤ B ∧ cost k g (τ₂ x y) ≤ B)
    (hmap : ∀ S ∈ (Finset.univ : Finset α).powersetCard k, ∀ x ∈ S, ∀ y, y ∉ S →
      S.image (τ₁ x y) = insert y (S.erase x) ∨ S.image (τ₂ x y) = insert y (S.erase x)) :
    swapEnergy (Finset.univ : Finset α) k g ≤ (Fintype.card α : ℝ) ^ 2 * (2 * B) := by
  set G : α → α → Finset α → ℝ := fun x y S =>
    (g S - g (S.image (τ₁ x y))) ^ 2 + (g S - g (S.image (τ₂ x y))) ^ 2
  have hG0 : ∀ x y S, 0 ≤ G x y S := fun _ _ _ => by positivity
  unfold swapEnergy
  calc ∑ S ∈ (Finset.univ : Finset α).powersetCard k, ∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
        (g S - g (insert y (S.erase x))) ^ 2
      ≤ ∑ S ∈ (Finset.univ : Finset α).powersetCard k, ∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
          G x y S := by
        refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun x hx =>
          Finset.sum_le_sum fun y hy => ?_
        have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
        rcases hmap S hS x hx y hyS with h | h
        · simp only [G, h]
          nlinarith [sq_nonneg (g S - g (S.image (τ₂ x y)))]
        · simp only [G, h]
          nlinarith [sq_nonneg (g S - g (S.image (τ₁ x y)))]
    _ ≤ ∑ S ∈ (Finset.univ : Finset α).powersetCard k, ∑ x, ∑ y, G x y S := by
        refine Finset.sum_le_sum fun S _ => ?_
        refine (Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => hG0 x y S).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun x _ _ => Finset.sum_nonneg fun y _ => hG0 x y S
    _ = ∑ x, ∑ y, ∑ S ∈ (Finset.univ : Finset α).powersetCard k, G x y S := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ _x : α, ∑ _y : α, 2 * B := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have h1 := (hc x y).1
        have h2 := (hc x y).2
        unfold cost sqN at h1 h2
        simp only [G, Finset.sum_add_distrib]
        linarith
    _ = (Fintype.card α : ℝ) ^ 2 * (2 * B) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end SwapCost

/-! ### Section 8: one round is row averaging followed by column averaging -/

section Round

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- All rows shifted at once, row `i` by `(u i).2`. -/
def rowPart (u : Fin n → Grid n m) : Equiv.Perm (Grid n m) :=
  shuffle (fun i : Fin n => (Sum.inl i : Fin n ⊕ Fin m)) u

/-- All columns shifted at once, column `j` by `(v j).1`. -/
def colPart (v : Fin m → Grid n m) : Equiv.Perm (Grid n m) :=
  shuffle (fun j : Fin m => (Sum.inr j : Fin n ⊕ Fin m)) v

lemma foldl_row_apply (u : Fin n → Grid n m) (l : List (Fin n)) :
    l.Nodup → ∀ p : Grid n m,
      (l.foldl (fun π i => π.trans (shift (Sum.inl i) (u i))) (Equiv.refl _)) p =
        (p.1, if p.1 ∈ l then p.2 + (u p.1).2 else p.2) := by
  induction l with
  | nil => intro _ p; simp
  | cons a t ih =>
    intro hl p
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, foldl_trans, Equiv.trans_apply, ih hl.2, Equiv.trans_apply,
      Equiv.refl_apply, shift_inl_apply]
    by_cases hpa : p.1 = a
    · have hpt : p.1 ∉ t := hpa ▸ hl.1
      simp [hpa, hpt, hpa ▸ hpt]
    · simp [hpa]

lemma foldl_col_apply (v : Fin m → Grid n m) (l : List (Fin m)) :
    l.Nodup → ∀ p : Grid n m,
      (l.foldl (fun π j => π.trans (shift (Sum.inr j) (v j))) (Equiv.refl _)) p =
        (if p.2 ∈ l then p.1 + (v p.2).1 else p.1, p.2) := by
  induction l with
  | nil => intro _ p; simp
  | cons a t ih =>
    intro hl p
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, foldl_trans, Equiv.trans_apply, ih hl.2, Equiv.trans_apply,
      Equiv.refl_apply, shift_inr_apply]
    by_cases hpa : p.2 = a
    · have hpt : p.2 ∉ t := hpa ▸ hl.1
      simp [hpa, hpt, hpa ▸ hpt]
    · simp [hpa]

lemma rowPart_apply (u : Fin n → Grid n m) (p : Grid n m) :
    rowPart u p = (p.1, p.2 + (u p.1).2) := by
  unfold rowPart shuffle
  rw [foldl_row_apply u _ (List.nodup_finRange n)]
  simp

lemma colPart_apply (v : Fin m → Grid n m) (p : Grid n m) :
    colPart v p = (p.1 + (v p.2).1, p.2) := by
  unfold colPart shuffle
  rw [foldl_col_apply v _ (List.nodup_finRange m)]
  simp

lemma rowPart_add (u v : Fin n → Grid n m) :
    rowPart (u + v) = (rowPart u).trans (rowPart v) := by
  ext p
  · simp [rowPart_apply]
  · simp [rowPart_apply, add_assoc]

lemma colPart_add (u v : Fin m → Grid n m) :
    colPart (u + v) = (colPart u).trans (colPart v) := by
  ext p
  · simp [colPart_apply, add_assoc]
  · simp [colPart_apply]

lemma rowShift_eq_rowPart (i : Fin n) (d : Fin m) :
    rowShift i d = rowPart (fun r => if r = i then ((0 : Fin n), d) else 0) := by
  ext p
  · simp [rowShift_apply, rowPart_apply]
  · simp only [rowShift_apply, rowPart_apply]
    split_ifs <;> simp

lemma colShift_eq_colPart (j : Fin m) (d : Fin n) :
    colShift j d = colPart (fun c => if c = j then (d, (0 : Fin m)) else 0) := by
  ext p
  · simp only [colShift_apply, colPart_apply]
    split_ifs <;> simp
  · simp [colShift_apply, colPart_apply]

lemma shuffle_iter_one (hpos : 0 < n + m) (s : Fin (1 * (n + m)) → Grid n m) :
    shuffle (iterRoundLines n m 1 hpos) s =
      (rowPart (fun i => s (Fin.cast (one_mul (n + m)).symm (Fin.castAdd m i)))).trans
        (colPart (fun j => s (Fin.cast (one_mul (n + m)).symm (Fin.natAdd n j)))) := by
  have h1 : 1 * (n + m) = n + m := one_mul (n + m)
  have hcast : ∀ (a b : ℕ) (hab : a = b) (l : Fin b → Fin n ⊕ Fin m) (sd : Fin b → Grid n m),
      shuffle (fun k : Fin a => l (Fin.cast hab k)) (fun k : Fin a => sd (Fin.cast hab k)) =
        shuffle l sd := by
    rintro a _ rfl l sd; rfl
  have hL : iterRoundLines n m 1 hpos = fun k => roundLines n m (Fin.cast h1 k) := by
    funext k
    simp only [iterRoundLines, Fin.cast]
    congr 1
    ext
    exact Nat.mod_eq_of_lt (by simpa using k.isLt)
  have h2 := hcast _ _ h1 (roundLines n m) (fun k => s (Fin.cast h1.symm k))
  have h3 : (fun k : Fin (1 * (n + m)) => s (Fin.cast h1.symm (Fin.cast h1 k))) = s := by
    funext k; simp
  rw [h3, ← hL] at h2
  rw [h2, shuffle_append]
  have hr : (fun i : Fin n => roundLines n m (Fin.castAdd m i)) = fun i => Sum.inl i :=
    funext fun i => roundLines_castAdd i
  have hc : (fun j : Fin m => roundLines n m (Fin.natAdd n j)) = fun j => Sum.inr j :=
    funext fun j => roundLines_natAdd j
  rw [hr, hc]
  rfl

lemma roundKernel_sum_eq (k : ℕ) (hpos : 0 < n + m) {S : Finset (Grid n m)}
    (hS : S ∈ nSubsets n m) (g : Finset (Grid n m) → ℝ) :
    ∑ T ∈ nSubsets n m, roundKernel n m k hpos S T * g T =
      (∑ s : Fin (k * (n + m)) → Grid n m,
        g (S.image (shuffle (iterRoundLines n m k hpos) s))) /
        ((n * m : ℝ) ^ (k * (n + m))) := by
  classical
  have hcardS : S.card = n := (mem_nSubsets_iff S).mp hS
  unfold roundKernel
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have h1 : ∀ T, ((Finset.univ.filter (fun s : Fin (k * (n + m)) → Grid n m =>
      S.image (shuffle (iterRoundLines n m k hpos) s) = T)).card : ℝ) * g T =
      ∑ s : Fin (k * (n + m)) → Grid n m,
        if S.image (shuffle (iterRoundLines n m k hpos) s) = T then g T else 0 := by
    intro T
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hmem : S.image (shuffle (iterRoundLines n m k hpos) s) ∈ nSubsets n m := by
    rw [mem_nSubsets_iff, Finset.card_image_of_injective _ (shuffle _ s).injective, hcardS]
  rw [Finset.sum_ite_eq (nSubsets n m), if_pos hmem]

lemma card_fun_grid (k : ℕ) : (Fintype.card (Fin k → Grid n m) : ℝ) = (n * m : ℝ) ^ k := by
  simp [Fintype.card_fun, Fintype.card_prod]

lemma roundKernel_one_sum_eq (hpos : 0 < n + m) {S : Finset (Grid n m)}
    (hS : S ∈ nSubsets n m) (g : Finset (Grid n m) → ℝ) :
    ∑ T ∈ nSubsets n m, roundKernel n m 1 hpos S T * g T =
      avgP rowPart (avgP colPart g) S := by
  rw [roundKernel_sum_eq 1 hpos hS g]
  have h1 : 1 * (n + m) = n + m := one_mul (n + m)
  let e : (Fin (1 * (n + m)) → Grid n m) ≃ (Fin n → Grid n m) × (Fin m → Grid n m) :=
    { toFun := fun s => (fun i => s (Fin.cast h1.symm (Fin.castAdd m i)),
        fun j => s (Fin.cast h1.symm (Fin.natAdd n j)))
      invFun := fun p k => Fin.addCases p.1 p.2 (Fin.cast h1 k)
      left_inv := by
        intro s
        funext k
        have key : ∀ k' : Fin (n + m), Fin.addCases
            (fun i => s (Fin.cast h1.symm (Fin.castAdd m i)))
            (fun j => s (Fin.cast h1.symm (Fin.natAdd n j))) k' = s (Fin.cast h1.symm k') := by
          intro k'
          refine Fin.addCases (fun i => ?_) (fun j => ?_) k'
          · rw [Fin.addCases_left]
          · rw [Fin.addCases_right]
        simp only
        rw [key]
        simp
      right_inv := by
        rintro ⟨u, v⟩
        apply Prod.ext
        · funext i; simp
        · funext j; simp }
  have hsum : ∑ s : Fin (1 * (n + m)) → Grid n m,
      g (S.image (shuffle (iterRoundLines n m 1 hpos) s)) =
      ∑ p : (Fin n → Grid n m) × (Fin m → Grid n m),
        g (S.image ((rowPart p.1).trans (colPart p.2))) :=
    Fintype.sum_equiv e (fun s => g (S.image (shuffle (iterRoundLines n m 1 hpos) s)))
      (fun p => g (S.image ((rowPart p.1).trans (colPart p.2))))
      (fun s => by rw [shuffle_iter_one hpos s]; rfl)
  rw [hsum, Fintype.sum_prod_type]
  unfold avgP
  rw [card_fun_grid, card_fun_grid, h1, pow_add]
  simp only [image_trans, ← Finset.sum_div]
  ring

end Round

/-! ### Section 9: L-shaped 3-cycles are words of four line shifts -/

section ThreeCycles

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- A single row shift or a single column shift. -/
def IsLine (π : Equiv.Perm (Grid n m)) : Prop :=
  (∃ (i : Fin n) (d : Fin m), π = rowShift i d) ∨ (∃ (j : Fin m) (d : Fin n), π = colShift j d)

/-- A product of four line shifts. -/
def IsWord4 (τ : Equiv.Perm (Grid n m)) : Prop :=
  ∃ a b c d : Equiv.Perm (Grid n m), IsLine a ∧ IsLine b ∧ IsLine c ∧ IsLine d ∧
    τ = (a * b) * (c * d)

lemma IsLine.inv {π : Equiv.Perm (Grid n m)} (h : IsLine π) : IsLine π⁻¹ := by
  rcases h with ⟨i, d, rfl⟩ | ⟨j, d, rfl⟩
  · exact Or.inl ⟨i, -d, rowShift_inv i d⟩
  · exact Or.inr ⟨j, -d, colShift_inv j d⟩

lemma IsWord4.inv {τ : Equiv.Perm (Grid n m)} (h : IsWord4 τ) : IsWord4 τ⁻¹ := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := h
  refine ⟨d⁻¹, c⁻¹, b⁻¹, a⁻¹, hd.inv, hc.inv, hb.inv, ha.inv, ?_⟩
  simp only [mul_inv_rev, mul_assoc]

lemma isWord4_commutator (r : Fin n) (c : Fin m) {dr : Fin n} {dc : Fin m}
    (hdr : dr ≠ 0) (hdc : dc ≠ 0) :
    IsWord4 (threeCycle (r, c) (r, c + dc) (r + dr, c)) := by
  rw [← commutator_eq_threeCycle r c hdr hdc]
  refine ⟨rowShift r dc, colShift c dr, (rowShift r dc)⁻¹, (colShift c dr)⁻¹,
    Or.inl ⟨r, dc, rfl⟩, Or.inr ⟨c, dr, rfl⟩, IsLine.inv (Or.inl ⟨r, dc, rfl⟩),
    IsLine.inv (Or.inr ⟨c, dr, rfl⟩), ?_⟩
  simp only [mul_assoc]

lemma threeCycle_apply' {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : α) :
    threeCycle a b c z = if z = a then b else if z = b then c else if z = c then a else z := by
  unfold threeCycle
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

lemma mem_image_perm_iff {α : Type*} [DecidableEq α] (S : Finset α) (π : Equiv.Perm α) (z : α) :
    z ∈ S.image π ↔ π.symm z ∈ S := by
  constructor
  · rintro hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    simpa using ha
  · intro h
    exact Finset.mem_image.mpr ⟨π.symm z, h, by simp⟩

lemma image_threeCycle_out {α : Type*} [DecidableEq α] {x y w : α}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) {S : Finset α}
    (hx : x ∈ S) (hy : y ∉ S) (hw : w ∉ S) :
    S.image (threeCycle x y w) = insert y (S.erase x) := by
  ext z
  rw [mem_image_perm_iff]
  have hsymm : (threeCycle x y w).symm = threeCycle x w y := threeCycle_inv hxy hxw hyw
  rw [hsymm, threeCycle_apply' hxw hxy hyw.symm]
  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases h1 : z = x
  · subst h1; simp [hw, hxy]
  by_cases h2 : z = w
  · subst h2; simp [hy, hyw.symm, hw, h1]
  by_cases h3 : z = y
  · subst h3; simp [hx, hxw.symm, hxy.symm, h1, h2]
  simp [h1, h2, h3]

lemma image_threeCycle_in {α : Type*} [DecidableEq α] {x y w : α}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) {S : Finset α}
    (hx : x ∈ S) (hy : y ∉ S) (hw : w ∈ S) :
    S.image (threeCycle x w y) = insert y (S.erase x) := by
  ext z
  rw [mem_image_perm_iff]
  have hsymm : (threeCycle x w y).symm = threeCycle x y w := threeCycle_inv hxw hxy hyw.symm
  rw [hsymm, threeCycle_apply' hxy hxw hyw]
  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases h1 : z = x
  · subst h1; simp [hy, hxy]
  by_cases h2 : z = y
  · subst h2; simp [hw, h1]
  by_cases h3 : z = w
  · subst h3; simp [hx, hyw.symm, hxw.symm, h1, h2, hw]
  simp [h1, h2, h3]

lemma exists_threeCycle_words (hn : 2 ≤ n) (hm : 2 ≤ m) (x y : Grid n m) (hxy : x ≠ y) :
    ∃ w : Grid n m, x ≠ w ∧ y ≠ w ∧ IsWord4 (threeCycle x y w) ∧
      IsWord4 (threeCycle x w y) := by
  obtain ⟨i, j⟩ := x
  obtain ⟨i', j'⟩ := y
  have h1n : (1 : Fin n) ≠ 0 := fin_one_ne_zero hn
  have h1m : (1 : Fin m) ≠ 0 := fin_one_ne_zero hm
  have hi1 : i + 1 ≠ i := fun h => h1n (by simpa using h)
  have hj1 : j + 1 ≠ j := fun h => h1m (by simpa using h)
  by_cases hi : i = i'
  · subst hi
    have hj : j ≠ j' := fun h => hxy (by rw [h])
    refine ⟨(i + 1, j), fun h => hi1 (congrArg Prod.fst h).symm,
      fun h => hi1 (congrArg Prod.fst h).symm, ?_, ?_⟩
    · have h := isWord4_commutator i j h1n (sub_ne_zero.mpr hj.symm)
      rwa [add_sub_cancel] at h
    · have hw4 := (isWord4_commutator i j h1n (sub_ne_zero.mpr hj.symm)).inv
      rw [add_sub_cancel] at hw4
      have hxw : ((i, j) : Grid n m) ≠ (i + 1, j) := fun h => hi1 (congrArg Prod.fst h).symm
      have hyw : ((i, j') : Grid n m) ≠ (i + 1, j) := fun h => hi1 (congrArg Prod.fst h).symm
      rwa [threeCycle_inv hxy hxw hyw] at hw4
  · by_cases hj : j = j'
    · subst hj
      have hxw : ((i, j) : Grid n m) ≠ (i, j + 1) := fun h => hj1 (congrArg Prod.snd h).symm
      have hyw : ((i', j) : Grid n m) ≠ (i, j + 1) := fun h => hj1 (congrArg Prod.snd h).symm
      have h := isWord4_commutator i j (sub_ne_zero.mpr (Ne.symm hi)) h1m
      rw [add_sub_cancel] at h
      refine ⟨(i, j + 1), hxw, hyw, ?_, h⟩
      have h' := h.inv
      rwa [threeCycle_inv hxw hxy hyw.symm] at h'
    · have hxw : ((i, j) : Grid n m) ≠ (i, j') := fun h => hj (congrArg Prod.snd h)
      have hyw : ((i', j') : Grid n m) ≠ (i, j') := fun h => hi (congrArg Prod.fst h).symm
      have h := isWord4_commutator i j' (sub_ne_zero.mpr (Ne.symm hi)) (sub_ne_zero.mpr hj)
      simp only [add_sub_cancel] at h
      rw [← threeCycle_cycle hxw.symm hyw.symm hxy] at h
      refine ⟨(i, j'), hxw, hyw, h, ?_⟩
      have h' := h.inv
      rwa [threeCycle_inv hxy hxw hyw] at h'

end ThreeCycles

/-! ### Section 10: contraction of one round on mean-zero functions -/

section Contraction

variable {n m : ℕ} [NeZero n] [NeZero m]

lemma card_grid : (Fintype.card (Grid n m) : ℝ) = n * m := by
  simp [Fintype.card_prod]

lemma cost_rowPart_le (g : Finset (Grid n m) → ℝ) (u₀ : Fin n → Grid n m) :
    cost n g (rowPart u₀) ≤ 6 * sqN n (fun S => g S - avgP colPart g S) +
      12 * sqN n (fun S => avgP colPart g S - avgP rowPart (avgP colPart g) S) := by
  have hc := cost_le_avgP (ι := Fin n → Grid n m) n rowPart (fun u v => rowPart_add u v)
    (avgP colPart g) u₀
  have h3 := sqN_add3_le n (fun S => g S - avgP colPart g S)
    (fun S => avgP colPart g S - avgP colPart g (S.image (rowPart u₀)))
    (fun S => avgP colPart g (S.image (rowPart u₀)) - g (S.image (rowPart u₀)))
  have hcomp : sqN n (fun S => avgP colPart g (S.image (rowPart u₀)) - g (S.image (rowPart u₀))) =
      sqN n (fun S => g S - avgP colPart g S) := by
    rw [sqN_comp n (rowPart u₀) (fun S => avgP colPart g S - g S)]
    unfold sqN
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [hcomp] at h3
  unfold cost at hc ⊢
  have heq : (fun S => g S - g (S.image (rowPart u₀))) =
      fun S => g S - avgP colPart g S +
        (avgP colPart g S - avgP colPart g (S.image (rowPart u₀))) +
        (avgP colPart g (S.image (rowPart u₀)) - g (S.image (rowPart u₀))) := by
    funext S; ring
  rw [heq]
  linarith

lemma cost_colPart_le (g : Finset (Grid n m) → ℝ) (v₀ : Fin m → Grid n m) :
    cost n g (colPart v₀) ≤ 4 * sqN n (fun S => g S - avgP colPart g S) :=
  cost_le_avgP (ι := Fin m → Grid n m) n colPart (fun u v => colPart_add u v) g v₀

lemma round_contraction (hn : 2 ≤ n) (hm : 2 ≤ m) (g : Finset (Grid n m) → ℝ)
    (hg : ∑ S ∈ nSubsets n m, g S = 0) :
    sqN n (avgP rowPart (avgP colPart g)) ≤
      (1 - 1 / (384 * ((n : ℝ) * m) ^ 2)) * sqN n g := by
  have pyC := sqN_avgP_pythag (ι := Fin m → Grid n m) n colPart (fun u v => colPart_add u v) g
  set h := avgP colPart g with hh
  have pyR := sqN_avgP_pythag (ι := Fin n → Grid n m) n rowPart (fun u v => rowPart_add u v) h
  set E₁ := sqN n (fun S => g S - h S)
  set E₂ := sqN n (fun S => h S - avgP rowPart h S)
  have hE₁ : 0 ≤ E₁ := sqN_nonneg n _
  have hE₂ : 0 ≤ E₂ := sqN_nonneg n _
  -- cost of one line shift
  have hline : ∀ π : Equiv.Perm (Grid n m), IsLine π → cost n g π ≤ 12 * (E₁ + E₂) := by
    rintro π (⟨i, d, rfl⟩ | ⟨j, d, rfl⟩)
    · rw [rowShift_eq_rowPart]
      have := cost_rowPart_le g (fun r => if r = i then ((0 : Fin n), d) else 0)
      linarith
    · rw [colShift_eq_colPart]
      have := cost_colPart_le g (fun c => if c = j then (d, (0 : Fin m)) else 0)
      linarith
  have hword : ∀ τ : Equiv.Perm (Grid n m), IsWord4 τ → cost n g τ ≤ 192 * (E₁ + E₂) := by
    rintro τ ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    have h1 := cost_mul n g (a * b) (c * d)
    have h2 := cost_mul n g a b
    have h3 := cost_mul n g c d
    linarith [hline a ha, hline b hb, hline c hc, hline d hd]
  -- choose the 3-cycles
  have hex : ∀ x y : Grid n m, ∃ w : Grid n m, x ≠ y → (x ≠ w ∧ y ≠ w ∧
      IsWord4 (threeCycle x y w) ∧ IsWord4 (threeCycle x w y)) := by
    intro x y
    by_cases hxy : x = y
    · exact ⟨x, fun h => absurd hxy h⟩
    · obtain ⟨w, hw⟩ := exists_threeCycle_words hn hm x y hxy
      exact ⟨w, fun _ => hw⟩
  choose W hW using hex
  classical
  let τ₁ : Grid n m → Grid n m → Equiv.Perm (Grid n m) := fun x y =>
    if x = y then 1 else threeCycle x y (W x y)
  let τ₂ : Grid n m → Grid n m → Equiv.Perm (Grid n m) := fun x y =>
    if x = y then 1 else threeCycle x (W x y) y
  have hB0 : 0 ≤ 192 * (E₁ + E₂) := by positivity
  have hcost : ∀ x y, cost n g (τ₁ x y) ≤ 192 * (E₁ + E₂) ∧
      cost n g (τ₂ x y) ≤ 192 * (E₁ + E₂) := by
    intro x y
    by_cases hxy : x = y
    · simp only [τ₁, τ₂, hxy, if_true, cost_one]
      exact ⟨hB0, hB0⟩
    · simp only [τ₁, τ₂, hxy, if_false]
      exact ⟨hword _ (hW x y hxy).2.2.1, hword _ (hW x y hxy).2.2.2⟩
  have hmap : ∀ S ∈ (Finset.univ : Finset (Grid n m)).powersetCard n, ∀ x ∈ S, ∀ y, y ∉ S →
      S.image (τ₁ x y) = insert y (S.erase x) ∨ S.image (τ₂ x y) = insert y (S.erase x) := by
    intro S _ x hx y hy
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    obtain ⟨hxw, hyw, -, -⟩ := hW x y hxy
    simp only [τ₁, τ₂, hxy, if_false]
    by_cases hw : W x y ∈ S
    · exact Or.inr (image_threeCycle_in hxy hxw hyw hx hy hw)
    · exact Or.inl (image_threeCycle_out hxy hxw hyw hx hy hw)
  have hsw := swapEnergy_le_costs n g _ hB0 τ₁ τ₂ hcost hmap
  have hpoinc := varOn_le_swapEnergy (Finset.univ : Finset (Grid n m)) n g
  have hvar : varOn ((Finset.univ : Finset (Grid n m)).powersetCard n) g = sqN n g := by
    unfold varOn avgOn sqN
    have : ∑ S ∈ (Finset.univ : Finset (Grid n m)).powersetCard n, g S = 0 := hg
    rw [this, zero_div]
    simp
  rw [hvar] at hpoinc
  rw [card_grid] at hsw
  -- sqN g ≤ 384 (nm)^2 (E₁ + E₂)
  have hnm : (0 : ℝ) < (n : ℝ) * m := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hK : (384 : ℝ) * ((n : ℝ) * m) ^ 2 > 0 := by positivity
  have hkey : sqN n g ≤ 384 * ((n : ℝ) * m) ^ 2 * (E₁ + E₂) := by nlinarith
  have hdiv : sqN n g / (384 * ((n : ℝ) * m) ^ 2) ≤ E₁ + E₂ := by
    rw [div_le_iff₀ hK]; linarith
  have : sqN n (avgP rowPart h) = sqN n g - E₁ - E₂ := by linarith
  rw [this]
  have : (1 - 1 / (384 * ((n : ℝ) * m) ^ 2)) * sqN n g =
      sqN n g - sqN n g / (384 * ((n : ℝ) * m) ^ 2) := by ring
  rw [this]
  linarith

end Contraction

/-! ### Section 11: polynomial-rate total variation bound -/

section TVBound

variable {n m : ℕ} [NeZero n] [NeZero m]

lemma sum_sq_le_sq_sum_abs {β : Type*} (s : Finset β) (q : β → ℝ) :
    ∑ x ∈ s, q x ^ 2 ≤ (∑ x ∈ s, |q x|) ^ 2 := by
  rw [sq (∑ x ∈ s, |q x|), Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun y => |q y|) (fun y _ => abs_nonneg _) hx) (abs_nonneg _)

lemma colDist_succ_sub (hpos : 0 < n + m) (r : ℕ) {S : Finset (Grid n m)}
    (hS : S ∈ nSubsets n m) :
    colDist (iterRoundLines n m (1 + r) hpos) S - unifProb n m =
      avgP rowPart (avgP colPart
        (fun T => colDist (iterRoundLines n m r hpos) T - unifProb n m)) S := by
  rw [← roundKernel_one_sum_eq hpos hS, colDist_chapman hpos hS]
  have hrow := roundKernel_row_sum (k := 1) hpos hS
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]

lemma sqN_colDist_iter (hn : 2 ≤ n) (hm : 2 ≤ m) (hpos : 0 < n + m) (r : ℕ) :
    sqN n (fun S => colDist (iterRoundLines n m r hpos) S - unifProb n m) ≤
      (1 - 1 / (384 * ((n : ℝ) * m) ^ 2)) ^ r * 4 := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul]
    refine (sum_sq_le_sq_sum_abs _ _).trans ?_
    have h := tvDist_le_one (iterRoundLines n m 0 hpos)
    unfold tvDist at h
    have h0 : 0 ≤ ∑ S ∈ nSubsets n m, |colDist (iterRoundLines n m 0 hpos) S - unifProb n m| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    change (∑ S ∈ nSubsets n m, |colDist (iterRoundLines n m 0 hpos) S - unifProb n m|) ^ 2 ≤ 4
    nlinarith
  | succ r ih =>
    have e : sqN n (fun S => colDist (iterRoundLines n m (r + 1) hpos) S - unifProb n m) =
        sqN n (fun S => colDist (iterRoundLines n m (1 + r) hpos) S - unifProb n m) := by
      rw [Nat.add_comm r 1]
    rw [e]
    have e2 : sqN n (fun S => colDist (iterRoundLines n m (1 + r) hpos) S - unifProb n m) =
        sqN n (avgP rowPart (avgP colPart
          (fun T => colDist (iterRoundLines n m r hpos) T - unifProb n m))) := by
      unfold sqN
      exact Finset.sum_congr rfl fun S hS => by beta_reduce; rw [colDist_succ_sub hpos r hS]
    rw [e2]
    have hmean : ∑ S ∈ nSubsets n m, (colDist (iterRoundLines n m r hpos) S - unifProb n m) = 0 := by
      rw [Finset.sum_sub_distrib, sum_colDist_eq_one, sum_unifProb_eq_one, sub_self]
    have hc := round_contraction hn hm _ hmean
    have hδ : 0 ≤ 1 - 1 / (384 * ((n : ℝ) * m) ^ 2) := by
      have hnm : (1 : ℝ) ≤ (n : ℝ) * m := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        nlinarith
      have : 1 / (384 * ((n : ℝ) * m) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    calc _ ≤ _ := hc
      _ ≤ (1 - 1 / (384 * ((n : ℝ) * m) ^ 2)) *
          ((1 - 1 / (384 * ((n : ℝ) * m) ^ 2)) ^ r * 4) := mul_le_mul_of_nonneg_left ih hδ
      _ = _ := by ring

lemma tvDist_iterRoundLines_poly (hn : 2 ≤ n) (hm : 2 ≤ m) (r : ℕ) (hpos : 0 < n + m) :
    tvDist (iterRoundLines n m r hpos) ≤
      (n * m : ℝ) ^ n * (1 - 1 / (768 * (n * m : ℝ) ^ 2)) ^ r := by
  set δ : ℝ := 1 / (384 * ((n : ℝ) * m) ^ 2) with hδdef
  have hnm : (1 : ℝ) ≤ (n : ℝ) * m := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]; nlinarith
  have hhalf : 1 / (768 * ((n : ℝ) * m) ^ 2) = δ / 2 := by
    rw [hδdef]; field_simp; ring
  rw [hhalf]
  set q := fun S => colDist (iterRoundLines n m r hpos) S - unifProb n m
  have hsq := sqN_colDist_iter hn hm hpos r
  have hcs := sq_sum_le_card_mul_sum_sq (s := nSubsets n m) (f := fun S => |q S|)
  simp only [sq_abs] at hcs
  have hcard : ((nSubsets n m).card : ℝ) ≤ ((n : ℝ) * m) ^ n := by
    rw [card_nSubsets]
    exact_mod_cast Nat.choose_le_pow (n * m) n
  have hpow1 : (1 : ℝ) ≤ ((n : ℝ) * m) ^ n := one_le_pow₀ hnm
  have hT : tvDist (iterRoundLines n m r hpos) = (1 / 2) * ∑ S ∈ nSubsets n m, |q S| := rfl
  have hT0 : 0 ≤ tvDist (iterRoundLines n m r hpos) := by
    rw [hT]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hgeo : (1 - δ) ^ r ≤ ((1 - δ / 2) ^ r) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) r
  have hgeo0 : 0 ≤ (1 - δ) ^ r := pow_nonneg (by linarith) r
  have hsq' : tvDist (iterRoundLines n m r hpos) ^ 2 ≤
      (((n : ℝ) * m) ^ n * (1 - δ / 2) ^ r) ^ 2 := by
    rw [hT]
    have hsqN : sqN n q = ∑ S ∈ nSubsets n m, q S ^ 2 := rfl
    have hA : (∑ S ∈ nSubsets n m, |q S|) ^ 2 ≤ ((n : ℝ) * m) ^ n * ((1 - δ) ^ r * 4) := by
      have h1 : (∑ S ∈ nSubsets n m, q S ^ 2) ≤ (1 - δ) ^ r * 4 := by
        rw [← hsqN]; exact hsq
      have h2 : 0 ≤ ∑ S ∈ nSubsets n m, q S ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc _ ≤ ((nSubsets n m).card : ℝ) * ∑ S ∈ nSubsets n m, q S ^ 2 := hcs
        _ ≤ ((n : ℝ) * m) ^ n * ((1 - δ) ^ r * 4) :=
          mul_le_mul hcard h1 h2 (by positivity)
    have hB : ((n : ℝ) * m) ^ n * (1 - δ) ^ r ≤ (((n : ℝ) * m) ^ n * (1 - δ / 2) ^ r) ^ 2 := by
      rw [show (((n : ℝ) * m) ^ n * (1 - δ / 2) ^ r) ^ 2 =
        (((n : ℝ) * m) ^ n) ^ 2 * ((1 - δ / 2) ^ r) ^ 2 by ring]
      have : ((n : ℝ) * m) ^ n ≤ (((n : ℝ) * m) ^ n) ^ 2 := by nlinarith
      exact mul_le_mul this hgeo hgeo0 (by positivity)
    nlinarith
  have hR0 : 0 ≤ ((n : ℝ) * m) ^ n * (1 - δ / 2) ^ r :=
    mul_nonneg (by positivity) (pow_nonneg (by linarith) r)
  exact (pow_le_pow_iff_left₀ hT0 hR0 two_ne_zero).mp hsq'

end TVBound

end OMA.S_mo_489738_c2_Proof

open OMA.S_mo_489738_c2
open OMA.S_mo_489738_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_489738_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m _ _ hn hm
    exact ⟨shiftGroup_eq_top_of_even hn hm,
           shiftGroup_eq_alternating_of_odd hn hm,
           exists_le_3n_to_col0 hm⟩
  · intro n m _ _ hn hm
    exact no_exact_uniformity hn hm
  · intro n m _ _ hn hm
    exact ⟨fun r hpos => tvDist_iterRoundLines_bound hn hm r hpos,
           fun ε hε => tvDist_iterRoundLines_eventually_le hn hm ε hε,
           fun r hpos => tvDist_iterRoundLines_poly hn hm r hpos⟩
  · intro n m t _ _ lines ε hn hm hε htv
    exact info_theoretic_lower_bound lines ε hn hm hε htv
