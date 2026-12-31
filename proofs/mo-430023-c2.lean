import OMAStatements.S_mo_430023_c2

namespace OMA.S_mo_430023_c2.Proof

/-! ### Bit-level helpers for `ham` -/

private lemma testBit_eq_of_eq_mod {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ j < n, a.testBit j = b.testBit j) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · exact h j hj
  · have hja : a < 2 ^ j := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hjb : b < 2 ^ j := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hja, Nat.testBit_lt_two_pow hjb]

private lemma testBit_comp {n a i : ℕ} (ha : a < 2 ^ n) (hi : i < n) :
    (2 ^ n - 1 - a).testBit i = !a.testBit i := by
  induction n generalizing a i with
  | zero => omega
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h2 : 2 ^ k ≥ 1 := Nat.one_le_pow k 2 (by norm_num)
    have hsub_eq : 2 ^ (k + 1) - 1 - a = 2 * (2 ^ k - 1 - a / 2) + (1 - a % 2) := by omega
    cases i with
    | zero =>
      rw [hsub_eq]
      simp only [Nat.testBit_zero]
      have hmod : (2 * (2 ^ k - 1 - a / 2) + (1 - a % 2)) % 2 = 1 - a % 2 := by omega
      rw [hmod]
      by_cases h0 : a % 2 = 0
      · simp [h0]
      · have h1 : a % 2 = 1 := by omega
        simp [h1]
    | succ j =>
      rw [hsub_eq, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (2 * (2 ^ k - 1 - a / 2) + (1 - a % 2)) / 2 = 2 ^ k - 1 - a / 2 := by omega
      rw [hdiv]
      exact ih (by omega) (by omega)

private lemma testBit_add_two_pow_lt {n a i : ℕ} (ha : a < 2 ^ n) (hi : i < n) :
    (a + 2 ^ n).testBit i = a.testBit i := by
  induction i generalizing a n with
  | zero =>
    cases n with
    | zero => omega
    | succ k =>
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      simp [Nat.testBit_zero, this]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ k =>
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (a + 2 ^ (k + 1)) / 2 = a / 2 + 2 ^ k := by omega
      rw [hdiv]
      exact ih (by omega) (by omega)

private lemma testBit_add_two_pow_eq {n a : ℕ} (ha : a < 2 ^ n) :
    (a + 2 ^ n).testBit n = true := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [Nat.testBit_succ]
    have hdiv : (a + 2 ^ (k + 1)) / 2 = a / 2 + 2 ^ k := by omega
    rw [hdiv]
    exact ih (by omega)

private lemma ham_succ (n a b : ℕ) :
    ham (n + 1) a b = ham n a b + (if a.testBit n != b.testBit n then 1 else 0) := by
  simp only [ham, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> simp

private lemma ham_le (n a b : ℕ) : ham n a b ≤ n := by
  unfold ham
  calc ((List.range n).filter _).length ≤ (List.range n).length := List.length_filter_le _ _
    _ = n := List.length_range

private lemma ham_pos_of_ne {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hne : a ≠ b) :
    1 ≤ ham n a b := by
  by_contra h0
  have hlen : ((List.range n).filter fun i => a.testBit i != b.testBit i).length = 0 := by
    unfold ham at h0; omega
  have hemp : (List.range n).filter (fun i => a.testBit i != b.testBit i) = [] :=
    List.eq_nil_of_length_eq_zero hlen
  apply hne
  apply testBit_eq_of_eq_mod ha hb
  intro j hj
  have hnot : j ∉ (List.range n).filter (fun i => a.testBit i != b.testBit i) := by
    rw [hemp]; simp
  rw [List.mem_filter] at hnot
  have hbne : (a.testBit j != b.testBit j) = false := by
    cases h : (a.testBit j != b.testBit j)
    · rfl
    · exfalso; exact hnot ⟨List.mem_range.mpr hj, h⟩
  simpa [bne_eq_false_iff_eq] using hbne

private lemma ham_eq_n_iff_comp {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    ham n a b = n ↔ b = 2 ^ n - 1 - a := by
  constructor
  · intro heq
    have hlen : ((List.range n).filter fun i => a.testBit i != b.testBit i).length =
        (List.range n).length := by simpa [ham] using heq
    have hall : ∀ i ∈ List.range n, (a.testBit i != b.testBit i) = true :=
      List.filter_eq_self.mp (List.filter_sublist.eq_of_length hlen)
    apply testBit_eq_of_eq_mod hb (by omega)
    intro j hj
    have hdiff := hall j (List.mem_range.mpr hj)
    rw [testBit_comp ha hj]
    cases h1 : a.testBit j <;> cases h2 : b.testBit j <;> simp [h1, h2] at hdiff ⊢
  · rintro rfl
    unfold ham
    have hfilt : (List.range n).filter (fun i => a.testBit i != (2 ^ n - 1 - a).testBit i) =
        List.range n := by
      apply List.filter_eq_self.mpr
      intro i hi
      rw [testBit_comp ha (List.mem_range.mp hi)]
      cases a.testBit i <;> rfl
    rw [hfilt, List.length_range]

private lemma ham_symm (n a b : ℕ) : ham n a b = ham n b a := by
  unfold ham
  congr 1
  apply List.filter_congr
  intro i _
  cases a.testBit i <;> cases b.testBit i <;> rfl

private lemma ham_comp_comp {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    ham n (2 ^ n - 1 - a) (2 ^ n - 1 - b) = ham n a b := by
  unfold ham
  congr 1
  apply List.filter_congr
  intro i hi
  have hin : i < n := List.mem_range.mp hi
  rw [testBit_comp ha hin, testBit_comp hb hin]
  cases a.testBit i <;> cases b.testBit i <;> rfl

private lemma ham_add_two_pow_self {n a : ℕ} (ha : a < 2 ^ n) :
    ham (n + 1) a (a + 2 ^ n) = 1 := by
  rw [ham_succ]
  have h0 : ham n a (a + 2 ^ n) = 0 := by
    unfold ham
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i hi
    rw [testBit_add_two_pow_lt ha (List.mem_range.mp hi)]
    simp
  rw [h0, zero_add, Nat.testBit_lt_two_pow ha, testBit_add_two_pow_eq ha]
  simp

private lemma ham_add_two_pow_both {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    ham (n + 1) (a + 2 ^ n) (b + 2 ^ n) = ham n a b := by
  rw [ham_succ, testBit_add_two_pow_eq ha, testBit_add_two_pow_eq hb]
  simp only [bne_self_eq_false]
  change ham n (a + 2 ^ n) (b + 2 ^ n) + 0 = ham n a b
  rw [add_zero]
  unfold ham
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have hin : i < n := List.mem_range.mp hi
  rw [testBit_add_two_pow_lt ha hin, testBit_add_two_pow_lt hb hin]

private lemma ham_succ_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    ham (n + 1) a b = ham n a b := by
  rw [ham_succ, Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]
  simp

/-! ### Parity of popcount and `ham` -/

private def bitParity (n a : ℕ) : ℕ :=
  ((List.range n).filter fun i => a.testBit i).length

private lemma ham_parity (n a b : ℕ) :
    ham n a b % 2 = (bitParity n a + bitParity n b) % 2 := by
  induction n with
  | zero => simp [ham, bitParity]
  | succ k ih =>
    rw [ham_succ]
    simp only [bitParity, List.range_succ, List.filter_append, List.length_append,
      List.filter_cons, List.filter_nil]
    have hstep : (if (a.testBit k != b.testBit k) then 1 else 0) % 2 =
        ((if a.testBit k then 1 else 0) + (if b.testBit k then 1 else 0)) % 2 := by
      cases a.testBit k <;> cases b.testBit k <;> simp
    have hbp_a : ((List.range k).filter fun i => a.testBit i).length = bitParity k a := rfl
    have hbp_b : ((List.range k).filter fun i => b.testBit i).length = bitParity k b := rfl
    rw [hbp_a, hbp_b]
    change (ham k a b + (if (a.testBit k != b.testBit k) then 1 else 0)) % 2 = _
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp <;> omega

/-! ### Part 1: Necessary conditions for all `n ≥ 1` -/

private lemma dists_length (n : ℕ) (l : List ℕ) : (dists n l).length = l.length - 1 := by
  simp [dists, List.length_zip, List.length_tail]

private lemma dists_getElem (n : ℕ) (l : List ℕ) (i : ℕ) (hi : i < (dists n l).length) :
    (dists n l)[i] = ham n (l[i]'(by rw [dists_length] at hi; omega))
      (l[i + 1]'(by rw [dists_length] at hi; omega)) := by
  simp only [dists, List.getElem_map, List.getElem_zip, List.getElem_tail]

private lemma necessary_conditions (n : ℕ) (hn : 1 ≤ n) (M : List ℕ) (hP : Possible n M) :
    M.length = 2 ^ n - 1 ∧
    (∀ d ∈ M, 1 ≤ d ∧ d ≤ n) ∧
    (∃ d ∈ M, Odd d) ∧
    M.count n ≤ 2 ^ (n - 1) ∧
    M.sum ≤ n * 2 ^ n - 2 ^ (n - 1) - n + 1 := by
  obtain ⟨l, hl_mem, hperm⟩ := hP
  have hlp : l.Perm (List.range (2 ^ n)) := List.mem_permutations'.mp hl_mem
  have hlen_l : l.length = 2 ^ n := by rw [hlp.length_eq, List.length_range]
  have hnodup : l.Nodup := hlp.nodup_iff.mpr List.nodup_range
  have hlt : ∀ x ∈ l, x < 2 ^ n := fun x hx => List.mem_range.mp (hlp.subset hx)
  have hlen_d : (dists n l).length = 2 ^ n - 1 := by rw [dists_length, hlen_l]
  have hlen_M : M.length = 2 ^ n - 1 := by rw [← hperm.length_eq, hlen_d]
  have hbounds : ∀ d ∈ M, 1 ≤ d ∧ d ≤ n := by
    intro d hd
    have hd' : d ∈ dists n l := hperm.symm.subset hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd'
    rw [dists_getElem n l i hi]
    have hi1 : i < l.length := by rw [dists_length] at hi; omega
    have hi2 : i + 1 < l.length := by rw [dists_length] at hi; omega
    have hne : l[i]'hi1 ≠ l[i + 1]'hi2 := by
      intro heq
      have := hnodup.getElem_inj_iff.mp heq
      omega
    exact ⟨ham_pos_of_ne (hlt _ (List.getElem_mem hi1)) (hlt _ (List.getElem_mem hi2)) hne,
           ham_le n _ _⟩
  have hodd : ∃ d ∈ M, Odd d := by
    have hmem0 : 0 ∈ l := hlp.symm.subset (List.mem_range.mpr (by positivity))
    have hmem1 : 1 ∈ l := hlp.symm.subset (List.mem_range.mpr (by
      have : 2 ≤ 2 ^ n := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hn)
      omega))
    by_contra hall
    push Not at hall
    have heven_d : ∀ i : ℕ, ∀ hi : i < (dists n l).length, (dists n l)[i] % 2 = 0 := by
      intro i hi
      have hmem : (dists n l)[i] ∈ M := hperm.subset (List.getElem_mem hi)
      have hnotodd := hall _ hmem
      rw [Nat.not_odd_iff_even] at hnotodd
      exact Nat.even_iff.mp hnotodd
    have hpar_const : ∀ j : ℕ, ∀ hj : j < l.length,
        bitParity n (l[j]'hj) % 2 = bitParity n (l[0]'(by omega)) % 2 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : k < l.length := by omega
        have hdk : k < (dists n l).length := by rw [dists_length]; omega
        have hev := heven_d k hdk
        rw [dists_getElem n l k hdk, ham_parity] at hev
        have ihk := ih hk'
        omega
    obtain ⟨i0, hi0, h0eq⟩ := List.getElem_of_mem hmem0
    obtain ⟨i1, hi1, h1eq⟩ := List.getElem_of_mem hmem1
    have hp0 := hpar_const i0 hi0
    have hp1 := hpar_const i1 hi1
    rw [h0eq] at hp0
    rw [h1eq] at hp1
    have hbp0 : bitParity n 0 = 0 := by simp [bitParity]
    have hbp1 : bitParity n 1 = 1 := by
      have : (List.range n).filter (fun i => (1 : ℕ).testBit i) = [0] := by
        cases n with
        | zero => omega
        | succ k =>
          rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
          have hnil : (List.range k).filter ((fun i => (1 : ℕ).testBit i) ∘ Nat.succ) = [] := by
            rw [List.filter_eq_nil_iff]
            intro i _
            simp [Nat.testBit_succ]
          simp [hnil, Nat.testBit_zero]
      simp [bitParity, this]
    rw [hbp0] at hp0
    rw [hbp1] at hp1
    omega
  have hcount : M.count n ≤ 2 ^ (n - 1) := by
    rw [← hperm.count_eq]
    have hdl : (dists n l).length = l.length - 1 := dists_length n l
    let idxs : Finset (Fin (dists n l).length) :=
      Finset.univ.filter fun i => (dists n l)[i.val]'i.isLt = n
    have hcard_eq : (dists n l).count n = idxs.card := by
      rw [List.count_eq_length_filter]
      have hmap : dists n l = (List.finRange (dists n l).length).map (fun i => (dists n l)[i.val]'i.isLt) := by
        apply List.ext_getElem <;> simp
      conv_lhs => rw [hmap, List.filter_map, List.length_map]
      have hfeq : (List.finRange (dists n l).length).filter
          ((· == n) ∘ fun i : Fin (dists n l).length => (dists n l)[i.val]'i.isLt) =
          (List.finRange (dists n l).length).filter
          (fun i : Fin (dists n l).length => decide ((dists n l)[i.val]'i.isLt = n)) := by
        apply List.filter_congr; intro i _
        by_cases h : (dists n l)[i.val]'i.isLt = n <;> simp [h]
      rw [hfeq]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1
      ext i; simp [idxs]
    rw [hcard_eq]
    let pairKey : Fin (dists n l).length → ℕ := fun i =>
      min (l[i.val]'(by have hi := i.isLt; omega))
          (l[i.val + 1]'(by have hi := i.isLt; omega))
    have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    have hmaps : Set.MapsTo pairKey (idxs : Set (Fin (dists n l).length))
        (Finset.range (2 ^ (n - 1)) : Set ℕ) := by
      intro i hi
      have hdist : (dists n l)[i.val]'i.isLt = n := (Finset.mem_filter.mp hi).2
      rw [dists_getElem n l i.val i.isLt] at hdist
      have hi1 : i.val < l.length := by have h := i.isLt; omega
      have hi2 : i.val + 1 < l.length := by have h := i.isLt; omega
      have ha : l[i.val]'hi1 < 2 ^ n := hlt _ (List.getElem_mem hi1)
      have hb : l[i.val + 1]'hi2 < 2 ^ n := hlt _ (List.getElem_mem hi2)
      have hcomp := (ham_eq_n_iff_comp ha hb).mp hdist
      simp only [Finset.coe_range, Set.mem_Iio, pairKey]
      omega
    have hinj : Set.InjOn pairKey (idxs : Set (Fin (dists n l).length)) := by
      intro i hi j hj heq
      by_contra hne
      have hdi : (dists n l)[i.val]'i.isLt = n := (Finset.mem_filter.mp hi).2
      have hdj : (dists n l)[j.val]'j.isLt = n := (Finset.mem_filter.mp hj).2
      rw [dists_getElem n l i.val i.isLt] at hdi
      rw [dists_getElem n l j.val j.isLt] at hdj
      have hi1 : i.val < l.length := by have h := i.isLt; omega
      have hi2 : i.val + 1 < l.length := by have h := i.isLt; omega
      have hj1 : j.val < l.length := by have h := j.isLt; omega
      have hj2 : j.val + 1 < l.length := by have h := j.isLt; omega
      have hci := (ham_eq_n_iff_comp (hlt _ (List.getElem_mem hi1)) (hlt _ (List.getElem_mem hi2))).mp hdi
      have hcj := (ham_eq_n_iff_comp (hlt _ (List.getElem_mem hj1)) (hlt _ (List.getElem_mem hj2))).mp hdj
      have hai : l[i.val]'hi1 < 2 ^ n := hlt _ (List.getElem_mem hi1)
      have haj : l[j.val]'hj1 < 2 ^ n := hlt _ (List.getElem_mem hj1)
      simp only [pairKey] at heq
      have hor : l[i.val]'hi1 = l[j.val]'hj1 ∨ l[i.val]'hi1 = l[j.val + 1]'hj2 := by omega
      rcases hor with heq1 | heq2
      · exact hne (Fin.ext (hnodup.getElem_inj_iff.mp heq1))
      · have hidx1 : i.val = j.val + 1 := hnodup.getElem_inj_iff.mp heq2
        have hback : l[i.val + 1]'hi2 = l[j.val]'hj1 := by omega
        have hidx2 : i.val + 1 = j.val := hnodup.getElem_inj_iff.mp hback
        omega
    calc idxs.card ≤ (Finset.range (2 ^ (n - 1))).card :=
          Finset.card_le_card_of_injOn pairKey hmaps hinj
      _ = 2 ^ (n - 1) := Finset.card_range _
  have hsum : M.sum ≤ n * 2 ^ n - 2 ^ (n - 1) - n + 1 := by
    have hsum_step : ∀ (xs : List ℕ), (∀ d ∈ xs, d ≤ n) →
        xs.sum ≤ (n - 1) * xs.length + xs.count n := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have hx : x ≤ n := hxs x (by simp)
        have ih' := ih (fun d hd => hxs d (by simp [hd]))
        simp only [List.sum_cons, List.length_cons, List.count_cons]
        by_cases hxn : x = n
        · subst hxn; simp only [beq_self_eq_true, ↓reduceIte]
          have hmul : (x - 1) * (xs.length + 1) = (x - 1) * xs.length + (x - 1) := by ring
          omega
        · simp only [show (x == n) = false from by simp [hxn], ↓reduceIte, Bool.false_eq_true]
          have : x ≤ n - 1 := by omega
          have hmul : (n - 1) * (xs.length + 1) = (n - 1) * xs.length + (n - 1) := by ring
          omega
    have h1 := hsum_step M (fun d hd => (hbounds d hd).2)
    rw [hlen_M] at h1
    have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by norm_num)
    have hsub_le1 : 2 ^ (n - 1) ≤ n * 2 ^ n := by nlinarith
    have hsub_le2 : n ≤ n * 2 ^ n - 2 ^ (n - 1) := by
      have : 2 ^ (n - 1) + n ≤ n * 2 ^ n := by
        cases n with
        | zero => omega
        | succ k =>
          have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have hk1 : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
          simp only [Nat.add_sub_cancel, h2]
          nlinarith
      omega
    have hmul : (n - 1) * (2 ^ n - 1) + 2 ^ (n - 1) = n * 2 ^ n - 2 ^ (n - 1) - n + 1 := by
      cases n with
      | zero => omega
      | succ k =>
        have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        simp only [Nat.add_sub_cancel, h2] at hsub_le1 hsub_le2 ⊢
        zify [show 1 ≤ 2 * 2 ^ k by omega, hsub_le1, hsub_le2]
        ring
    omega
  exact ⟨hlen_M, hbounds, hodd, hcount, hsum⟩

/-! ### Part 2: Reflected binary Gray code for all `n ≥ 1` -/

private def gray : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => gray n ++ (gray n).reverse.map (· + 2 ^ n)

private lemma gray_ne_nil (n : ℕ) : gray n ≠ [] := by
  induction n with
  | zero => simp [gray]
  | succ k ih => simp [gray, ih]

private lemma gray_perm (n : ℕ) : (gray n).Perm (List.range (2 ^ n)) := by
  induction n with
  | zero => simp [gray]
  | succ k ih =>
    simp only [gray]
    have hrev : ((gray k).reverse.map (· + 2 ^ k)).Perm ((List.range (2 ^ k)).map (· + 2 ^ k)) :=
      (List.reverse_perm (gray k) |>.trans ih).map _
    have hrange : List.range (2 ^ (k + 1)) =
        List.range (2 ^ k) ++ (List.range (2 ^ k)).map (· + 2 ^ k) := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      rw [this, List.range_add]
      congr 1
      apply List.map_congr_left
      intro i _; omega
    rw [hrange]
    exact ih.append hrev

private lemma gray_lt {n x : ℕ} (hx : x ∈ gray n) : x < 2 ^ n :=
  List.mem_range.mp ((gray_perm n).subset hx)

private lemma dists_append {n : ℕ} {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ []) :
    dists n (a ++ b) = dists n a ++ [ham n (a.getLast ha) (b.head hb)] ++ dists n b := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => contradiction
      | cons y ys => simp [dists]
    | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil _ _
      have := ih hne
      simp only [dists, List.cons_append, List.tail_cons, List.zip_cons_cons, List.map_cons] at this ⊢
      rw [this]
      simp [List.getLast_cons hne]

private lemma dists_reverse (n : ℕ) (l : List ℕ) :
    dists n l.reverse = (dists n l).reverse := by
  induction l with
  | nil => simp [dists]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dists]
    | cons y ys =>
      have hne : (y :: ys).reverse ≠ [] := by simp
      have hxne : [x] ≠ [] := List.cons_ne_nil _ _
      have hsplit : (x :: y :: ys).reverse = (y :: ys).reverse ++ [x] := by simp
      rw [hsplit, dists_append hne hxne, ih]
      simp only [dists, List.head_cons, List.tail_cons, List.zip_nil_right, List.map_nil,
        List.append_nil, List.zip_cons_cons, List.map_cons, List.reverse_cons]
      rw [ham_symm]
      simp

private lemma dists_map_add_two_pow {n : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, x < 2 ^ n) :
    dists (n + 1) (l.map (· + 2 ^ n)) = dists n l := by
  induction l with
  | nil => simp [dists]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dists]
    | cons y ys =>
      simp only [dists, List.map_cons, List.tail_cons, List.zip_cons_cons] at ih ⊢
      rw [ham_add_two_pow_both (hl x (by simp)) (hl y (by simp)),
          ih (fun z hz => hl z (by simp [hz]))]

private lemma dists_mono_succ {n : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, x < 2 ^ n) :
    dists (n + 1) l = dists n l := by
  induction l with
  | nil => simp [dists]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dists]
    | cons y ys =>
      simp only [dists, List.tail_cons, List.zip_cons_cons, List.map_cons] at ih ⊢
      rw [ham_succ_lt (hl x (by simp)) (hl y (by simp)),
          ih (fun z hz => hl z (by simp [hz]))]

private lemma gray_dists (n : ℕ) : dists n (gray n) = List.replicate (2 ^ n - 1) 1 := by
  induction n with
  | zero => simp [gray, dists]
  | succ k ih =>
    have hne := gray_ne_nil k
    have hne_rev : (gray k).reverse.map (· + 2 ^ k) ≠ [] := by simp [hne]
    change dists (k + 1) (gray k ++ (gray k).reverse.map (· + 2 ^ k)) = _
    rw [dists_append hne hne_rev]
    rw [dists_mono_succ (fun _ hx => gray_lt hx), ih]
    rw [dists_map_add_two_pow (fun _ hx => gray_lt (List.mem_reverse.mp hx)),
        dists_reverse, ih, List.reverse_replicate]
    have hhead : ((gray k).reverse.map (· + 2 ^ k)).head hne_rev = (gray k).getLast hne + 2 ^ k := by
      simp [List.head_reverse]
    rw [hhead, ham_add_two_pow_self (gray_lt (List.getLast_mem hne))]
    have hpow : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 1 + (2 ^ k - 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [hpow, List.replicate_add, List.replicate_add]
    simp

private lemma possible_gray (n : ℕ) (_hn : 1 ≤ n) : Possible n (List.replicate (2 ^ n - 1) 1) :=
  ⟨gray n, List.mem_permutations'.mpr (gray_perm n), by rw [gray_dists]⟩

/-! ### Part 3: Alternating `{1, n}` family for all `n ≥ 1` -/

private def alt (k : ℕ) : List ℕ → Bool → List ℕ
  | [], _ => []
  | x :: xs, false => x :: (2 ^ (k + 1) - 1 - x) :: alt k xs true
  | x :: xs, true => (2 ^ (k + 1) - 1 - x) :: x :: alt k xs false

private lemma alt_perm (k : ℕ) (xs : List ℕ) (b : Bool) :
    (alt k xs b).Perm (xs ++ xs.map (fun x => 2 ^ (k + 1) - 1 - x)) := by
  induction xs generalizing b with
  | nil => simp [alt]
  | cons x xs ih =>
    cases b
    · simp only [alt, List.cons_append, List.map_cons]
      have h1 := (ih true).cons (2 ^ (k + 1) - 1 - x) |>.cons x
      exact h1.trans (List.Perm.cons x List.perm_middle.symm)
    · simp only [alt, List.cons_append, List.map_cons]
      have h1 := (ih false).cons x |>.cons (2 ^ (k + 1) - 1 - x)
      exact h1.trans ((List.Perm.swap x (2 ^ (k + 1) - 1 - x) _).trans
        (List.Perm.cons x List.perm_middle.symm))

private lemma alt_perm_range (k : ℕ) : (alt k (gray k) false).Perm (List.range (2 ^ (k + 1))) := by
  apply (alt_perm k (gray k) false).trans
  have h1 : (gray k ++ (gray k).map (fun x => 2 ^ (k + 1) - 1 - x)).Perm
      (List.range (2 ^ k) ++ (List.range (2 ^ k)).map (fun x => 2 ^ (k + 1) - 1 - x)) :=
    (gray_perm k).append ((gray_perm k).map _)
  apply h1.trans
  have hmap_eq : (List.range (2 ^ k)).map (fun x => 2 ^ (k + 1) - 1 - x) =
      ((List.range (2 ^ k)).map (· + 2 ^ k)).reverse := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map,
        List.length_range] at hi1 ⊢
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  have hrange : List.range (2 ^ (k + 1)) =
      List.range (2 ^ k) ++ (List.range (2 ^ k)).map (· + 2 ^ k) := by
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [this, List.range_add]
    congr 1; apply List.map_congr_left; intro i _; omega
  rw [hmap_eq, hrange]
  exact List.Perm.append_left _ (List.reverse_perm _)

private lemma alt_dists_perm (k : ℕ) (xs : List ℕ) (b : Bool)
    (hlt : ∀ x ∈ xs, x < 2 ^ k)
    (hd : dists k xs = List.replicate (xs.length - 1) 1) :
    (dists (k + 1) (alt k xs b)).Perm
      (List.replicate (xs.length - 1) 1 ++ List.replicate xs.length (k + 1)) := by
  induction xs generalizing b with
  | nil => simp [alt, dists]
  | cons x xs ih =>
    have hx : x < 2 ^ k := hlt x (by simp)
    have hx' : x < 2 ^ (k + 1) := by have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hcx' : 2 ^ (k + 1) - 1 - x < 2 ^ (k + 1) := by omega
    cases xs with
    | nil =>
      cases b <;> simp [alt, dists, (ham_eq_n_iff_comp hx' hcx').mpr rfl,
        (ham_eq_n_iff_comp hcx' hx').mpr (by omega)]
    | cons y ys =>
      have hy : y < 2 ^ k := hlt y (by simp)
      have hy' : y < 2 ^ (k + 1) := by have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      have hcy' : 2 ^ (k + 1) - 1 - y < 2 ^ (k + 1) := by omega
      have hxy : ham k x y = 1 := by
        simp only [dists, List.tail_cons, List.zip_cons_cons, List.map_cons,
          List.length_cons, Nat.add_sub_cancel] at hd
        exact (List.cons.inj hd).1
      have hd_tail : dists k (y :: ys) = List.replicate ((y :: ys).length - 1) 1 := by
        simp only [dists, List.tail_cons, List.zip_cons_cons, List.map_cons,
          List.length_cons, Nat.add_sub_cancel] at hd
        exact (List.cons.inj hd).2
      have hlt_tail : ∀ z ∈ y :: ys, z < 2 ^ k := fun z hz => hlt z (by simp [hz])
      cases b
      · have ih' := ih true hlt_tail hd_tail
        have hstep : dists (k + 1) (alt k (x :: y :: ys) false) =
            (k + 1) :: 1 :: dists (k + 1) (alt k (y :: ys) true) := by
          simp only [alt, dists, List.tail_cons, List.zip_cons_cons, List.map_cons]
          have h1 : ham (k + 1) x (2 ^ (k + 1) - 1 - x) = k + 1 :=
            (ham_eq_n_iff_comp hx' hcx').mpr rfl
          have h2 : ham (k + 1) (2 ^ (k + 1) - 1 - x) (2 ^ (k + 1) - 1 - y) = 1 := by
            rw [ham_comp_comp hx' hy', ham_succ_lt hx hy, hxy]
          rw [h1, h2]
        rw [hstep]
        have hperm_goal := (ih'.cons 1).cons (k + 1)
        apply hperm_goal.trans
        simp only [List.length_cons, Nat.add_sub_cancel, List.replicate_succ]
        exact (List.Perm.swap 1 (k + 1) _).trans (List.Perm.cons 1 List.perm_middle.symm)
      · have ih' := ih false hlt_tail hd_tail
        have hstep : dists (k + 1) (alt k (x :: y :: ys) true) =
            (k + 1) :: 1 :: dists (k + 1) (alt k (y :: ys) false) := by
          simp only [alt, dists, List.tail_cons, List.zip_cons_cons, List.map_cons]
          have h1 : ham (k + 1) (2 ^ (k + 1) - 1 - x) x = k + 1 :=
            (ham_eq_n_iff_comp hcx' hx').mpr (by omega)
          have h2 : ham (k + 1) x y = 1 := by
            rw [ham_succ_lt hx hy, hxy]
          rw [h1, h2]
        rw [hstep]
        have hperm_goal := (ih'.cons 1).cons (k + 1)
        apply hperm_goal.trans
        simp only [List.length_cons, Nat.add_sub_cancel, List.replicate_succ]
        exact (List.Perm.swap 1 (k + 1) _).trans (List.Perm.cons 1 List.perm_middle.symm)

private lemma possible_alt (n : ℕ) (hn : 1 ≤ n) :
    Possible n (List.replicate (2 ^ (n - 1) - 1) 1 ++ List.replicate (2 ^ (n - 1)) n) := by
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨alt k (gray k) false, List.mem_permutations'.mpr (alt_perm_range k), ?_⟩
    have hlen : (gray k).length = 2 ^ k := by rw [(gray_perm k).length_eq, List.length_range]
    have hperm := alt_dists_perm k (gray k) false (fun _ hx => gray_lt hx) (by rw [gray_dists, hlen])
    simpa [hlen] using hperm

end OMA.S_mo_430023_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_430023_c2.main := by
  refine ⟨OMA.S_mo_430023_c2.Proof.necessary_conditions,
          OMA.S_mo_430023_c2.Proof.possible_gray,
          OMA.S_mo_430023_c2.Proof.possible_alt, ?_, ?_, ?_, ?_⟩
  · simpa using OMA.S_mo_430023_c2.Proof.possible_gray 3 (by norm_num)
  · intro h
    obtain ⟨_, _, ⟨d, hd, hodd⟩, _, _⟩ := OMA.S_mo_430023_c2.Proof.necessary_conditions 3 (by norm_num) _ h
    simp at hd; subst hd
    exact absurd hodd (by decide)
  · simpa using OMA.S_mo_430023_c2.Proof.possible_alt 3 (by norm_num)
  · intro h
    obtain ⟨_, _, _, hcnt, _⟩ := OMA.S_mo_430023_c2.Proof.necessary_conditions 3 (by norm_num) _ h
    norm_num [List.count] at hcnt
