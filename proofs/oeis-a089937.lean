import OMAStatements.S_oeis_a089937
import Mathlib

private def t0 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1]
private def t1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 0, 0, 6, 9, 0, 10, 8, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 12, 0, 12, 10, 16, 0, 0, 0, 0, 0, 12, 9, 15, 0, 0, 10, 15, 0, 16, 13, 21]
private def t2 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 92, 133, 0, 0, 92, 124, 0, 129, 119, 169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 141, 0, 135, 129, 181, 0, 0, 0, 0, 0, 141, 124, 179, 0, 0, 133, 179, 0, 181, 169, 239]
private def t3 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1056, 1592, 0, 0, 1056, 1478, 0, 1579, 1376, 2036, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1780, 0, 1752, 1579, 2308, 0, 0, 0, 0, 0, 1780, 1478, 2225, 0, 0, 1592, 2225, 0, 2308, 2036, 2999]
private def t4 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 13372, 19855, 0, 0, 13372, 18465, 0, 19498, 17377, 25338, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 21741, 0, 21149, 19498, 28092, 0, 0, 0, 0, 0, 21741, 18465, 27380, 0, 0, 19855, 27380, 0, 28092, 25338, 36787]
private def t5 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 163241, 243727, 0, 0, 163241, 226542, 0, 240331, 212362, 311313, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 269038, 0, 262984, 240331, 348110, 0, 0, 0, 0, 0, 269038, 226542, 337777, 0, 0, 243727, 337777, 0, 348110, 311313, 454385]
private def t6 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 2020404, 3010261, 0, 0, 2020404, 2798590, 0, 2963486, 2627219, 3843618, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 3312625, 0, 3231947, 2963486, 4283912, 0, 0, 0, 0, 0, 3312625, 2798590, 4164050, 0, 0, 3010261, 4164050, 0, 4283912, 3843618, 5598861]
private def t7 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 24875307, 37091839, 0, 0, 24875307, 34481001, 0, 36538620, 32351982, 47367104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 40865811, 0, 39899926, 36538620, 52859116, 0, 0, 0, 0, 0, 40865811, 34481001, 51345156, 0, 0, 37091839, 51345156, 0, 52859116, 47367104, 69050253]
private def t8 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 306879378, 457452921, 0, 0, 306879378, 425266103, 0, 450520036, 399090345, 584144889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 503769273, 0, 491723049, 450520036, 651562576, 0, 0, 0, 0, 0, 503769273, 425266103, 633066935, 0, 0, 457452921, 633066935, 0, 651562576, 584144889, 851302029]
private def t9 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 3782986438, 5639798163, 0, 0, 3782986438, 5242917466, 0, 5554845576, 4919822646, 7201900474, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 6211893253, 0, 6064012826, 5554845576, 8034558590, 0, 0, 0, 0, 0, 6211893253, 5242917466, 7805698914, 0, 0, 5639798163, 7805698914, 0, 8034558590, 7201900474, 10496827403]
private def t10 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 46647549576, 69540606327, 0, 0, 46647549576, 64647213092, 0, 68490651291, 60665141743, 88801115960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 76589661935, 0, 74763252959, 68490651291, 99061062916, 0, 0, 0, 0, 0, 76589661935, 64647213092, 96243078927, 0, 0, 69540606327, 96243078927, 0, 99061062916, 88801115960, 129422885699]
private def t11 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 683591097966, 575141005352, 857415413841, 0, 0, 575141005352, 797079985695, 0, 844481389985, 747973746214, 1094895367795, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 683591097966, 944352118337, 0, 921847155206, 844481389985, 1221430566259, 0, 0, 0, 0, 0, 944352118337, 797079985695, 1186667085503, 0, 0, 857415413841, 1186667085503, 0, 1221430566259, 1094895367795, 1595777230271]

-- A transfer step on vectors indexed by the 64 possible columns.
private def advances (s t : List ℤ) : Prop :=
  ∀ d : Fin (2 ^ 6), (∑ e : Fin (2 ^ 6),
    (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| e.val = 63)
     then (1 : ℤ) else 0) * s.getD e.val 0) = t.getD d.val 0

open PowerSeries OMA.S_oeis_a089937 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a089937.main := by
  have hV : ∀ d : Fin (2 ^ 6), LineOK (finFunctionFinEquiv.symm d : Fin 6 → Fin 2) ↔ ((d.val ||| (d.val >>> 1)) &&& 31 = 31) := by
    unfold LineOK
    decide +kernel
  have hR : ∀ d c' : Fin (2 ^ 6), BlockOK (finFunctionFinEquiv.symm d : Fin 6 → Fin 2) (finFunctionFinEquiv.symm c') ↔ (d.val ||| c'.val = 63) := by
    unfold BlockOK
    decide +kernel
  have h0 : ∀ d : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) then (1 : ℤ) else 0) = t0.getD d.val 0 := by
    decide +kernel
  have hbase : ∀ d : Fin (2 ^ 6), (1 : ℤ) * t11.getD d.val 0 + (-8 : ℤ) * t10.getD d.val 0 + (-62 : ℤ) * t9.getD d.val 0 + (78 : ℤ) * t8.getD d.val 0 + (375 : ℤ) * t7.getD d.val 0 + (-300 : ℤ) * t6.getD d.val 0 + (-486 : ℤ) * t5.getD d.val 0 + (385 : ℤ) * t4.getD d.val 0 + (30 : ℤ) * t3.getD d.val 0 + (-52 : ℤ) * t2.getD d.val 0 + (2 : ℤ) * t1.getD d.val 0 + (1 : ℤ) * t0.getD d.val 0 = 0 := by
    decide +kernel
  classical
  have Lcons : ∀ (n : ℕ) (b : Fin 6 → Fin 2) (y : Fin (n + 1) → Fin 6 → Fin 2),
      Good (Fin.cons b y : Fin (n + 2) → Fin 6 → Fin 2) ↔
        LineOK b ∧ BlockOK b (y 0) ∧ Good y := by
    intro n b y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1 0, ?_, fun i => h1 i.succ, fun i j hij => ?_⟩
      · exact h2 0 (Fin.succ 0) (by simp)
      · exact h2 i.succ j.succ (by simp [hij])
    · rintro ⟨hb, hby, hy1, hy2⟩
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · refine Fin.cases ?_ (fun i' => ?_) i
        · exact hb
        · exact hy1 i'
      · refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro h
            simp at h
          · intro h
            have h0 : j' = 0 := Fin.ext (by simpa using h)
            subst h0
            exact hby
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro h
            simp at h
          · intro h
            exact hy2 i' j' (by simpa using h)
  obtain ⟨c, hc⟩ : ∃ c : (n : ℕ) → (Fin 6 → Fin 2) → ℤ, c = fun n b =>
      ((Finset.univ.filter (fun x : Fin (n + 1) → Fin 6 → Fin 2 => Good x ∧ x 0 = b)).card : ℤ) :=
    ⟨_, rfl⟩
  have L1 : ∀ n : ℕ, (a (n + 1) : ℤ) = ∑ b : Fin 6 → Fin 2, c n b := by
    intro n
    have h0 : a (n + 1) =
        (Finset.univ.filter (fun x : Fin (n + 1) → Fin 6 → Fin 2 => Good x)).card := by
      unfold a
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h0, Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)), hc]
    push_cast
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.filter_filter]
  have L2 : ∀ b : Fin 6 → Fin 2, c 0 b = if LineOK b then 1 else 0 := by
    intro b
    rw [hc]
    beta_reduce
    split_ifs with h
    · have : (Finset.univ.filter (fun x : Fin (0 + 1) → Fin 6 → Fin 2 => Good x ∧ x 0 = b)) =
          {fun _ => b} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨-, hx⟩
          funext i
          have hi : i = 0 := Fin.ext (by omega)
          rw [hi, hx]
        · rintro rfl
          exact ⟨⟨fun _ => h, fun i j hij => by omega⟩, rfl⟩
      rw [this]
      simp
    · have : (Finset.univ.filter (fun x : Fin (0 + 1) → Fin 6 → Fin 2 => Good x ∧ x 0 = b)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, -⟩, hx⟩
        exact h (hx ▸ h1 0)
      rw [this]
      simp
  have L3 : ∀ (n : ℕ) (b : Fin 6 → Fin 2), c (n + 1) b =
      ∑ a' : Fin 6 → Fin 2, (if LineOK b ∧ BlockOK b a' then 1 else 0) * c n a' := by
    intro n b
    rw [hc]
    simp only
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x (Fin.succ 0)) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    push_cast
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Finset.filter_filter]
    split_ifs with h
    · rw [one_mul]
      congr 1
      refine Finset.card_nbij' (fun x => Fin.tail x) (fun y => Fin.cons b y) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        obtain ⟨⟨hg, h0⟩, h1⟩ := hx
        rw [← Fin.cons_self_tail x, h0] at hg
        exact ⟨((Lcons n b _).mp hg).2.2, h1⟩
      · intro y hy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
        obtain ⟨hg, h0⟩ := hy
        refine ⟨⟨(Lcons n b y).mpr ⟨h.1, h0 ▸ h.2, hg⟩, rfl⟩, h0⟩
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
        obtain ⟨⟨hg, h0⟩, h1⟩ := hx
        show Fin.cons b (Fin.tail x) = x
        rw [← h0]
        exact Fin.cons_self_tail x
      · intro y hy
        simp
    · rw [zero_mul]
      have : (Finset.univ.filter (fun x : Fin (n + 1 + 1) → Fin 6 → Fin 2 =>
          (Good x ∧ x 0 = b) ∧ x (Fin.succ 0) = a')) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hg, h0⟩, h1⟩
        rw [← Fin.cons_self_tail x, h0] at hg
        have := (Lcons n b _).mp hg
        exact h ⟨this.1, h1 ▸ this.2.1⟩
      rw [this]
      simp
  have hT0 : ∀ d : Fin (2 ^ 6), c 0 (finFunctionFinEquiv.symm d) = t0.getD d.val 0 := by
    intro d
    rw [L2]
    simp only [hV]
    exact h0 d
  have step {n : ℕ} {s t : List ℤ}
      (h : ∀ d : Fin (2 ^ 6), c n (finFunctionFinEquiv.symm d) = s.getD d.val 0)
      (hst : advances s t) (d : Fin (2 ^ 6)) :
      c (n + 1) (finFunctionFinEquiv.symm d) = t.getD d.val 0 := by
    rw [L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, h]
    exact hst d
  have hT1 := step (t := t1) hT0 (by unfold advances; decide +kernel)
  have hT2 := step (t := t2) hT1 (by unfold advances; decide +kernel)
  have hT3 := step (t := t3) hT2 (by unfold advances; decide +kernel)
  have hT4 := step (t := t4) hT3 (by unfold advances; decide +kernel)
  have hT5 := step (t := t5) hT4 (by unfold advances; decide +kernel)
  have hT6 := step (t := t6) hT5 (by unfold advances; decide +kernel)
  have hT7 := step (t := t7) hT6 (by unfold advances; decide +kernel)
  have hT8 := step (t := t8) hT7 (by unfold advances; decide +kernel)
  have hT9 := step (t := t9) hT8 (by unfold advances; decide +kernel)
  have hT10 := step (t := t10) hT9 (by unfold advances; decide +kernel)
  have hT11 := step (t := t11) hT10 (by unfold advances; decide +kernel)
  have hrec : ∀ (n : ℕ) (b : Fin 6 → Fin 2), (1 : ℤ) * c (n + 11) b + (-8 : ℤ) * c (n + 10) b + (-62 : ℤ) * c (n + 9) b + (78 : ℤ) * c (n + 8) b + (375 : ℤ) * c (n + 7) b + (-300 : ℤ) * c (n + 6) b + (-486 : ℤ) * c (n + 5) b + (385 : ℤ) * c (n + 4) b + (30 : ℤ) * c (n + 3) b + (-52 : ℤ) * c (n + 2) b + (2 : ℤ) * c (n + 1) b + (1 : ℤ) * c (n + 0) b = 0 := by
    intro n
    induction n with
    | zero =>
      intro b
      rw [← finFunctionFinEquiv.symm_apply_apply b]
      simp only [Nat.zero_add, hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10, hT11]
      exact hbase (finFunctionFinEquiv b)
    | succ n ih =>
      intro b
      show (1 : ℤ) * c (n + 11 + 1) b + (-8 : ℤ) * c (n + 10 + 1) b + (-62 : ℤ) * c (n + 9 + 1) b + (78 : ℤ) * c (n + 8 + 1) b + (375 : ℤ) * c (n + 7 + 1) b + (-300 : ℤ) * c (n + 6 + 1) b + (-486 : ℤ) * c (n + 5 + 1) b + (385 : ℤ) * c (n + 4 + 1) b + (30 : ℤ) * c (n + 3 + 1) b + (-52 : ℤ) * c (n + 2 + 1) b + (2 : ℤ) * c (n + 1 + 1) b + (1 : ℤ) * c (n + 0 + 1) b = 0
      rw [L3 (n + 11) b, L3 (n + 10) b, L3 (n + 9) b, L3 (n + 8) b, L3 (n + 7) b, L3 (n + 6) b, L3 (n + 5) b, L3 (n + 4) b, L3 (n + 3) b, L3 (n + 2) b, L3 (n + 1) b, L3 (n + 0) b]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun a' _ => ?_)
      have := ih a'
      generalize (if LineOK b ∧ BlockOK b a' then (1 : ℤ) else 0) = m
      linear_combination m * this
  have hA : ∀ n : ℕ, (1 : ℤ) * (a (n + 11 + 1) : ℤ) + (-8 : ℤ) * (a (n + 10 + 1) : ℤ) + (-62 : ℤ) * (a (n + 9 + 1) : ℤ) + (78 : ℤ) * (a (n + 8 + 1) : ℤ) + (375 : ℤ) * (a (n + 7 + 1) : ℤ) + (-300 : ℤ) * (a (n + 6 + 1) : ℤ) + (-486 : ℤ) * (a (n + 5 + 1) : ℤ) + (385 : ℤ) * (a (n + 4 + 1) : ℤ) + (30 : ℤ) * (a (n + 3 + 1) : ℤ) + (-52 : ℤ) * (a (n + 2 + 1) : ℤ) + (2 : ℤ) * (a (n + 1 + 1) : ℤ) + (1 : ℤ) * (a (n + 0 + 1) : ℤ) = 0 := by
    intro n
    rw [L1 (n + 11), L1 (n + 10), L1 (n + 9), L1 (n + 8), L1 (n + 7), L1 (n + 6), L1 (n + 5), L1 (n + 4), L1 (n + 3), L1 (n + 2), L1 (n + 1), L1 (n + 0)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun b _ => hrec n b)
  have total {n : ℕ} {s : List ℤ} {v : ℕ}
      (h : ∀ d : Fin (2 ^ 6), c n (finFunctionFinEquiv.symm d) = s.getD d.val 0)
      (hv : (∑ d : Fin (2 ^ 6), s.getD d.val 0) = v) : a (n + 1) = v := by
    apply Int.ofNat_injective
    change (a (n + 1) : ℤ) = ↑v
    rw [L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [h]
    exact hv
  have ha1 : a 1 = 21 := total hT0 (by decide +kernel)
  have ha2 : a 2 = 239 := total hT1 (by decide +kernel)
  have ha3 : a 3 = 2999 := total hT2 (by decide +kernel)
  have ha4 : a 4 = 36787 := total hT3 (by decide +kernel)
  have ha5 : a 5 = 454385 := total hT4 (by decide +kernel)
  have ha6 : a 6 = 5598861 := total hT5 (by decide +kernel)
  have ha7 : a 7 = 69050253 := total hT6 (by decide +kernel)
  have ha8 : a 8 = 851302029 := total hT7 (by decide +kernel)
  have ha9 : a 9 = 10496827403 := total hT8 (by decide +kernel)
  have ha10 : a 10 = 129422885699 := total hT9 (by decide +kernel)
  have ha11 : a 11 = 1595777230271 := total hT10 (by decide +kernel)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, f = fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) := ⟨_, rfl⟩
  have hfr : ∀ n : ℕ, (1 : ℚ) * f (n + 12) + (-8 : ℚ) * f (n + 11) + (-62 : ℚ) * f (n + 10) + (78 : ℚ) * f (n + 9) + (375 : ℚ) * f (n + 8) + (-300 : ℚ) * f (n + 7) + (-486 : ℚ) * f (n + 6) + (385 : ℚ) * f (n + 5) + (30 : ℚ) * f (n + 4) + (-52 : ℚ) * f (n + 3) + (2 : ℚ) * f (n + 2) + (1 : ℚ) * f (n + 1) = 0 := by
    intro n
    rw [hf]
    simp only [show ∀ k : ℕ, ¬ (n + (k + 1) = 0) from fun k => by omega, if_false]
    exact_mod_cast hA n
  unfold G
  rw [← hf]
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  have key : C (1 : ℚ) * (X ^ 0 * PowerSeries.mk f) + C (-8 : ℚ) * (X ^ 1 * PowerSeries.mk f) + C (-62 : ℚ) * (X ^ 2 * PowerSeries.mk f) + C (78 : ℚ) * (X ^ 3 * PowerSeries.mk f) + C (375 : ℚ) * (X ^ 4 * PowerSeries.mk f) + C (-300 : ℚ) * (X ^ 5 * PowerSeries.mk f) + C (-486 : ℚ) * (X ^ 6 * PowerSeries.mk f) + C (385 : ℚ) * (X ^ 7 * PowerSeries.mk f) + C (30 : ℚ) * (X ^ 8 * PowerSeries.mk f) + C (-52 : ℚ) * (X ^ 9 * PowerSeries.mk f) + C (2 : ℚ) * (X ^ 10 * PowerSeries.mk f) + C (1 : ℚ) * (X ^ 11 * PowerSeries.mk f) = C (21 : ℚ) * X ^ 1 + C (71 : ℚ) * X ^ 2 + C (-215 : ℚ) * X ^ 3 + C (-385 : ℚ) * X ^ 4 + C (668 : ℚ) * X ^ 5 + C (234 : ℚ) * X ^ 6 + C (-400 : ℚ) * X ^ 7 + C (9 : ℚ) * X ^ 8 + C (49 : ℚ) * X ^ 9 + C (-3 : ℚ) * X ^ 10 + C (-1 : ℚ) * X ^ 11 := by
    ext n
    simp only [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 12 with h | h
    · interval_cases n <;> norm_num [hf, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11]
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
      simp (disch := omega) only [if_pos, if_neg, Nat.reduceSubDiff, Nat.sub_zero]
      linear_combination hfr m
  simp only [map_neg, map_ofNat, map_one] at key
  linear_combination key
