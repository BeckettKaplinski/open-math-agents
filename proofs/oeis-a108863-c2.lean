import OMAStatements.S_oeis_a108863_c2

open scoped BigOperators

namespace OMA.P_oeis_a108863_c2

open OMA.S_oeis_a108863_c2

/-! ### Helper properties of `isBalancedPrefix` and `IsDyck` -/

private lemma isBalancedPrefix_append_shift (d h : ℕ) (p q : List Bool)
    (hp : isBalancedPrefix d p) :
    isBalancedPrefix (h + d) (p ++ q) ↔ isBalancedPrefix h q := by
  induction p generalizing d with
  | nil =>
    have hd : d = 0 := hp
    subst hd; simp
  | cons b p ih =>
    cases b with
    | true =>
      change isBalancedPrefix (h + d + 1) (p ++ q) ↔ _
      rw [show h + d + 1 = h + (d + 1) by omega]
      exact ih (d + 1) hp
    | false =>
      cases d with
      | zero => exact hp.elim
      | succ d =>
        change isBalancedPrefix (h + d) (p ++ q) ↔ _
        exact ih d hp

private lemma isBalancedPrefix_append_false_iff (h : ℕ) (p q : List Bool) (hp : IsDyck p) :
    isBalancedPrefix (h + 1) (p ++ false :: q) ↔ isBalancedPrefix h q := by
  have := isBalancedPrefix_append_shift 0 (h + 1) p (false :: q) hp
  rw [Nat.add_zero] at this
  exact this

private lemma isBalancedPrefix_split_aux :
    ∀ (m : ℕ) (w : List Bool), w.length ≤ m → ∀ (h : ℕ), isBalancedPrefix (h + 1) w →
      ∃ p q : List Bool, w = p ++ false :: q ∧ IsDyck p ∧ isBalancedPrefix h q := by
  intro m
  induction m with
  | zero =>
    intro w hw h hbal
    cases w with
    | nil => change h + 1 = 0 at hbal; omega
    | cons _ _ => simp at hw
  | succ m ih =>
    intro w hw h hbal
    cases w with
    | nil => change h + 1 = 0 at hbal; omega
    | cons b r =>
      cases b with
      | false => exact ⟨[], r, rfl, rfl, hbal⟩
      | true =>
        simp only [List.length_cons] at hw
        obtain ⟨p1, q1, hr, hp1, hq1⟩ := ih r (by omega) (h + 1) hbal
        have hq1_len : q1.length ≤ m := by
          have := congrArg List.length hr
          simp at this; omega
        obtain ⟨p2, q2, hq1eq, hp2, hq2⟩ := ih q1 hq1_len h hq1
        refine ⟨true :: p1 ++ false :: p2, q2, ?_, ?_, hq2⟩
        · simp [hr, hq1eq, List.append_assoc]
        · change isBalancedPrefix 1 (p1 ++ false :: p2)
          exact (isBalancedPrefix_append_false_iff 0 p1 p2 hp1).mpr hp2

private lemma isBalancedPrefix_split (h : ℕ) (w : List Bool)
    (hw : isBalancedPrefix (h + 1) w) :
    ∃ p q : List Bool, w = p ++ false :: q ∧ IsDyck p ∧ isBalancedPrefix h q :=
  isBalancedPrefix_split_aux w.length w le_rfl h hw

private lemma isBalancedPrefix_split_unique {p1 p2 q1 q2 : List Bool}
    (hp1 : IsDyck p1) (hp2 : IsDyck p2)
    (heq : p1 ++ false :: q1 = p2 ++ false :: q2) :
    p1 = p2 ∧ q1 = q2 := by
  have hno : ∀ (u v s : List Bool), IsDyck u → IsDyck v → u ++ false :: s ≠ v := by
    intro u v s hu hv h
    rw [← h] at hv
    have h0 : isBalancedPrefix (0 + 0) (u ++ false :: s) := hv
    exact (isBalancedPrefix_append_shift 0 0 u (false :: s) hu).mp h0
  rcases lt_trichotomy p1.length p2.length with hlt | hlen | hgt
  · exfalso
    have hsplit := List.append_eq_append_iff.mp heq
    rcases hsplit with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
    · cases s with
      | nil => have := congrArg List.length hs; simp at this; omega
      | cons b s' =>
        have hb : b = false := by
          have heq' : false :: q1 = b :: (s' ++ false :: q2) := by
            rw [hs] at heq
            simpa [List.append_assoc] using heq
          exact (List.cons.inj heq').1.symm
        subst hb
        exact hno p1 p2 s' hp1 hp2 hs.symm
    · have := congrArg List.length hs; simp at this; omega
  · have hsplit := List.append_eq_append_iff.mp heq
    rcases hsplit with ⟨s, hs, hrest⟩ | ⟨s, hs, hrest⟩
    · have : s = [] := by
        have := congrArg List.length hs; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp at hs hrest; exact ⟨hs.symm, hrest⟩
    · have : s = [] := by
        have := congrArg List.length hs; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp at hs hrest; exact ⟨hs, hrest.symm⟩
  · exfalso
    have hsplit := List.append_eq_append_iff.mp heq.symm
    rcases hsplit with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
    · cases s with
      | nil => have := congrArg List.length hs; simp at this; omega
      | cons b s' =>
        have hb : b = false := by
          have heq' : false :: q2 = b :: (s' ++ false :: q1) := by
            rw [hs] at heq
            simpa [List.append_assoc] using heq.symm
          exact (List.cons.inj heq').1.symm
        subst hb
        exact hno p2 p1 s' hp2 hp1 hs.symm
    · have := congrArg List.length hs; simp at this; omega

private lemma isBalancedPrefix_len_parity (h : ℕ) (w : List Bool)
    (hw : isBalancedPrefix h w) :
    ∃ m : ℕ, w.length = 2 * m + h := by
  induction w generalizing h with
  | nil =>
    have hh : h = 0 := hw
    exact ⟨0, by simp [hh]⟩
  | cons b r ih =>
    cases b with
    | true =>
      obtain ⟨m, hm⟩ := ih (h + 1) hw
      exact ⟨m + 1, by simp only [List.length_cons, hm]; omega⟩
    | false =>
      cases h with
      | zero => exact hw.elim
      | succ h =>
        obtain ⟨m, hm⟩ := ih h hw
        exact ⟨m, by simp only [List.length_cons, hm]; omega⟩

private lemma isBalancedPrefix_not_endsTrue (h : ℕ) (w : List Bool)
    (hw : isBalancedPrefix h w) :
    w.getLast? ≠ some true := by
  induction w generalizing h with
  | nil => simp
  | cons b r ih =>
    cases r with
    | nil =>
      cases b with
      | true => change h + 1 = 0 at hw; omega
      | false => simp
    | cons c s =>
      have hlast : (b :: c :: s).getLast? = (c :: s).getLast? := rfl
      rw [hlast]
      cases b with
      | true => exact ih (h + 1) hw
      | false =>
        cases h with
        | zero => exact hw.elim
        | succ h => exact ih h hw

/-! ### Helper properties of `countUUUD` -/

private lemma countUUUD_append_of_not_endsTrue_aux :
    ∀ (m : ℕ) (p : List Bool), p.length ≤ m → p.getLast? ≠ some true →
      ∀ q : List Bool, countUUUD (p ++ q) = countUUUD p + countUUUD q := by
  intro m
  induction m with
  | zero =>
    intro p hp _ q
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [countUUUD]
  | succ m ih =>
    intro p hp hlast q
    match p with
    | [] => simp [countUUUD]
    | [true] => exact (hlast rfl).elim
    | [false] => simp [countUUUD]
    | false :: r =>
      have hlr : r.getLast? ≠ some true := by
        cases r with
        | nil => simp
        | cons _ _ => exact hlast
      simp only [List.length_cons] at hp
      have := ih r (by omega) hlr q
      change countUUUD (r ++ q) = countUUUD r + countUUUD q
      exact this
    | true :: false :: r =>
      have hlr : r.getLast? ≠ some true := by
        cases r with
        | nil => simp
        | cons _ _ => exact hlast
      simp only [List.length_cons] at hp
      have := ih r (by omega) hlr q
      simpa [countUUUD] using this
    | true :: true :: [] => exact (hlast rfl).elim
    | true :: true :: false :: r =>
      have hlr : r.getLast? ≠ some true := by
        cases r with
        | nil => simp
        | cons _ _ => exact hlast
      simp only [List.length_cons] at hp
      have := ih r (by omega) hlr q
      simpa [countUUUD] using this
    | true :: true :: true :: [] => exact (hlast rfl).elim
    | true :: true :: true :: false :: r =>
      have hlr : r.getLast? ≠ some true := by
        cases r with
        | nil => simp
        | cons _ _ => exact hlast
      simp only [List.length_cons] at hp
      have := ih r (by omega) hlr q
      change countUUUD (r ++ q) + 1 = countUUUD r + 1 + countUUUD q
      omega
    | true :: true :: true :: true :: r =>
      simp only [List.length_cons] at hp
      have hlr : (true :: true :: true :: r).getLast? ≠ some true := hlast
      have := ih (true :: true :: true :: r) (by simp; omega) hlr q
      change countUUUD (true :: true :: true :: (r ++ q)) =
        countUUUD (true :: true :: true :: r) + countUUUD q
      simpa [List.cons_append] using this

private lemma countUUUD_append_of_isDyck (p q : List Bool) (hp : IsDyck p) :
    countUUUD (p ++ q) = countUUUD p + countUUUD q :=
  countUUUD_append_of_not_endsTrue_aux p.length p le_rfl
    (isBalancedPrefix_not_endsTrue 0 p hp) q

private lemma countUUUD_repTrue_false (k : ℕ) (r : List Bool) :
    countUUUD (List.replicate (k + 3) true ++ false :: r) = countUUUD r + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hrep : List.replicate (k + 1 + 3) true = true :: List.replicate (k + 3) true := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, List.replicate_succ]
    have h4 : ∃ s, List.replicate (k + 3) true = true :: true :: true :: s :=
      ⟨List.replicate k true, by
        rw [show k + 3 = k + 1 + 1 + 1 by omega]
        simp [List.replicate_succ]⟩
    obtain ⟨s, hs⟩ := h4
    rw [hrep]
    have : countUUUD (true :: (List.replicate (k + 3) true ++ false :: r)) =
        countUUUD (List.replicate (k + 3) true ++ false :: r) := by
      rw [hs]; rfl
    rw [List.cons_append, this, ih]

private lemma leading_true_split (w : List Bool) (hw : IsDyck w) (hne : w ≠ []) :
    ∃ (j : ℕ) (r : List Bool), 1 ≤ j ∧ w = List.replicate j true ++ false :: r ∧
      isBalancedPrefix (j - 1) r := by
  have haux : ∀ (u : List Bool) (h : ℕ), 1 ≤ h → isBalancedPrefix h u →
      ∃ (j : ℕ) (r : List Bool), u = List.replicate j true ++ false :: r ∧
        isBalancedPrefix (h + j - 1) r := by
    intro u
    induction u with
    | nil =>
      intro h hh hu
      change h = 0 at hu; omega
    | cons b u ih =>
      intro h hh hu
      cases b with
      | false =>
        cases h with
        | zero => omega
        | succ h => exact ⟨0, u, rfl, by change isBalancedPrefix h u at hu; simpa using hu⟩
      | true =>
        obtain ⟨j, r, heq, hr⟩ := ih (h + 1) (by omega) hu
        refine ⟨j + 1, r, ?_, ?_⟩
        · simp [List.replicate_succ, heq]
        · rw [show h + (j + 1) - 1 = h + 1 + j - 1 by omega]; exact hr
  cases w with
  | nil => exact (hne rfl).elim
  | cons b u =>
    cases b with
    | false => exact hw.elim
    | true =>
      obtain ⟨j, r, heq, hr⟩ := haux u 1 le_rfl hw
      exact ⟨j + 1, r, by omega, by simp [List.replicate_succ, heq], by simpa using hr⟩

private lemma leading_true_split_unique {j1 j2 : ℕ} {r1 r2 : List Bool}
    (h : List.replicate j1 true ++ false :: r1 = List.replicate j2 true ++ false :: r2) :
    j1 = j2 ∧ r1 = r2 := by
  induction j1 generalizing j2 with
  | zero =>
    cases j2 with
    | zero => simpa using h
    | succ j2 => simp [List.replicate_succ] at h
  | succ j1 ih =>
    cases j2 with
    | zero => simp [List.replicate_succ] at h
    | succ j2 =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hj, hr⟩ := ih h
      exact ⟨by omega, hr⟩

/-! ### Finite cardinalities of balanced words -/

private lemma finite_list_len (m : ℕ) (P : List Bool → Prop) :
    Finite {w : List Bool // w.length = m ∧ P w} := by
  let f : {w : List Bool // w.length = m ∧ P w} → (Fin m → Bool) :=
    fun ⟨w, hw, _⟩ i => w.get (i.cast hw.symm)
  have hf : Function.Injective f := by
    rintro ⟨w1, hw1, _⟩ ⟨w2, hw2, _⟩ h
    apply Subtype.ext
    apply List.ext_get (hw1.trans hw2.symm)
    intro i hi1 hi2
    have := congrFun h ⟨i, by omega⟩
    exact this
  exact Finite.of_injective f hf

private lemma card_ofFn_eq_list (m : ℕ) (P : List Bool → Prop) :
    Nat.card {w : Fin m → Bool // P (List.ofFn w)} =
      Nat.card {w : List Bool // w.length = m ∧ P w} := by
  refine Nat.card_congr
    { toFun := fun ⟨w, hw⟩ => ⟨List.ofFn w, List.length_ofFn, hw⟩
      invFun := fun ⟨l, hl, hp⟩ => ⟨fun i => l.get (i.cast hl.symm), by
        have hEq : List.ofFn (fun i : Fin m => l.get (i.cast hl.symm)) = l := by
          apply List.ext_get (by simp [hl])
          intro i hi1 hi2
          simp
        rwa [hEq]⟩
      left_inv := fun ⟨w, _⟩ => by apply Subtype.ext; ext i; simp
      right_inv := fun ⟨l, hl, _⟩ => by
        apply Subtype.ext
        apply List.ext_get (by simp [hl])
        intro i hi1 hi2
        simp }

private noncomputable def F0 (k n : ℕ) : ℕ :=
  Nat.card {w : List Bool // w.length = 2 * n + k ∧ isBalancedPrefix k w ∧ countUUUD w = 0}

private noncomputable def D0 (n : ℕ) : ℕ := F0 0 n

private noncomputable def F1 (k n : ℕ) : ℕ :=
  Nat.card {w : List Bool // w.length = 2 * n + k ∧ isBalancedPrefix k w ∧ countUUUD w = 1}

private noncomputable def D1 (n : ℕ) : ℕ := F1 0 n

private lemma a_eq_D1 (n : ℕ) : a n = (D1 n : ℤ) := by
  unfold a D1 F1
  have := card_ofFn_eq_list (2 * n) (fun w => IsDyck w ∧ countUUUD w = 1)
  have hEq : {w : List Bool // w.length = 2 * n ∧ IsDyck w ∧ countUUUD w = 1} =
      {w : List Bool // w.length = 2 * n + 0 ∧ isBalancedPrefix 0 w ∧ countUUUD w = 1} := by
    simp [IsDyck]
  exact_mod_cast (this.trans (congrArg (fun S => Nat.card S) hEq))

private lemma finite_F0 (k n : ℕ) :
    Finite {w : List Bool // w.length = 2 * n + k ∧ isBalancedPrefix k w ∧ countUUUD w = 0} :=
  finite_list_len (2 * n + k) _

private lemma finite_F1 (k n : ℕ) :
    Finite {w : List Bool // w.length = 2 * n + k ∧ isBalancedPrefix k w ∧ countUUUD w = 1} :=
  finite_list_len (2 * n + k) _

private lemma F0_succ (k n : ℕ) :
    F0 (k + 1) n = ∑ i ∈ Finset.range (n + 1), D0 i * F0 k (n - i) := by
  let S := {w : List Bool // w.length = 2 * n + (k + 1) ∧ isBalancedPrefix (k + 1) w ∧ countUUUD w = 0}
  let Idx := Σ i : Fin (n + 1),
    {p : List Bool // p.length = 2 * i.val ∧ IsDyck p ∧ countUUUD p = 0} ×
    {q : List Bool // q.length = 2 * (n - i.val) + k ∧ isBalancedPrefix k q ∧ countUUUD q = 0}
  let f : Idx → S := fun ⟨i, ⟨p, hpl, hpd, hpc⟩, ⟨q, hql, hqb, hqc⟩⟩ =>
    ⟨p ++ false :: q,
      by simp [hpl, hql]; omega,
      (isBalancedPrefix_append_false_iff k p q hpd).mpr hqb,
      by rw [countUUUD_append_of_isDyck p (false :: q) hpd, hpc]; simpa [countUUUD] using hqc⟩
  have heq : Nat.card Idx = Nat.card S := by
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · rintro ⟨i1, ⟨p1, hp1l, hp1d, _⟩, ⟨q1, _, _, _⟩⟩
             ⟨i2, ⟨p2, hp2l, hp2d, _⟩, ⟨q2, _, _, _⟩⟩ hfeq
      have hlist : p1 ++ false :: q1 = p2 ++ false :: q2 := congrArg Subtype.val hfeq
      obtain ⟨hp, hq⟩ := isBalancedPrefix_split_unique hp1d hp2d hlist
      have hi : i1 = i2 := Fin.ext (by have := congrArg List.length hp; omega)
      subst hi; subst hp; subst hq; rfl
    · rintro ⟨w, hwl, hwb, hwc⟩
      obtain ⟨p, q, rfl, hpd, hqb⟩ := isBalancedPrefix_split k w hwb
      obtain ⟨m1, hm1⟩ := isBalancedPrefix_len_parity 0 p hpd
      obtain ⟨m2, hm2⟩ := isBalancedPrefix_len_parity k q hqb
      have hlen : p.length + q.length + 1 = 2 * n + (k + 1) := by
        have h' := hwl; simp only [List.length_append, List.length_cons] at h'; omega
      have hql : q.length = 2 * (n - m1) + k := by omega
      have hadd : countUUUD p + countUUUD q = 0 := by
        have := countUUUD_append_of_isDyck p (false :: q) hpd
        simpa [countUUUD] using this.symm.trans hwc
      refine ⟨⟨⟨m1, by omega⟩, ⟨p, by omega, hpd, by omega⟩, ⟨q, hql, hqb, by omega⟩⟩, rfl⟩
  have : ∀ i : Fin (n + 1), Finite
      ({p : List Bool // p.length = 2 * i.val ∧ IsDyck p ∧ countUUUD p = 0} ×
       {q : List Bool // q.length = 2 * (n - i.val) + k ∧ isBalancedPrefix k q ∧ countUUUD q = 0}) :=
    fun i => by
      have := finite_list_len (2 * i.val) (fun p => IsDyck p ∧ countUUUD p = 0)
      have := finite_list_len (2 * (n - i.val) + k) (fun q => isBalancedPrefix k q ∧ countUUUD q = 0)
      infer_instance
  unfold F0
  rw [← heq, Nat.card_sigma]
  simp only [Nat.card_prod]
  exact Fin.sum_univ_eq_sum_range (fun i => D0 i * F0 k (n - i)) (n + 1)

private lemma F1_one (n : ℕ) :
    F1 1 n = ∑ i ∈ Finset.range (n + 1), (D1 i * D0 (n - i) + D0 i * D1 (n - i)) := by
  let S := {w : List Bool // w.length = 2 * n + 1 ∧ isBalancedPrefix 1 w ∧ countUUUD w = 1}
  let Idx1 := Σ i : Fin (n + 1),
    {p : List Bool // p.length = 2 * i.val ∧ IsDyck p ∧ countUUUD p = 1} ×
    {q : List Bool // q.length = 2 * (n - i.val) ∧ IsDyck q ∧ countUUUD q = 0}
  let Idx2 := Σ i : Fin (n + 1),
    {p : List Bool // p.length = 2 * i.val ∧ IsDyck p ∧ countUUUD p = 0} ×
    {q : List Bool // q.length = 2 * (n - i.val) ∧ IsDyck q ∧ countUUUD q = 1}
  let f : Idx1 ⊕ Idx2 → S := fun
    | Sum.inl ⟨i, ⟨p, hpl, hpd, hpc⟩, ⟨q, hql, hqb, hqc⟩⟩ =>
      ⟨p ++ false :: q, by simp [hpl, hql]; omega,
        (isBalancedPrefix_append_false_iff 0 p q hpd).mpr hqb,
        by rw [countUUUD_append_of_isDyck p (false :: q) hpd, hpc]; simp [countUUUD] at hqc ⊢; omega⟩
    | Sum.inr ⟨i, ⟨p, hpl, hpd, hpc⟩, ⟨q, hql, hqb, hqc⟩⟩ =>
      ⟨p ++ false :: q, by simp [hpl, hql]; omega,
        (isBalancedPrefix_append_false_iff 0 p q hpd).mpr hqb,
        by rw [countUUUD_append_of_isDyck p (false :: q) hpd, hpc]; simp [countUUUD] at hqc ⊢; omega⟩
  have heq : Nat.card (Idx1 ⊕ Idx2) = Nat.card S := by
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · rintro (⟨i1, ⟨p1, hp1l, hp1d, hp1c⟩, ⟨q1, _, _, _⟩⟩ |
              ⟨i1, ⟨p1, hp1l, hp1d, hp1c⟩, ⟨q1, _, _, _⟩⟩)
             (⟨i2, ⟨p2, hp2l, hp2d, hp2c⟩, ⟨q2, _, _, _⟩⟩ |
              ⟨i2, ⟨p2, hp2l, hp2d, hp2c⟩, ⟨q2, _, _, _⟩⟩) hfeq
      · obtain ⟨hp, hq⟩ := isBalancedPrefix_split_unique hp1d hp2d (congrArg Subtype.val hfeq)
        have hi : i1 = i2 := Fin.ext (by have := congrArg List.length hp; omega)
        subst hi; subst hp; subst hq; rfl
      · obtain ⟨hp, _⟩ := isBalancedPrefix_split_unique hp1d hp2d (congrArg Subtype.val hfeq)
        subst hp; omega
      · obtain ⟨hp, _⟩ := isBalancedPrefix_split_unique hp1d hp2d (congrArg Subtype.val hfeq)
        subst hp; omega
      · obtain ⟨hp, hq⟩ := isBalancedPrefix_split_unique hp1d hp2d (congrArg Subtype.val hfeq)
        have hi : i1 = i2 := Fin.ext (by have := congrArg List.length hp; omega)
        subst hi; subst hp; subst hq; rfl
    · rintro ⟨w, hwl, hwb, hwc⟩
      obtain ⟨p, q, rfl, hpd, hqb⟩ := isBalancedPrefix_split 0 w hwb
      obtain ⟨m1, hm1⟩ := isBalancedPrefix_len_parity 0 p hpd
      obtain ⟨m2, hm2⟩ := isBalancedPrefix_len_parity 0 q hqb
      have hlen : p.length + q.length + 1 = 2 * n + 1 := by
        have h' := hwl; simp only [List.length_append, List.length_cons] at h'; omega
      have hadd : countUUUD p + countUUUD q = 1 := by
        have := countUUUD_append_of_isDyck p (false :: q) hpd
        simpa [countUUUD] using this.symm.trans hwc
      by_cases hp1 : countUUUD p = 1
      · exact ⟨Sum.inl ⟨⟨m1, by omega⟩, ⟨p, by dsimp only; omega, hpd, hp1⟩, ⟨q, by dsimp only; omega, hqb, by omega⟩⟩, rfl⟩
      · exact ⟨Sum.inr ⟨⟨m1, by omega⟩, ⟨p, by dsimp only; omega, hpd, by omega⟩, ⟨q, by dsimp only; omega, hqb, by omega⟩⟩, rfl⟩
  have : ∀ i : Fin (n + 1), Finite
      ({p : List Bool // p.length = 2 * i.val ∧ IsDyck p ∧ countUUUD p = 1} ×
       {q : List Bool // q.length = 2 * (n - i.val) ∧ IsDyck q ∧ countUUUD q = 0}) :=
    fun i => by
      have := finite_list_len (2 * i.val) (fun p => IsDyck p ∧ countUUUD p = 1)
      have := finite_list_len (2 * (n - i.val)) (fun q => IsDyck q ∧ countUUUD q = 0)
      infer_instance
  have : ∀ i : Fin (n + 1), Finite
      ({p : List Bool // p.length = 2 * i.val ∧ IsDyck p ∧ countUUUD p = 0} ×
       {q : List Bool // q.length = 2 * (n - i.val) ∧ IsDyck q ∧ countUUUD q = 1}) :=
    fun i => by
      have := finite_list_len (2 * i.val) (fun p => IsDyck p ∧ countUUUD p = 0)
      have := finite_list_len (2 * (n - i.val)) (fun q => IsDyck q ∧ countUUUD q = 1)
      infer_instance
  have : Finite Idx1 := Finite.instSigma
  have : Finite Idx2 := Finite.instSigma
  unfold F1
  rw [← heq, Nat.card_sum, Nat.card_sigma, Nat.card_sigma]
  simp only [Nat.card_prod]
  rw [← Finset.sum_add_distrib]
  exact Fin.sum_univ_eq_sum_range (fun i => D1 i * D0 (n - i) + D0 i * D1 (n - i)) (n + 1)

private lemma D0_zero : D0 0 = 1 := by
  unfold D0 F0
  have hsub : Unique {w : List Bool // w.length = 0 ∧ isBalancedPrefix 0 w ∧ countUUUD w = 0} :=
    { default := ⟨[], rfl, rfl, rfl⟩
      uniq := fun ⟨w, hl, _, _⟩ => Subtype.ext (List.eq_nil_of_length_eq_zero hl) }
  exact Nat.card_unique

private lemma D0_one : D0 1 = 1 := by
  unfold D0 F0
  have hsub : Unique {w : List Bool // w.length = 2 ∧ isBalancedPrefix 0 w ∧ countUUUD w = 0} :=
    { default := ⟨[true, false], rfl, rfl, rfl⟩
      uniq := fun ⟨w, hl, hb, _⟩ => by
        apply Subtype.ext
        match w with
        | [true, false] => rfl
        | [true, true] => exact (Nat.succ_ne_zero 1 hb).elim
        | [false, _] => exact hb.elim
        | [] => simp at hl
        | [_] => simp at hl
        | _ :: _ :: _ :: _ => simp at hl }
  exact Nat.card_unique

private lemma D0_add_two (n : ℕ) : D0 (n + 2) = D0 (n + 1) + F0 1 n := by
  let S := {w : List Bool // w.length = 2 * (n + 2) ∧ IsDyck w ∧ countUUUD w = 0}
  let S1 := {r : List Bool // r.length = 2 * (n + 1) ∧ IsDyck r ∧ countUUUD r = 0}
  let S2 := {r : List Bool // r.length = 2 * n + 1 ∧ isBalancedPrefix 1 r ∧ countUUUD r = 0}
  let f : S1 ⊕ S2 → S := fun
    | Sum.inl ⟨r, hl, hb, hc⟩ => ⟨true :: false :: r, by simp [hl]; omega, hb, hc⟩
    | Sum.inr ⟨r, hl, hb, hc⟩ => ⟨true :: true :: false :: r, by simp [hl]; omega, hb, hc⟩
  have heq : Nat.card (S1 ⊕ S2) = Nat.card S := by
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · rintro (⟨r1, _, _, _⟩ | ⟨r1, _, _, _⟩) (⟨r2, _, _, _⟩ | ⟨r2, _, _, _⟩) h
      · dsimp only [f] at h
        have hv := congrArg Subtype.val h
        simp only [List.cons.injEq, true_and] at hv; subst hv; rfl
      · dsimp only [f] at h
        have hv := congrArg Subtype.val h
        simp at hv
      · dsimp only [f] at h
        have hv := congrArg Subtype.val h
        simp at hv
      · dsimp only [f] at h
        have hv := congrArg Subtype.val h
        simp only [List.cons.injEq, true_and] at hv; subst hv; rfl
    · rintro ⟨w, hl, hb, hc⟩
      have hne : w ≠ [] := by rintro rfl; simp at hl
      obtain ⟨j, r, hj, rfl, hr⟩ := leading_true_split w hb hne
      have hj_le : j ≤ 2 := by
        by_contra hgt
        have h3 : j = (j - 3) + 3 := by omega
        rw [h3, countUUUD_repTrue_false] at hc
        omega
      interval_cases j
      · exact ⟨Sum.inl ⟨r, by simp [List.replicate] at hl; omega, hr, by simpa [List.replicate, countUUUD] using hc⟩, rfl⟩
      · exact ⟨Sum.inr ⟨r, by simp [List.replicate] at hl; omega, hr, by simpa [List.replicate, countUUUD] using hc⟩, rfl⟩
  have : Finite S1 := finite_list_len _ _
  have : Finite S2 := finite_list_len _ _
  unfold D0 F0
  rw [show Nat.card {w : List Bool // w.length = 2 * (n + 2) + 0 ∧ isBalancedPrefix 0 w ∧ countUUUD w = 0} = Nat.card S by simp [S, IsDyck]]
  rw [← heq, Nat.card_sum]
  simp [S1, S2, IsDyck]

private lemma D0_eq_motzkin (n : ℕ) : (D0 n : ℤ) = motzkin n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [D0_zero, motzkin]
    | 1 => simp [D0_one, motzkin]
    | n + 2 =>
      rw [D0_add_two n, F0_succ 0 n]
      push_cast
      rw [ih (n + 1) (by omega)]
      have hsum : ∑ i ∈ Finset.range (n + 1), (D0 i : ℤ) * (D0 (n - i) : ℤ) =
          ∑ i : Fin (n + 1), motzkin i.val * motzkin (n - i.val) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih i.val (by omega), ih (n - i.val) (by omega)]
      have hm : motzkin (n + 2) = motzkin (n + 1) + ∑ i : Fin (n + 1), motzkin i.val * motzkin (n - i.val) := by
        conv_lhs => unfold motzkin
        simp
      have hf0 : ∀ x : ℕ, (F0 0 x : ℤ) = (D0 x : ℤ) := fun _ => rfl
      simp_rw [hf0]
      linarith [hsum, hm]

private lemma D1_lt_three (n : ℕ) (hn : n < 3) : D1 n = 0 := by
  unfold D1 F1
  have hE : IsEmpty {w : List Bool // w.length = 2 * n + 0 ∧ isBalancedPrefix 0 w ∧ countUUUD w = 1} := by
    refine ⟨fun ⟨w, hl, hb, hc⟩ => ?_⟩
    have hge : ∀ u : List Bool, 1 ≤ countUUUD u → 4 ≤ u.length := by
      intro u hu
      match u with
      | [] => simp [countUUUD] at hu
      | [_] => simp [countUUUD] at hu
      | [_, _] => simp [countUUUD] at hu
      | [_, _, _] => simp [countUUUD] at hu
      | _ :: _ :: _ :: _ :: _ => simp
    have h4 := hge w (by omega)
    have h5 : w.length = 2 * n := by omega
    by_cases h2 : n ≤ 1
    · omega
    · have hn2 : n = 2 := by omega
      have hlen4 : w.length = 4 := by omega
      match w with
      | [true, true, true, false] => exact Nat.succ_ne_zero 1 hb
      | [a, b, c, d] =>
        cases a <;> cases b <;> cases c <;> cases d <;> simp [countUUUD, isBalancedPrefix] at hc hb
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen4
  exact Nat.card_of_isEmpty

private lemma isBalancedPrefix_repTrue (t h : ℕ) (r : List Bool) :
    isBalancedPrefix h (List.replicate t true ++ r) ↔ isBalancedPrefix (h + t) r := by
  induction t generalizing h with
  | zero => simp
  | succ t ih =>
    simp only [List.replicate_succ, List.cons_append]
    change isBalancedPrefix (h + 1) (List.replicate t true ++ r) ↔ _
    rw [ih (h + 1), show h + 1 + t = h + (t + 1) by omega]

private lemma D1_rec (n : ℕ) (hn : 3 ≤ n) :
    D1 n = D1 (n - 1) + F1 1 (n - 2) + ∑ j ∈ Finset.Ico 3 (n + 1), F0 (j - 1) (n - j) := by
  let S := {w : List Bool // w.length = 2 * n ∧ IsDyck w ∧ countUUUD w = 1}
  let S1 := {r : List Bool // r.length = 2 * (n - 1) ∧ IsDyck r ∧ countUUUD r = 1}
  let S2 := {r : List Bool // r.length = 2 * (n - 2) + 1 ∧ isBalancedPrefix 1 r ∧ countUUUD r = 1}
  let S3 := Σ j : {j : ℕ // j ∈ Finset.Ico 3 (n + 1)},
    {r : List Bool // r.length = 2 * (n - j.val) + (j.val - 1) ∧ isBalancedPrefix (j.val - 1) r ∧ countUUUD r = 0}
  let f : (S1 ⊕ S2) ⊕ S3 → S := fun
    | Sum.inl (Sum.inl ⟨r, hl, hb, hc⟩) => ⟨true :: false :: r, by simp [hl]; omega, hb, hc⟩
    | Sum.inl (Sum.inr ⟨r, hl, hb, hc⟩) => ⟨true :: true :: false :: r, by simp [hl]; omega, hb, hc⟩
    | Sum.inr ⟨⟨j, hj⟩, ⟨r, hl, hb, hc⟩⟩ =>
      have hj' := Finset.mem_Ico.mp hj
      ⟨List.replicate j true ++ false :: r,
        by simp [hl]; omega,
        by
          change isBalancedPrefix 0 (List.replicate j true ++ false :: r)
          rw [isBalancedPrefix_repTrue j 0 (false :: r), Nat.zero_add]
          have hjeq : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hjeq]
          exact hb,
        by
          have h3 : j = (j - 3) + 3 := by omega
          rw [h3, countUUUD_repTrue_false, hc]⟩
  have heq : Nat.card ((S1 ⊕ S2) ⊕ S3) = Nat.card S := by
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · rintro ((⟨r1, _, _, _⟩ | ⟨r1, _, _, _⟩) | ⟨⟨j1, hj1⟩, ⟨r1, _, _, _⟩⟩)
             ((⟨r2, _, _, _⟩ | ⟨r2, _, _, _⟩) | ⟨⟨j2, hj2⟩, ⟨r2, _, _, _⟩⟩) h
      · dsimp only [f] at h
        have hv := congrArg Subtype.val h
        simp only [List.cons.injEq, true_and] at hv; subst hv; rfl
      · dsimp only [f] at h
        have hv := congrArg Subtype.val h
        simp at hv
      · dsimp only [f] at h
        have hj2' := Finset.mem_Ico.mp hj2
        have hlist := congrArg Subtype.val h
        change List.replicate 1 true ++ false :: _ = List.replicate j2 true ++ false :: _ at hlist
        have := (leading_true_split_unique hlist).1; omega
      · dsimp only [f] at h
        have hv := congrArg Subtype.val h
        simp at hv
      · dsimp only [f] at h
        have hv := congrArg Subtype.val h
        simp only [List.cons.injEq, true_and] at hv; subst hv; rfl
      · dsimp only [f] at h
        have hj2' := Finset.mem_Ico.mp hj2
        have hlist := congrArg Subtype.val h
        change List.replicate 2 true ++ false :: _ = List.replicate j2 true ++ false :: _ at hlist
        have := (leading_true_split_unique hlist).1; omega
      · dsimp only [f] at h
        have hj1' := Finset.mem_Ico.mp hj1
        have hlist := congrArg Subtype.val h
        change List.replicate j1 true ++ false :: _ = List.replicate 1 true ++ false :: _ at hlist
        have := (leading_true_split_unique hlist).1; omega
      · dsimp only [f] at h
        have hj1' := Finset.mem_Ico.mp hj1
        have hlist := congrArg Subtype.val h
        change List.replicate j1 true ++ false :: _ = List.replicate 2 true ++ false :: _ at hlist
        have := (leading_true_split_unique hlist).1; omega
      · dsimp only [f] at h
        have hlist := congrArg Subtype.val h
        have ⟨hj, hr⟩ := leading_true_split_unique hlist
        subst hj; subst hr; rfl
    · rintro ⟨w, hl, hb, hc⟩
      have hne : w ≠ [] := by rintro rfl; simp at hl; omega
      obtain ⟨j, r, hj, rfl, hr⟩ := leading_true_split w hb hne
      have hlen : j + r.length + 1 = 2 * n := by
        have h' := hl; simp only [List.length_append, List.length_replicate, List.length_cons] at h'; omega
      by_cases h1 : j = 1
      · subst h1
        exact ⟨Sum.inl (Sum.inl ⟨r, by omega, hr, by simpa [List.replicate, countUUUD] using hc⟩), rfl⟩
      · by_cases h2 : j = 2
        · subst h2
          exact ⟨Sum.inl (Sum.inr ⟨r, by omega, hr, by simpa [List.replicate, countUUUD] using hc⟩), rfl⟩
        · have h3 : 3 ≤ j := by omega
          have hjn : j ≤ n := by
            obtain ⟨m, hm⟩ := isBalancedPrefix_len_parity (j - 1) r hr
            omega
          have hcr : countUUUD r = 0 := by
            have hj3 : j = (j - 3) + 3 := by omega
            rw [hj3, countUUUD_repTrue_false] at hc; omega
          have hrm : r.length = 2 * (n - j) + (j - 1) := by
            obtain ⟨m, hm⟩ := isBalancedPrefix_len_parity (j - 1) r hr
            omega
          exact ⟨Sum.inr ⟨⟨j, Finset.mem_Ico.mpr ⟨h3, by omega⟩⟩, ⟨r, hrm, hr, hcr⟩⟩, rfl⟩
  have : Finite S1 := finite_list_len _ _
  have : Finite S2 := finite_list_len _ _
  have : ∀ j : {j : ℕ // j ∈ Finset.Ico 3 (n + 1)},
      Finite {r : List Bool // r.length = 2 * (n - j.val) + (j.val - 1) ∧
        isBalancedPrefix (j.val - 1) r ∧ countUUUD r = 0} :=
    fun _ => finite_list_len _ _
  have : Finite S3 := Finite.instSigma
  unfold D1 F1
  rw [show Nat.card {w : List Bool // w.length = 2 * n + 0 ∧ isBalancedPrefix 0 w ∧ countUUUD w = 1} = Nat.card S by simp [S, IsDyck]]
  rw [← heq, Nat.card_sum, Nat.card_sum, Nat.card_sigma]
  have hS3 : ∑ j : {j : ℕ // j ∈ Finset.Ico 3 (n + 1)}, F0 (j.val - 1) (n - j.val) =
      ∑ j ∈ Finset.Ico 3 (n + 1), F0 (j - 1) (n - j) :=
    Finset.sum_attach (Finset.Ico 3 (n + 1)) (fun j => F0 (j - 1) (n - j))
  exact by
    change Nat.card S1 + Nat.card S2 + ∑ j : {j : ℕ // j ∈ Finset.Ico 3 (n + 1)}, F0 (j.val - 1) (n - j.val) = _
    rw [hS3]; simp [S1, S2, IsDyck]

/-! ### Power series identities -/

private lemma coeff_mul_range (f g : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

private lemma coeff_X_mul_zero (f : PowerSeries ℤ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [coeff_mul_range]
  simp [PowerSeries.coeff_X]

private lemma coeff_X_mul_succ (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [coeff_mul_range]
  rw [Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro i _ hi
    simp [PowerSeries.coeff_X, hi]
  · intro h; simp at h

private lemma coeff_pow_eq_zero_of_lt (f : PowerSeries ℤ) (hf : PowerSeries.coeff 0 f = 0)
    (j n : ℕ) (h : n < j) : PowerSeries.coeff n (f ^ j) = 0 := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    rw [pow_succ', coeff_mul_range]
    refine Finset.sum_eq_zero fun i hi => ?_
    cases i with
    | zero => simp [hf]
    | succ i =>
      simp only [Finset.mem_range] at hi
      rw [ih (n - (i + 1)) (by omega), mul_zero]

private lemma F0_series (k : ℕ) :
    PowerSeries.mk (fun n => (F0 k n : ℤ)) = M ^ (k + 1) := by
  induction k with
  | zero =>
    ext n
    rw [show (0 + 1 : ℕ) = 1 from rfl, pow_one, PowerSeries.coeff_mk, M, PowerSeries.coeff_mk]
    exact D0_eq_motzkin n
  | succ k ih =>
    ext n
    rw [pow_succ', coeff_mul_range, PowerSeries.coeff_mk, F0_succ k n]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show PowerSeries.coeff i M = (D0 i : ℤ) by simp [M, D0_eq_motzkin],
      ← ih, PowerSeries.coeff_mk]

private lemma M_eq : M = 1 + t + t ^ 2 := by
  have ht : t = PowerSeries.X * M := rfl
  ext n
  match n with
  | 0 => simp [M, t, motzkin]
  | 1 =>
    have h2 : PowerSeries.coeff 1 (t ^ 2) = 0 :=
      coeff_pow_eq_zero_of_lt t (coeff_X_mul_zero M) 2 1 (by omega)
    have h1 : PowerSeries.coeff 1 t = motzkin 0 := by
      rw [ht, coeff_X_mul_succ, M, PowerSeries.coeff_mk]
    simp only [map_add, M, PowerSeries.coeff_mk, h1, h2, PowerSeries.coeff_one]
    simp [motzkin]
  | n + 2 =>
    have h1 : PowerSeries.coeff (n + 2) t = motzkin (n + 1) := by
      rw [ht, coeff_X_mul_succ, M, PowerSeries.coeff_mk]
    have h2 : PowerSeries.coeff (n + 2) (t ^ 2) =
        ∑ i ∈ Finset.range (n + 1), motzkin i * motzkin (n - i) := by
      rw [show t ^ 2 = PowerSeries.X * (PowerSeries.X * (M * M)) by rw [ht]; ring,
        coeff_X_mul_succ, coeff_X_mul_succ, coeff_mul_range]
      simp [M, PowerSeries.coeff_mk]
    have hm : motzkin (n + 2) = motzkin (n + 1) +
        ∑ i ∈ Finset.range (n + 1), motzkin i * motzkin (n - i) := by
      conv_lhs => unfold motzkin
      simp only [Nat.add_sub_cancel]
      rw [Fin.sum_univ_eq_sum_range (fun i => motzkin i * motzkin (n - i)) (n + 1)]
    simp only [map_add, PowerSeries.coeff_one, if_neg (by omega : n + 2 ≠ 0),
      h1, h2, M, PowerSeries.coeff_mk, hm, zero_add]

private lemma A_eq_D1_mk : A = PowerSeries.mk (fun n => (D1 n : ℤ)) := by
  ext n; simp [A, PowerSeries.coeff_mk, a_eq_D1]

private lemma F1_one_series :
    PowerSeries.mk (fun n => (F1 1 n : ℤ)) = 2 * M * A := by
  ext n
  rw [PowerSeries.coeff_mk, F1_one n]
  rw [show 2 * M * A = M * A + A * M by ring, map_add,
    coeff_mul_range, coeff_mul_range, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show PowerSeries.coeff i M = (D0 i : ℤ) by simp [M, D0_eq_motzkin],
    show PowerSeries.coeff (n - i) M = (D0 (n - i) : ℤ) by simp [M, D0_eq_motzkin],
    A_eq_D1_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  ring

private lemma coeff_t_pow (j n : ℕ) (hj1 : 1 ≤ j) (h : j ≤ n) :
    PowerSeries.coeff n (t ^ j) = (F0 (j - 1) (n - j) : ℤ) := by
  have hpow : t ^ j = PowerSeries.X ^ j * M ^ j := by
    change (PowerSeries.X * M) ^ j = _; rw [mul_pow]
  have hx : ∀ (r k : ℕ) (f : PowerSeries ℤ),
      PowerSeries.coeff (k + r) (PowerSeries.X ^ r * f) = PowerSeries.coeff k f := by
    intro r
    induction r with
    | zero => intro k f; simp
    | succ r ih =>
      intro k f
      rw [pow_succ', mul_assoc, show k + (r + 1) = (k + r) + 1 by omega,
        coeff_X_mul_succ, ih k f]
  have hMpow : M ^ j = PowerSeries.mk (fun k => (F0 (j - 1) k : ℤ)) := by
    rw [F0_series (j - 1), show j - 1 + 1 = j by omega]
  rw [hpow]
  have h1 := hx j (n - j) (M ^ j)
  rw [show n - j + j = n by omega] at h1
  rw [h1, hMpow, PowerSeries.coeff_mk]

private lemma A_linear :
    (1 - t) * (A * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * M)) = t ^ 3 := by
  set B : PowerSeries ℤ := PowerSeries.mk (fun n => ∑ j ∈ Finset.Ico 3 (n + 1), (F0 (j - 1) (n - j) : ℤ))
  have hAB : A * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * M) = B := by
    ext n
    have hX : PowerSeries.coeff n (A * PowerSeries.X) = if n = 0 then 0 else (D1 (n - 1) : ℤ) := by
      rw [mul_comm]
      cases n with
      | zero => simp [coeff_X_mul_zero]
      | succ m => simp [A_eq_D1_mk]
    have hX2 : PowerSeries.coeff n (A * (2 * PowerSeries.X ^ 2 * M)) =
        if n < 2 then 0 else (F1 1 (n - 2) : ℤ) := by
      rw [show A * (2 * PowerSeries.X ^ 2 * M) = PowerSeries.X * (PowerSeries.X * (2 * M * A)) by ring]
      match n with
      | 0 => simp [coeff_X_mul_zero]
      | 1 => simp [coeff_X_mul_zero]
      | m + 2 =>
        simp only [show ¬ m + 2 < 2 by omega, ↓reduceIte, coeff_X_mul_succ, ← F1_one_series,
          PowerSeries.coeff_mk, Nat.add_sub_cancel]
    have hL : PowerSeries.coeff n (A * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * M)) =
        (D1 n : ℤ) - PowerSeries.coeff n (A * PowerSeries.X) -
          PowerSeries.coeff n (A * (2 * PowerSeries.X ^ 2 * M)) := by
      rw [show A * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * M) =
        A - A * PowerSeries.X - A * (2 * PowerSeries.X ^ 2 * M) by ring]
      simp [A_eq_D1_mk]
    rw [hL, hX, hX2]
    simp only [B, PowerSeries.coeff_mk]
    by_cases h3 : n < 3
    · have hempty : Finset.Ico 3 (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      have h0 : D1 n = 0 := D1_lt_three n h3
      have h1 : n = 0 ∨ D1 (n - 1) = 0 := by
        by_cases hn0 : n = 0
        · exact Or.inl hn0
        · exact Or.inr (D1_lt_three (n - 1) (by omega))
      have h2 : n < 2 ∨ F1 1 (n - 2) = 0 := by
        by_cases hn2 : n < 2
        · exact Or.inl hn2
        · right
          have hn2eq : n = 2 := by omega
          subst hn2eq; simp [F1_one, D1_lt_three]
      simp only [h0, Nat.cast_zero]
      split_ifs <;> rcases h1 with rfl | h1' <;> rcases h2 with h2' | h2' <;> simp_all
    · have hn3 : 3 ≤ n := by omega
      simp only [show n ≠ 0 by omega, ↓reduceIte, show ¬ n < 2 by omega]
      have hrec := D1_rec n hn3
      linarith [hrec]
  rw [hAB]
  ext n
  have hS : ∀ (N : ℕ), 3 ≤ N →
      (1 - t) * (∑ j ∈ Finset.Ico 3 (N + 1), t ^ j) = t ^ 3 - t ^ (N + 1) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rw [show Finset.Ico 3 (3 + 1) = {3} by decide]; simp; ring
    | succ N hN ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 3 ≤ N + 1), mul_add, ih]
      ring
  have hB_eq : ∀ m : ℕ, m ≤ n →
      PowerSeries.coeff m B = PowerSeries.coeff m (∑ j ∈ Finset.Ico 3 (n + 1), t ^ j) := by
    intro m hm
    simp only [B, PowerSeries.coeff_mk, map_sum]
    have hsub : Finset.Ico 3 (m + 1) ⊆ Finset.Ico 3 (n + 1) :=
      Finset.Ico_subset_Ico_right (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_Ico.mp hj
      exact (coeff_t_pow j m (by omega) (by omega)).symm
    · intro j hj1 hj2
      have := Finset.mem_Ico.mp hj1
      have hgt : m < j := by
        by_contra hle; exact hj2 (Finset.mem_Ico.mpr ⟨this.1, by omega⟩)
      exact coeff_pow_eq_zero_of_lt t (coeff_X_mul_zero M) j m hgt
  by_cases hn3 : n < 3
  · have hB0 : ∀ m : ℕ, m ≤ n → PowerSeries.coeff m B = 0 := fun m hm => by
      simp only [B, PowerSeries.coeff_mk, Finset.Ico_eq_empty (by omega : ¬ 3 < m + 1),
        Finset.sum_empty]
    rw [coeff_pow_eq_zero_of_lt t (coeff_X_mul_zero M) 3 n hn3]
    rw [sub_mul, one_mul, map_sub, hB0 n le_rfl, zero_sub, neg_eq_zero,
      coeff_mul_range]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [hB0 (n - i) (by omega), mul_zero]
  · have h3 : 3 ≤ n := by omega
    set S := ∑ j ∈ Finset.Ico 3 (n + 1), t ^ j
    have hcongr : PowerSeries.coeff n ((1 - t) * B) = PowerSeries.coeff n ((1 - t) * S) := by
      rw [coeff_mul_range, coeff_mul_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [hB_eq (n - i) (by omega)]
    rw [hcongr, hS n h3, map_sub,
      coeff_pow_eq_zero_of_lt t (coeff_X_mul_zero M) (n + 1) n (by omega), sub_zero]

end OMA.P_oeis_a108863_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a108863_c2.main := by
  open OMA.P_oeis_a108863_c2 in
  open OMA.S_oeis_a108863_c2 in
  have h1 := A_linear
  have hM : M = 1 + t + t ^ 2 := M_eq
  have ht : t = PowerSeries.X * M := rfl
  have hMt : M * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * M) = (1 - t) * (1 + t) := by
    have : M * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * M) = M - t - 2 * t ^ 2 := by
      rw [ht]; ring
    rw [this, hM]; ring
  have h2 := congrArg (fun p => M * p) h1
  have h3 : A * (1 - t) ^ 2 * (1 + t) = t ^ 3 * M := by
    linear_combination h2 - A * (1 - t) * hMt
  rw [h3, hM]
