import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1

-- Higher-genus h = 1 Zieve conjecture (Sub 4, 4 <= W2, 4 <= V2 -- H4: x1 = y1 = t >= 4 bigW2 regime (D1_tge4_bigW2))
-- Credit: @pokemonlover1234
--
-- Proves H4 of the 4-way split reduction H4.R1.H3.R1.H4.R1: x1 = y1 = t >= 4 bigW2 regime (D1_tge4_bigW2).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_inv {m : ℕ} (p : Perm (Fin m)) : (ext0 p)⁻¹ = ext0 p⁻¹ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]

private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]

private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this

private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_cons_add_singleton (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ s) + {b} = (b ::ₘ s) + {a} := by
  rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma dvd_le_of_pos {g x : ℕ} (hx : 0 < x) (hdvd : g ∣ x) : g ≤ x :=
  Nat.le_of_dvd hx hdvd

private lemma multiset_sub_replicate {m : Multiset ℕ} {v k : ℕ} (hk : k ≤ m.count v) :
    ∃ r : Multiset ℕ, m = Multiset.replicate k v + r := by
  induction k generalizing m with
  | zero => exact ⟨m, by simp⟩
  | succ k ih =>
    have hvm : v ∈ m := Multiset.count_pos.mp (by omega)
    have hk' : k ≤ (m.erase v).count v := by
      rw [Multiset.count_erase_self]; omega
    rcases ih hk' with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [Multiset.replicate_succ, Multiset.cons_add, ← hr, Multiset.cons_erase hvm]

private lemma multiset_gcd_eq_one_of_mem_two_odd {m : Multiset ℕ}
    (h2 : 2 ∈ m) {u : ℕ} (hu : u ∈ m) (hodd : Odd u) : m.gcd = 1 := by
  have hd2 : m.gcd ∣ 2 := Multiset.gcd_dvd h2
  have hdu : m.gcd ∣ u := Multiset.gcd_dvd hu
  have hle2 : m.gcd ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hne0 : m.gcd ≠ 0 := by
    intro h0; rw [h0] at hd2; exact absurd (zero_dvd_iff.mp hd2) (by decide)
  have hne2 : m.gcd ≠ 2 := by
    intro h2eq; rw [h2eq] at hdu
    rcases hodd with ⟨t, rfl⟩
    rcases hdu with ⟨r, hr⟩
    omega
  omega

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

/-- If every element of `m` equals `k`, then `m = Multiset.replicate m.card k`. -/
private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2, 3}`. -/
private lemma multiset_card_sum_123 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m.card = m.count 1 + m.count 2 + m.count 3 ∧
    m.sum = m.count 1 + 2 * m.count 2 + 3 * m.count 3 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxpos : 0 < x := hpos x (Multiset.mem_cons_self _ _)
    have hxle : x ≤ 3 := hle3 x (Multiset.mem_cons_self _ _)
    have ⟨hcard, hsum⟩ := ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hle3 y (Multiset.mem_cons_of_mem hy))
    have hx123 : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx123 with rfl | rfl | rfl <;>
      simp <;> omega

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2}`. -/
private lemma multiset_card_sum_12 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle2 : ∀ x ∈ m, x ≤ 2) :
    m.card = m.count 1 + m.count 2 ∧
    m.sum = m.count 1 + 2 * m.count 2 := by
  have ⟨hc, hs⟩ := multiset_card_sum_123 hpos (fun x hx => le_trans (hle2 x hx) (by omega))
  have hc3 : m.count 3 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hle2 3 h; omega)
  omega

/-- Cardinality and sum decomposition for a multiset supported on `{2, 3, 4}`. -/
private lemma multiset_card_sum_234 {m : Multiset ℕ}
    (hge2 : ∀ x ∈ m, 2 ≤ x) (hle4 : ∀ x ∈ m, x ≤ 4) :
    m.card = m.count 2 + m.count 3 + m.count 4 ∧
    m.sum = 2 * m.count 2 + 3 * m.count 3 + 4 * m.count 4 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxge : 2 ≤ x := hge2 x (Multiset.mem_cons_self _ _)
    have hxle : x ≤ 4 := hle4 x (Multiset.mem_cons_self _ _)
    have ⟨hcard, hsum⟩ := ih (fun y hy => hge2 y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hle4 y (Multiset.mem_cons_of_mem hy))
    have hx234 : x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases hx234 with rfl | rfl | rfl <;>
      simp <;> omega

/-- Decompose a multiset supported on `{2, 3}` into replicates. -/
private lemma exists_first_in_range (P : ℕ → Prop) [DecidablePred P] {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : P hi) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k ∧ (lo < k → ¬ P (k - 1)) := by
  induction hi with
  | zero => exact ⟨0, by omega, le_rfl, hhi, by omega⟩
  | succ m ih =>
    by_cases hlt : lo ≤ m
    · by_cases hm : P m
      · rcases ih hlt hm with ⟨k, h1, h2, h3, h4⟩
        exact ⟨k, h1, by omega, h3, h4⟩
      · exact ⟨m + 1, by omega, le_rfl, hhi, fun _ => by simpa using hm⟩
    · exact ⟨m + 1, by omega, le_rfl, hhi, by omega⟩

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma transitive_iff_xy {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔
      ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({x, y} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]
        have hz : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz
        rw [hz]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    · exact Subgroup.closure_mono (by
        intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto)
  simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive, heq]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma oL_eq_of_fullCycleType_singleton {m : ℕ} {p : Perm (Fin m)}
    (hp : fullCycleType p = {m}) (u : Fin m) : oL p u = m := by
  have hpos : 0 < m := Fin.pos u
  by_cases hm1 : m = 1
  · subst hm1
    have hpu : p u = u := Subsingleton.elim _ _
    exact (oL_eq_one_iff p u).mpr hpu
  · have h2 : 2 ≤ m := by omega
    have hct : p.cycleType = {m} := by
      have h1 : ∀ k ∈ p.cycleType, 2 ≤ k := fun k hk => two_le_of_mem_cycleType hk
      have hsub : p.cycleType ≤ fullCycleType p := by simp [fullCycleType]
      rw [hp] at hsub
      rcases Multiset.le_singleton.mp hsub with h0 | hfull
      · exfalso
        have hsum : (fullCycleType p).sum = m := by rw [hp]; simp
        have hcard : (fullCycleType p).card = 1 := by rw [hp]; simp
        simp only [fullCycleType, h0, zero_add, Multiset.sum_zero, Nat.sub_zero,
          Multiset.card_replicate] at hcard
        omega
      · exact hfull
    have hsupp : p.support.card = m := by
      rw [← sum_cycleType, hct]; simp
    have hsu : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    have hne : p u ≠ u := mem_support.mp (hsu ▸ Finset.mem_univ u)
    have hcyc : p.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
    have horb : orbSet p u = Finset.univ := by
      ext x
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ Finset.mem_univ x))
    simp [oL, horb]

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (oL_eq_one_iff p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (oL_eq_one_iff p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (oL_eq_one_iff p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (oL_eq_one_iff p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [oL_eq_card_cycleOf hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [oL_eq_card_cycleOf hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [oL_of_sameCycle hsc, hov]), hov⟩

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    oL p u ∈ fullCycleType p := by
  classical
  rw [← Multiset.count_pos]
  have h1 := mul_count_fullCycleType p (oL p u)
  have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
  have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
    Finset.card_pos.mpr ⟨u, hmem⟩
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma permSum_glue_alg {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
  intro i₁ i₂ j₁ j₂
  have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      simp only [Perm.mul_apply, permSum_inl]
      by_cases ha : a = u₁
      · subst ha
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂
        rw [h1, h2]; exact (permSum_inr y₁ y₂ u₂).symm
      · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        have hne3 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
          ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
        have hne4 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inl]
    | inr b =>
      simp only [Perm.mul_apply, permSum_inr]
      by_cases hb : b = u₂
      · subst hb
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂
        rw [h1, h2]; exact (permSum_inl y₁ y₂ u₁).symm
      · have hne1 : finSumFinEquiv (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne2 : finSumFinEquiv (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne3 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne4 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
          hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inr]
  calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
      = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
    _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
    _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
    _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]

private lemma permSum_glue_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
  intro i₁ i₂ j₁ j₂
  have hxyz' := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  rw [transitive_iff_yz hxyz']
  set y' := permSum y₁ y₂ * swap i₁ i₂
  set z' := permSum z₁ z₂
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
  have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
    intro a b hab
    have hsc : y'.SameCycle a b := by
      by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
      · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
        have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
        have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1)
        exact h1.symm.trans h2
      · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
        · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
          have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
          have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2)
          exact h1.symm.trans h2
        · exact (sameCycle_mul_swap_other (permSum y₁ y₂) ha1 ha2).mpr hab
    rcases hsc with ⟨k, hk⟩
    exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
  have hreach_inl : ∀ a b : Fin d₁,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl b) := by
    intro a b
    have h1 := (transitive_iff_yz hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inl z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_yz hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inr z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hbridge : ∃ g ∈ G, g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)) := by
    refine ⟨y', hy'_mem, ?_⟩
    change permSum y₁ y₂ (swap i₁ i₂ i₁) = finSumFinEquiv (Sum.inr (y₂ u₂))
    rw [swap_apply_left, permSum_inr]
  intro p q
  obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
  cases sp with
  | inl a =>
    cases sq with
    | inl b => exact hreach_inl a b
    | inr b =>
      rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
      exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl,
          heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩

private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

/-- A genus-0 multi-tree realization `(x, y, z)` on `Fin d` possessing a dart `u`
    incident to a white cycle of length `w` and a black cycle of length `v`. -/
private def HasMultiTreeEdgeAt (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma edgeAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d' b c w v := by
  subst h; exact ht

private lemma edgeAt_symm {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d c b v w := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · rw [oL_inv, hzu]
  · rw [oL_inv, hyu]

/-- Transitivity of 2-vertex edge gluing `(x₁ ⊕ x₂, (y₁ ⊕ y₂) τ, τ (z₁ ⊕ z₂))`. -/
private lemma glue_2edge_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let e₁ := finSumFinEquiv (Sum.inl u₁)
    let e₂ := finSumFinEquiv (Sum.inr u₂)
    let τ := swap e₁ e₂
    Transitive (permSum x₁ x₂) (permSum y₁ y₂ * τ) (τ * permSum z₁ z₂) := by
  intro e₁ e₂ τ
  let x' : Perm (Fin (d₁ + d₂)) := permSum x₁ x₂
  let y' : Perm (Fin (d₁ + d₂)) := permSum y₁ y₂ * τ
  let z' : Perm (Fin (d₁ + d₂)) := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  rw [transitive_iff_xy hxyz']
  let H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d₁ + d₂))))
  have hx'H : x' ∈ H := Subgroup.subset_closure (Set.mem_insert x' _)
  have hy'H : y' ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'))
  have hdisj : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
  have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inl ⟨1, by rw [zpow_one]; exact permSum_inl y₁ y₂ u₁⟩)
  have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
    hsc_e1_e2.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inr ⟨1, by rw [zpow_one]; exact permSum_inr y₁ y₂ u₂⟩))
  rcases hsc_e1_y1u1 with ⟨k₁, hk₁⟩
  rcases hsc_e2_y2u2 with ⟨k₂, hk₂⟩
  rcases hsc_e1_e2 with ⟨km, hkm⟩
  -- Left half: P₁ i := ∃ g ∈ H, g e₁ = inl i
  let P₁ : Fin d₁ → Prop := fun i => ∃ g ∈ H, g e₁ = finSumFinEquiv (Sum.inl i)
  have hP1_u1 : P₁ u₁ := ⟨1, H.one_mem, rfl⟩
  have hP1_all : ∀ i : Fin d₁, P₁ i := by
    let K₁ : Subgroup (Perm (Fin d₁)) := {
      carrier := { g₁ | ∀ i, P₁ i ↔ P₁ (g₁ i) }
      mul_mem' := fun ha hb i => (hb i).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha i => by
        have := (ha (a⁻¹ i)).symm
        simpa using this
    }
    have hle₁ : Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))) ≤ K₁ := by
      rw [Subgroup.closure_le]
      intro g₁ hg₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁
      rcases hg₁ with hg₁ | hg₁
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgi, permSum_inl]⟩
        · rintro ⟨g, hg, hgi⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgi]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i))) = _
          rw [permSum_inv, permSum_inl, perm_inv_apply]
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact ⟨y' ^ k₁, Subgroup.zpow_mem H hy'H k₁, hk₁⟩
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inl i))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact hP1_u1
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inl, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro i
    rcases ((transitive_iff_xy hxyz₁).mp htr₁) u₁ i with ⟨g₁, hg₁, hgi⟩
    exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1
  -- Right half: P₂ j := ∃ g ∈ H, g e₂ = inr j
  let P₂ : Fin d₂ → Prop := fun j => ∃ g ∈ H, g e₂ = finSumFinEquiv (Sum.inr j)
  have hP2_u2 : P₂ u₂ := ⟨1, H.one_mem, rfl⟩
  have hP2_all : ∀ j : Fin d₂, P₂ j := by
    let K₂ : Subgroup (Perm (Fin d₂)) := {
      carrier := { g₂ | ∀ j, P₂ j ↔ P₂ (g₂ j) }
      mul_mem' := fun ha hb j => (hb j).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha j => by
        have := (ha (a⁻¹ j)).symm
        simpa using this
    }
    have hle₂ : Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))) ≤ K₂ := by
      rw [Subgroup.closure_le]
      intro g₂ hg₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₂
      rcases hg₂ with hg₂ | hg₂
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgj, permSum_inr]⟩
        · rintro ⟨g, hg, hgj⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgj]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j))) = _
          rw [permSum_inv, permSum_inr, perm_inv_apply]
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact ⟨y' ^ k₂, Subgroup.zpow_mem H hy'H k₂, hk₂⟩
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inr j))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inr]
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact hP2_u2
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inr, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro j
    rcases ((transitive_iff_xy hxyz₂).mp htr₂) u₂ j with ⟨g₂, hg₂, hgj⟩
    exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2
  -- Every vertex is reachable from e₁
  have hfrom_e1 : ∀ v : Fin (d₁ + d₂), ∃ g ∈ H, g e₁ = v := by
    intro v
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    cases s with
    | inl i => exact hP1_all i
    | inr j =>
      rcases hP2_all j with ⟨g, hg, hgj⟩
      refine ⟨g * y' ^ km, H.mul_mem hg (Subgroup.zpow_mem H hy'H km), ?_⟩
      rw [Perm.mul_apply, hkm, hgj]
  intro a b
  rcases hfrom_e1 a with ⟨ga, hga, hgae⟩
  rcases hfrom_e1 b with ⟨gb, hgb, hgbe⟩
  refine ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), ?_⟩
  rw [Perm.mul_apply, ← hgae, perm_inv_apply, hgbe]

/-- Case 1 of `universal_multiTree_edgeAt`: `w = 1` and `2 ≤ v`. -/
private lemma edgeAt_of_w_eq_one {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hf3 : 3 ≤ b_rem.card + c_rem.card + 1)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 1 + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hbr_ne : b_rem ≠ 0 := by
    intro h0; subst h0; simp at hbsum; omega
  have hd_pos : 1 ≤ d := by omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      (by simp) hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · omega
    · simp only [Multiset.sum_cons]; omega
    · rw [hgcd, one_mul, hcard_sub]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  have hlift := lift_opB hxyz₀ htr₀ u₁
  rcases hlift with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} :=
          multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Case 3a of `universal_multiTree_edgeAt`: `2 ≤ w`, `2 ≤ v`, and every element of `b_rem` is `1`. -/
private lemma edgeAt_of_all_ones_left {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (hall1 : ∀ x ∈ b_rem, x = 1) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  have hgcd : ((w ::ₘ b_rem) + (v ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_eq : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      (by simp) (by simp)
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · simp only [Multiset.sum_cons]; exact hbsum
    · simp only [Multiset.sum_cons]; exact hcsum
    · rw [hgcd, one_mul, hcard_eq]; exact hle
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀, hu₀⟩
  have hex : ∃ u : Fin d, z.SameCycle u₀ u ∧ oL y u = w := by
    by_contra hnone
    push Not at hnone
    have hy_fix : ∀ u : Fin d, z.SameCycle u₀ u → y u = u := by
      intro u hsc
      have hmem : oL y u ∈ w ::ₘ b_rem := hfy ▸ oL_mem_fullCycleType y u
      rcases Multiset.mem_cons.mp hmem with heq | hbr
      · exact absurd heq (hnone u hsc)
      · exact (oL_eq_one_iff y u).mp (hall1 _ hbr)
    -- The z-orbit of u₀ is closed under y and z, hence equals Fin d by transitivity
    let K : Subgroup (Perm (Fin d)) := {
      carrier := { g | ∀ u, z.SameCycle u₀ u ↔ z.SameCycle u₀ (g u) }
      mul_mem' := fun ha hb u => (hb u).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha u => by have := (ha (a⁻¹ u)).symm; simpa using this
    }
    have hleK : Subgroup.closure ({y, z} : Set (Perm (Fin d))) ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · rw [hg]; intro u
        constructor
        · intro hsc; rw [hy_fix u hsc]; exact hsc
        · intro hsc
          have hyu_fix := hy_fix (y u) hsc
          have : y u = u := y.injective hyu_fix
          rwa [this] at hsc
      · rw [hg]; intro u
        constructor
        · intro hsc; exact hsc.trans ⟨1, by simp⟩
        · intro hsc; exact hsc.trans ⟨-1, by simp⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew, hew⟩
    rcases ((transitive_iff_yz hxyz).mp htr) u₀ ew with ⟨g, hg, hge⟩
    have hsc_ew : z.SameCycle u₀ ew := hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀)
    have h1_ew : oL y ew = 1 := (oL_eq_one_iff y ew).mpr (hy_fix ew hsc_ew)
    omega
  rcases hex with ⟨u, hsc, hyu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, by rw [← oL_of_sameCycle hsc, hu₀]⟩

/-- Case 3c of `universal_multiTree_edgeAt`: `w = 2`, `v = 2`, `1 ∈ b_rem`, `c_rem ≠ 0`, `f ≥ 4`. -/
private lemma edgeAt_of_two_two {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf4 : 4 ≤ b_rem.card + c_rem.card + 1)
    (hcr_ne : c_rem ≠ 0) (h1b : 1 ∈ b_rem)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 := by
  let b_sub := b_rem.erase 1
  have hb_eq : 1 ::ₘ b_sub = b_rem := Multiset.cons_erase h1b
  have hb_card : b_sub.card + 1 = b_rem.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      (by simp) hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; omega
    · omega
    · rw [hgcd, one_mul, hcard0]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← oL_of_sameCycle hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (oL_eq_one_iff y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard0]
  -- Step 1: lift_opW at u₁ increases y-cycle 1 -> 2, adds black leaf 1 at dart 0
  have hW := lift_opW hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := ext0 x₀ * swap (y₀ u₁).succ 0
  let y₁ := ext0 y₀ * swap u₁.succ 0
  let z₁ := ext0 z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by omega
    rw [hrep, hinc] at hfx₁
    have hcancel : fullCycleType x₁ + {b_rem.card + c_rem.card - 1} =
        ((b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card - 1} := by
      calc fullCycleType x₁ + {b_rem.card + c_rem.card - 1}
          = ((b_rem.card + c_rem.card - 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := hfx₁
        _ = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ b_sub := by
    change fullCycleType y₁ + {oL y₀ u₁} = fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁
    rw [hoL_y1, hfy₀] at hfy₁
    have hcancel : fullCycleType y₁ + {1} = (2 ::ₘ b_sub) + {1} := by
      calc fullCycleType y₁ + {1} = (1 ::ₘ b_sub) + {2} := hfy₁
        _ = (2 ::ₘ b_sub) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ c_rem := by
    change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
    rw [hfz₁, hfz₀, multiset_add_singleton]
  have hy1_apply0 : y₁ 0 = u₁.succ := by
    simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ, hy1_fix]
  have hoL_x1_y10 : oL x₁ (y₁ 0) = b_rem.card + c_rem.card := by
    rw [hy1_apply0]
    have hx1_eq : x₁ = ext0 x₀ * swap u₁.succ 0 := by simp only [x₁, hy1_fix]
    rw [hx1_eq, oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ u₁),
      ext0_oL_succ, ext0_oL_zero]
    rw [hy1_fix] at hoL_x1
    omega
  -- Step 2: lift_opB at dart 0 increases z-cycle 1 -> 2, adds white leaf 1, preserves y-cycle 2 at 0.succ
  have hB := lift_opB hxyz₁ htr₁ 0
  rcases hB with ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _, _, _, _, hz2_same, hy2_pres⟩
  let x₂ := ext0 x₁ * swap (y₁ 0).succ 0
  let y₂ := ext0 y₁
  let z₂ := swap (0 : Fin (d - 2 + 1)).succ 0 * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₂ + {oL x₁ (y₁ 0)} = fullCycleType x₁ + {oL x₁ (y₁ 0) + 1} at hfx₂
    rw [hoL_x1_y10, hfx₁_eq] at hfx₂
    have hcancel : fullCycleType x₂ + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType x₂ + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₂
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ b_rem := by
    change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂
    rw [hfy₂, hfy₁_eq, ← hb_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ c_rem := by
    change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
    rw [hz1_0, hfz₁_eq] at hfz₂
    have hcancel : fullCycleType z₂ + {1} = (2 ::ₘ c_rem) + {1} := by
      calc fullCycleType z₂ + {1} = (1 ::ₘ c_rem) + {2} := hfz₂
        _ = (2 ::ₘ c_rem) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hoL_y2 : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hy2_pres 0).1
    rw [this, hy1_0, hoL_y1]
  have hoL_z2 : oL z₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hz2_same 0 (SameCycle.refl z₁ 0)).1
    rw [this, hz1_0]
  have hdim : d - 2 + 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx₂_eq

/-- Universal Multi-Tree Marked-Edge Theorem: every genus-0 multi-tree profile `(w :: b_rem, v :: c_rem)`
    with `f = |b_rem| + |c_rem| + 1 ≥ 3`, `w + v ≥ 3`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization containing a dart of white degree `w` and black degree `v`. -/
private lemma universal_multiTree_edgeAt :
    ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
    3 ≤ b_rem.card + c_rem.card + 1 →
    1 ≤ w → 1 ≤ v → 3 ≤ w + v →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    b_rem.card + c_rem.card + 1 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hw_one : w = 1
    · subst hw_one
      exact edgeAt_of_w_eq_one (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm)
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; omega
    have hbr_ne : b_rem ≠ 0 := multiset_ne_zero_of_mem hx_big_mem
    have hcr_ne : c_rem ≠ 0 := multiset_ne_zero_of_mem hy_big_mem
    -- Since both b_rem and c_rem contain an element ≥ 2, and one contains 1, f ≥ 4
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := by omega
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        omega
      · have hne : y_big ≠ 1 := by omega
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · -- Case 3b / 3c: s ≥ 1
      by_cases hwv5 : 5 ≤ w + v
      · -- Case 3b: peel a parallel digon on the marked edge via lift_opA
        have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
            (by omega) (by omega) (by omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := lift_opA hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * ext0 y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (ext0 z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
          have hcancel : fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
          ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega
      · -- Case 3c: w = 2 and v = 2
        have hw_eq2 : w = 2 := by omega
        have hv_eq2 : v = 2 := by omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by omega))
    · -- Case 3d: pure tree (s = 0, d = f ≥ 4), peel a leaf off an unmarked vertex ≥ 2
      have hdf : d = b_rem.card + c_rem.card + 1 := by omega
      -- Helper for peeling 1 ∈ b_rem off y_big ∈ c_rem (≥ 2) via lift_opB
      have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
          2 ≤ w' → 2 ≤ v' → 4 ≤ br.card + cr.card + 1 →
          d = br.card + cr.card + 1 →
          (∀ x ∈ br, 0 < x) → (∀ y ∈ cr, 0 < y) →
          w' + br.sum = d → v' + cr.sum = d →
          1 ∈ br → (∃ y ∈ cr, 2 ≤ y) →
          HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
        intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb, hyb_mem, hyb2⟩
        let br_sub := br.erase 1
        let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
        have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
        have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
        have hbr_card : br_sub.card + 1 = br.card := by
          have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; omega
        have hcr_card : cr_sub.card = cr.card := by
          have := congrArg Multiset.card hcr_eq
          simp only [cr_sub, Multiset.card_cons] at this ⊢; omega
        have hbr_sum : 1 + br_sub.sum = br.sum := by
          have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; omega
        have hcr_sum : cr_sub.sum + 1 = cr.sum := by
          have := congrArg Multiset.sum hcr_eq
          simp only [cr_sub, Multiset.sum_cons] at this ⊢; omega
        -- Every pure tree with w' ≥ 2, v' ≥ 2 contains a leaf in br_sub ∨ cr_sub
        have h1_sub : 1 ∈ br_sub ∨ 1 ∈ cr_sub := by
          by_contra hno1
          push Not at hno1
          have hge2_sum : ∀ {s : Multiset ℕ}, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t iht =>
              simp only [Multiset.card_cons, Multiset.sum_cons]
              have ha := hs a (Multiset.mem_cons_self _ _)
              have ht := iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
              omega
          have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
            have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
            have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
            omega)
          have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
            have hyp : 0 < y := by
              rcases Multiset.mem_cons.mp hy with rfl | hy2
              · omega
              · exact hcr' y (Multiset.mem_of_mem_erase hy2)
            have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
            omega)
          omega
        have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
          apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
            · omega
            · exact hcr' y (Multiset.mem_of_mem_erase hy2)
          · omega
          · omega
          · omega
          · exact h1_sub
        rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
        have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
          simp only [Multiset.card_cons]; omega
        have hfx0_sing : fullCycleType x₀ = {d - 1} := by
          rw [hfx₀, hcard0, Nat.sub_self, Multiset.replicate_zero]; rfl
        have hfz0_form : fullCycleType z₀ = oL z₀ u_edge ::ₘ (yb - 1) ::ₘ (cr.erase yb) := by
          rw [hzu, hfz₀]
        rcases exists_other_elem_of_fullCycleType z₀ u_edge hfz0_form with ⟨u₀, hnot_sc, hu₀⟩
        have hoL_x0 : oL x₀ (y₀ u₀) = d - 1 := oL_eq_of_fullCycleType_singleton hfx0_sing (y₀ u₀)
        have hB := lift_opB hxyz₀ htr₀ u₀
        rcases hB with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, _, _, hz1_other, _, hy1_pres⟩
        have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) = {d} := by
          rw [hoL_x0, hfx0_sing] at hfx₁
          have hinc : d - 1 + 1 = d := by omega
          have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
            calc fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1}
                = {d - 1} + {d - 1 + 1} := hfx₁
              _ = {d} + {d - 1} := by rw [hinc, add_comm]
          exact add_right_cancel hcancel
        have hfy_eq : fullCycleType (ext0 y₀) = w' ::ₘ br := by
          rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
        have hfz_eq : fullCycleType (swap u₀.succ 0 * ext0 z₀) = v' ::ₘ cr := by
          rw [hu₀, hfz₀, show yb - 1 + 1 = yb by omega] at hfz₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1} =
              (v' ::ₘ cr) + {yb - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1}
                = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
              _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
              _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
              _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨ext0 x₀ * swap (y₀ u₀).succ 0, ext0 y₀, swap u₀.succ 0 * ext0 z₀, u_edge.succ,
          hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
            simp only [Multiset.card_cons]; omega
          rw [hcard1, show d - 1 + 1 - d = 0 by omega, Multiset.replicate_zero]; exact hfx_eq
        · rw [(hy1_pres u_edge).1, hyu]
        · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]
      rcases h1 with h1b | h1c
      · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩
      · exact edgeAt_symm (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩)

private def formPermProd {d : ℕ} : List (List (Fin d)) → Perm (Fin d)
  | [] => 1
  | l :: ls => l.formPerm * formPermProd ls

private lemma formPermProd_apply_ne {d : ℕ} (L : List (List (Fin d))) (x : Fin d)
    (hne : formPermProd L x ≠ x) : ∃ l ∈ L, x ∈ l := by
  induction L with
  | nil => simp [formPermProd] at hne
  | cons l ls ih =>
    by_cases hls : formPermProd ls x = x
    · refine ⟨l, by simp, ?_⟩
      by_contra hnot
      have hl : l.formPerm x ≠ x := by
        simpa [formPermProd, Perm.mul_apply, hls] using hne
      exact hl (List.formPerm_apply_of_notMem hnot)
    · rcases ih hls with ⟨l', hl', hxl'⟩
      exact ⟨l', List.mem_cons_of_mem _ hl', hxl'⟩

private lemma cycleType_formPermProd {d : ℕ} (L : List (List (Fin d)))
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    (formPermProd L).cycleType = (L.map List.length : Multiset ℕ) := by
  induction L with
  | nil => simp [formPermProd]
  | cons l ls ih =>
    rw [List.pairwise_cons] at hdisj
    have hl_nd : l.Nodup := hnodup l (by simp)
    have hl_len : 2 ≤ l.length := hlen l (by simp)
    have hdisj_perm : Equiv.Perm.Disjoint l.formPerm (formPermProd ls) := by
      intro x
      by_cases hx : x ∈ l
      · right; by_contra hne
        rcases formPermProd_apply_ne ls x hne with ⟨l', hl', hxl'⟩
        exact hdisj.1 l' hl' x hx hxl'
      · left; exact List.formPerm_apply_of_notMem hx
    have hcyc : l.formPerm.cycleType = {l.length} := by
      have hc := (List.isCycle_formPerm hl_nd hl_len).cycleType
      have hcard : l.formPerm.support.card = l.length := by
        rw [List.support_formPerm_of_nodup l hl_nd
          (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
        exact List.toFinset_card_of_nodup hl_nd
      rw [hc, hcard]
    have hih := ih (fun l' hl' => hnodup l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')) hdisj.2
    simp only [formPermProd, hdisj_perm.cycleType_mul, hcyc, hih, List.map_cons,
      Multiset.singleton_add]
    rfl

/-- Merge two distinct `y`-cycles and two distinct `z`-cycles via a single swap at fixed `d`,
preserving `x`, `x * y * z = 1`, and `Transitive` unconditionally while raising genus by 1. -/
private lemma raise_genus_merge_yz {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {u v : Fin d} (hny : ¬ y.SameCycle u v) (hnz : ¬ z.SameCycle u v) :
    let t := swap u v
    let y' := y * t
    let z' := t * z
    x * y' * z' = 1 ∧ Transitive x y' z' ∧
    fullCycleType y' + {oL y u, oL y v} = fullCycleType y + {oL y u + oL y v} ∧
    fullCycleType z' + {oL z u, oL z v} = fullCycleType z + {oL z u + oL z v} := by
  intro t y' z'
  have hxyz' : x * y' * z' = 1 := by
    calc x * (y * t) * (t * z) = x * y * (t * t) * z := by group
      _ = x * y * z := by simp [t]
      _ = 1 := hxyz
  have htr' : Transitive x y' z' := by
    rw [transitive_iff_yz hxyz']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G' := Subgroup.closure ({y', z'} : Set (Perm (Fin d)))
    have hy' : y' ∈ G' := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G' := Subgroup.subset_closure (by simp)
    have hstep_y : ∀ a b : Fin d, y.SameCycle a b → ∃ g ∈ G', g a = b := by
      intro a b hab
      have hsc : y'.SameCycle a b := by
        by_cases ha1 : y.SameCycle u a
        · have hb1 : y.SameCycle u b := ha1.trans hab
          have h1 := (sameCycle_mul_swap y hny a).mpr (Or.inl ha1)
          have h2 := (sameCycle_mul_swap y hny b).mpr (Or.inl hb1)
          exact h1.symm.trans h2
        · by_cases ha2 : y.SameCycle v a
          · have hb2 : y.SameCycle v b := ha2.trans hab
            have h1 := (sameCycle_mul_swap y hny a).mpr (Or.inr ha2)
            have h2 := (sameCycle_mul_swap y hny b).mpr (Or.inr hb2)
            exact h1.symm.trans h2
          · exact (sameCycle_mul_swap_other y ha1 ha2).mpr hab
      rcases hsc with ⟨k, hk⟩
      exact ⟨y' ^ k, Subgroup.zpow_mem G' hy' k, hk⟩
    have hstep_z : ∀ a b : Fin d, z.SameCycle a b → ∃ g ∈ G', g a = b := by
      intro a b hab
      have hsc : z'.SameCycle a b := by
        by_cases ha1 : z.SameCycle u a
        · have hb1 : z.SameCycle u b := ha1.trans hab
          have h1 := (sameCycle_swap_mul z hnz a).mpr (Or.inl ha1)
          have h2 := (sameCycle_swap_mul z hnz b).mpr (Or.inl hb1)
          exact h1.symm.trans h2
        · by_cases ha2 : z.SameCycle v a
          · have hb2 : z.SameCycle v b := ha2.trans hab
            have h1 := (sameCycle_swap_mul z hnz a).mpr (Or.inr ha2)
            have h2 := (sameCycle_swap_mul z hnz b).mpr (Or.inr hb2)
            exact h1.symm.trans h2
          · exact (sameCycle_swap_mul_other z ha1 ha2).mpr hab
      rcases hsc with ⟨k, hk⟩
      exact ⟨z' ^ k, Subgroup.zpow_mem G' hz' k, hk⟩
    intro i j
    rcases htr_yz i j with ⟨g0, hg0, rfl⟩
    induction hg0 using Subgroup.closure_induction generalizing i with
    | mem s hs =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact hstep_y i (s i) ⟨1, by simp⟩
      · exact hstep_z i (s i) ⟨1, by simp⟩
    | one => exact ⟨1, G'.one_mem, rfl⟩
    | mul f1 f2 _ _ ih1 ih2 =>
      rcases ih2 i with ⟨g2, hg2, heq2⟩
      rcases ih1 (f2 i) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, G'.mul_mem hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv f _ ih =>
      rcases ih (f⁻¹ i) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, G'.inv_mem hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  exact ⟨hxyz', htr', fullCycleType_mul_swap y hny, fullCycleType_swap_mul z hnz⟩

/-- A transitive single-non-digon constellation of arbitrary genus (`x` has cycle type `{f, 1^(d-f)}`). -/
private def HasR1 (d f : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ x y z : Perm (Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c

private lemma hasR1_cast {d d' f f' : ℕ} {b c : Multiset ℕ}
    (hd : d = d') (hf : f = f') (hr : HasR1 d f b c) : HasR1 d' f' b c := by
  subst hd; subst hf; exact hr

private lemma hasR1_symm {d f : ℕ} {b c : Multiset ℕ} (hr : HasR1 d f b c) : HasR1 d f c b := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases realizable_swap_bc ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩ with
    ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
  exact ⟨x', y', z', hxyz', htr', hfx', hfy', hfz'⟩

private lemma hasR1_of_multiTree {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasR1 d (b.card + c.card - 1) b c := by
  rcases ht with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  exact ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩

/-- In a single-non-digon permutation `fullCycleType x = f ::ₘ replicate (d - f) 1` (`2 ≤ f`),
every element outside the unique `f`-cycle is a fixed point of `x`. -/
private lemma x_fix_of_not_sameCycle_r1 {d f : ℕ} {x : Perm (Fin d)} {g : Fin d}
    (hf2 : 2 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (w : Fin d) (hn : ¬ x.SameCycle g w) : x w = w := by
  have hct_eq : x.cycleType = {f} := by
    have h1 := congrArg (Multiset.filter (2 ≤ ·)) hfx
    have hlhs : (fullCycleType x).filter (2 ≤ ·) = x.cycleType := by
      simp only [fullCycleType, Multiset.filter_add]
      have hf1 : x.cycleType.filter (2 ≤ ·) = x.cycleType :=
        Multiset.filter_eq_self.mpr (fun m hm => two_le_of_mem_cycleType hm)
      have hf2' : (Multiset.replicate (d - x.cycleType.sum) 1).filter (2 ≤ ·) = 0 := by
        ext m; simp only [Multiset.count_filter, Multiset.count_replicate, Multiset.count_zero]
        split_ifs <;> omega
      rw [hf1, hf2', add_zero]
    have hrhs : (f ::ₘ Multiset.replicate (d - f) 1).filter (2 ≤ ·) = {f} := by
      rw [Multiset.filter_cons_of_pos _ hf2]
      have hf2' : (Multiset.replicate (d - f) 1).filter (2 ≤ ·) = 0 := by
        ext m; simp only [Multiset.count_filter, Multiset.count_replicate, Multiset.count_zero]
        split_ifs <;> omega
      rw [hf2']; rfl
    rw [hlhs, hrhs] at h1
    exact h1
  have hsupp_card : x.support.card = f := by
    rw [← Perm.sum_cycleType, hct_eq]; simp
  have hsub : orbSet x g ⊆ x.support := by
    intro v hv
    rw [Perm.mem_support]
    intro hvfix
    have hsc : x.SameCycle g v := mem_orbSet.mp hv
    have hov : oL x v = 1 := (oL_eq_one_iff x v).mpr hvfix
    have := oL_of_sameCycle hsc
    omega
  have horb_eq : orbSet x g = x.support :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hsupp_card]; exact le_of_eq hg.symm)
  by_contra hne
  have hw_supp : w ∈ x.support := Perm.mem_support.mpr hne
  rw [← horb_eq, mem_orbSet] at hw_supp
  exact hn hw_supp

private lemma fullCycleType_sum_eq {d : ℕ} (p : Perm (Fin d)) : (fullCycleType p).sum = d := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  omega

private lemma fullCycleType_pos {d : ℕ} (p : Perm (Fin d)) : ∀ m ∈ fullCycleType p, 0 < m := by
  intro m hm
  simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
  rcases hm with h | ⟨_, rfl⟩
  · have := two_le_of_mem_cycleType h; omega
  · omega

/-- If `x` has a single non-digon cycle `f >= 2` and `|fullCycleType y| >= 2`, then every
`y`-cycle touches the unique `f`-cycle of `x`. -/
private lemma exists_face_dart_y {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf2 : 2 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (hy2 : 2 ≤ (fullCycleType y).card) (u : Fin d) :
    ∃ e : Fin d, y.SameCycle u e ∧ x.SameCycle g (y e) := by
  by_contra hnone
  push Not at hnone
  have hzinv : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hzy : ∀ e : Fin d, y.SameCycle u e → z⁻¹ e = y e := by
    intro e he
    have hfix : x (y e) = y e := x_fix_of_not_sameCycle_r1 hf2 hfx hg (y e) (hnone e he)
    rw [hzinv, Perm.mul_apply, hfix]
  have hy_inv : ∀ a : Fin d, a ∈ orbSet y u ↔ y a ∈ orbSet y u := by
    intro a
    simp only [mem_orbSet]
    exact ⟨fun h => h.trans ⟨1, rfl⟩, fun h => h.trans ⟨-1, by simp⟩⟩
  have hzin_sub : (orbSet y u).image (⇑z⁻¹) ⊆ orbSet y u := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    rw [hzy a (mem_orbSet.mp ha)]
    exact (hy_inv a).mp ha
  have hzin_eq : (orbSet y u).image (⇑z⁻¹) = orbSet y u :=
    Finset.eq_of_subset_of_card_le hzin_sub (by rw [Finset.card_image_of_injective _ z⁻¹.injective])
  have hz_inv : ∀ a : Fin d, a ∈ orbSet y u ↔ z a ∈ orbSet y u := by
    intro a
    constructor
    · intro ha
      have ha' : a ∈ (orbSet y u).image (⇑z⁻¹) := hzin_eq.symm ▸ ha
      rcases Finset.mem_image.mp ha' with ⟨b, hb, hba⟩
      have hzb : z a = b := by rw [← hba, perm_apply_inv z]
      rw [hzb]; exact hb
    · intro hza
      have h1 : z⁻¹ (z a) ∈ (orbSet y u).image (⇑z⁻¹) := Finset.mem_image_of_mem (⇑z⁻¹) hza
      rw [perm_inv_apply z, hzin_eq] at h1
      exact h1
  have hall : ∀ v : Fin d, v ∈ orbSet y u := by
    intro v
    rcases (transitive_iff_yz hxyz).mp htr u v with ⟨p, hp, rfl⟩
    have hpres : ∀ a : Fin d, a ∈ orbSet y u → p a ∈ orbSet y u := by
      induction hp using Subgroup.closure_induction with
      | mem s hs =>
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · exact (hy_inv a).mp ha
        · exact (hz_inv a).mp ha
      | one => intro a ha; exact ha
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a ha
        rw [Perm.mul_apply]
        exact ih1 (f2 a) (ih2 a ha)
      | inv f _ ih =>
        intro a ha
        have himg : (orbSet y u).image (⇑f) = orbSet y u :=
          Finset.eq_of_subset_of_card_le
            (fun b hb => by rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩; exact ih c hc)
            (by rw [Finset.card_image_of_injective _ f.injective])
        have ha' : a ∈ (orbSet y u).image (⇑f) := himg.symm ▸ ha
        rcases Finset.mem_image.mp ha' with ⟨c, hc, hca⟩
        have hfc : f⁻¹ a = c := by rw [← hca, perm_inv_apply f]
        rw [hfc]; exact hc
    exact hpres u (self_mem_orbSet y u)
  have hoL_d : oL y u = d := by
    have huniv : orbSet y u = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    simp [oL, huniv]
  have hd_mem : d ∈ fullCycleType y := by
    have hmem := oL_mem_fullCycleType y u
    rw [hoL_d] at hmem
    exact hmem
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hd_mem
  have hsum : (d ::ₘ rest).sum = d := hrest ▸ fullCycleType_sum_eq y
  rw [Multiset.sum_cons] at hsum
  have hrest0 : rest = 0 := by
    by_contra hne
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨m, hm⟩
    have hm_pos : 0 < m := fullCycleType_pos y m (by rw [hrest]; exact Multiset.mem_cons_of_mem hm)
    have hm_le : m ≤ rest.sum := Multiset.le_sum_of_mem hm
    omega
  have hcard1 : (fullCycleType y).card = 1 := by rw [hrest, hrest0]; simp
  omega

private lemma transitive_of_single_cycle_pow {d : ℕ} [NeZero d] {x y z : Perm (Fin d)}
    (hpow : ∀ k : Fin d, (x ^ k.val) 0 = k) : Transitive x y z := by
  let G := Subgroup.closure ({x, y, z} : Set (Perm (Fin d)))
  have hx : x ∈ G := Subgroup.subset_closure (by simp)
  intro i j
  refine ⟨x ^ j.val * (x ^ i.val)⁻¹, G.mul_mem (G.pow_mem hx j.val) (G.inv_mem (G.pow_mem hx i.val)), ?_⟩
  rw [Perm.mul_apply]
  have hinv : (x ^ i.val)⁻¹ i = 0 := by
    calc (x ^ i.val)⁻¹ i = (x ^ i.val)⁻¹ ((x ^ i.val) 0) := by rw [hpow i]
      _ = 0 := perm_inv_apply (x ^ i.val) 0
  rw [hinv, hpow j]

private lemma oL_eq_two_of_involution {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (hne : p u ≠ u) (h2 : p (p u) = u) : oL p u = 2 := by
  have horb : orbSet p u = {u, p u} := by
    ext v
    simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      have haux : ∀ m : ℤ, (p ^ m) u = u ∨ (p ^ m) u = p u := by
        intro m
        have hpi : p⁻¹ u = p u := (Perm.inv_eq_iff_eq).mpr h2.symm
        induction m using Int.induction_on with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr rfl
          · exact Or.inl h2
        | pred n ih =>
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr hpi
          · exact Or.inl (perm_inv_apply p u)
      exact haux k
    · rintro (hv | hv)
      · rw [hv]
      · rw [hv]; exact ⟨1, by simp⟩
  simp only [oL, horb, Finset.card_pair hne.symm]

/-- A transitive single-non-digon constellation of arbitrary genus possessing a marked dart
    incident to a white `w`-cycle and a black `v`-cycle. -/
private def HasR1Edge (d f : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma hasR1Edge_cast {d d' f f' : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hd : d = d') (hf : f = f') (hr : HasR1Edge d f b c w v) : HasR1Edge d' f' b c w v := by
  subst hd; subst hf; exact hr

private lemma hasR1Edge_symm {d f : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hr : HasR1Edge d f b c w v) : HasR1Edge d f c b v w := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  exact ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', by rw [fullCycleType_inv, hfx],
    by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy],
    by rw [oL_inv, hzu], by rw [oL_inv, hyu]⟩

private lemma hasR1Edge_of_multiTreeEdgeAt {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasR1Edge d (b.card + c.card - 1) b c w v := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

private lemma hasR1Edge_of_star_left {d f v : ℕ} {cr : Multiset ℕ}
    (hr : HasR1 d f {d} (v ::ₘ cr)) : HasR1Edge d f {d} (v ::ₘ cr) d v := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v cr) with ⟨u, hu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, oL_eq_of_fullCycleType_singleton hfy u, hu⟩

/-- Generalized face-dart existence for `y`, allowing `f = 1` or `|y| = 1`. -/
private lemma exists_face_dart_y_gen {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf1 : 1 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (u : Fin d) :
    ∃ e : Fin d, y.SameCycle u e ∧ x.SameCycle g (y e) := by
  by_cases hy2 : 2 ≤ (fullCycleType y).card
  · have hf2 : 2 ≤ f := by
      by_contra hlt
      have hf_eq1 : f = 1 := by omega
      have hx1 : x = 1 := Equiv.ext fun v => by
        have hv_mem := oL_mem_fullCycleType x v
        rw [hfx, hf_eq1] at hv_mem
        have hv1 : oL x v = 1 := by
          rcases Multiset.mem_cons.mp hv_mem with h | h
          · exact h
          · exact (Multiset.mem_replicate.mp h).2
        exact (oL_eq_one_iff x v).mp hv1
      have hzy : z = y⁻¹ := by
        rw [hx1, one_mul] at hxyz
        exact eq_inv_of_mul_eq_one_right hxyz
      have htr_y : ∀ a b : Fin d, y.SameCycle a b := by
        intro a b
        rcases (transitive_iff_yz hxyz).mp htr a b with ⟨p, hp, rfl⟩
        induction hp using Subgroup.closure_induction generalizing a with
        | mem s hs =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with rfl | rfl
          · exact ⟨1, by simp⟩
          · rw [hzy]; exact ⟨-1, by simp⟩
        | one => exact SameCycle.refl _ _
        | mul f1 f2 _ _ ih1 ih2 => exact (ih2 a).trans (ih1 (f2 a))
        | inv f _ ih =>
          have h := (ih (f⁻¹ a)).symm
          rw [perm_apply_inv] at h
          exact h
      have hoLd : oL y u = d := by
        have hu : orbSet y u = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v => mem_orbSet.mpr (htr_y u v))
        simp [oL, hu]
      have hd_mem : d ∈ fullCycleType y := by
        have h := oL_mem_fullCycleType y u
        rw [hoLd] at h
        exact h
      obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hd_mem
      have hsum : (d ::ₘ rest).sum = d := hrest ▸ fullCycleType_sum_eq y
      rw [Multiset.sum_cons] at hsum
      have hrest0 : rest = 0 := by
        by_contra hne
        rcases Multiset.exists_mem_of_ne_zero hne with ⟨m, hm⟩
        have hm_pos := fullCycleType_pos y m (hrest ▸ Multiset.mem_cons_of_mem hm)
        have hm_le := Multiset.le_sum_of_mem hm
        omega
      have hcard1 : (fullCycleType y).card = 1 := by rw [hrest, hrest0]; simp
      omega
    exact exists_face_dart_y hxyz htr hf2 hfx hg hy2 u
  · have hy_pos : 1 ≤ (fullCycleType y).card :=
      Multiset.card_pos.mpr (multiset_ne_zero_of_mem (oL_mem_fullCycleType y u))
    have hy1 : (fullCycleType y).card = 1 := by omega
    rcases Multiset.card_eq_one.mp hy1 with ⟨m, hm⟩
    have hsum : m = d := by
      have := fullCycleType_sum_eq y; rw [hm, Multiset.sum_singleton] at this; exact this
    have hoLd : oL y u = d := by
      rw [hsum] at hm
      exact oL_eq_of_fullCycleType_singleton hm u
    have horb_univ : orbSet y u = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLd)
    refine ⟨y⁻¹ g, mem_orbSet.mp (horb_univ ▸ Finset.mem_univ _), ?_⟩
    rw [perm_apply_inv]

/-- Symmetric `z`-cycle version of `exists_face_dart_y_gen`. -/
private lemma exists_face_dart_z_gen {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf1 : 1 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (u : Fin d) :
    ∃ e : Fin d, z.SameCycle u e ∧ x.SameCycle g (y e) := by
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hfx' : fullCycleType x⁻¹ = f ::ₘ Multiset.replicate (d - f) 1 := by
    rw [fullCycleType_inv]; exact hfx
  rcases exists_face_dart_y_gen hxyz' htr' hf1 hfx' (by rw [oL_inv]; exact hg) u with ⟨e, hez, hex⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hex' : x.SameCycle g (y e) := by
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply] at hex
    exact hex.trans ⟨-1, by simp⟩
  exact ⟨e, (sameCycle_inv_iff z u e).mp hez, hex'⟩

/-- Subdivision of a `2`-cycle `(a, b)` of `z`: adds a `2`-cycle to `y` and a `2`-cycle to `z`,
    creates a marked `(2, 2)` edge at `0`, preserves all other cycles of `y` and `z`, and
    extends `x` by `+2` on `a`'s cycle (if `x.SameCycle a b`) or `(+1, +1)` on `a`'s and `b`'s cycles. -/
private lemma subdiv_z2_add_y2 {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {a b : Fin d} (hab : a ≠ b) (hza : z a = b) (hzb : z b = a) :
    let p0 : Fin (d + 2) := 0
    let p1 : Fin (d + 2) := (0 : Fin (d + 1)).succ
    let a' : Fin (d + 2) := a.succ.succ
    let b' : Fin (d + 2) := b.succ.succ
    let x0 := ext0 (ext0 x)
    let y0 := ext0 (ext0 y)
    let z0 := ext0 (ext0 z)
    let x' := swap b' p0 * swap a' p1 * x0
    let y' := y0 * swap p0 p1
    let z' := (swap b' p0 * z0 * swap b' p0) * swap b' p1
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType y' = 2 ::ₘ fullCycleType y ∧
    fullCycleType z' = 2 ::ₘ fullCycleType z ∧
    oL y' p0 = 2 ∧ oL z' p0 = 2 ∧
    (∀ u : Fin d, oL y' u.succ.succ = oL y u) ∧
    (∀ u : Fin d, u ≠ a → u ≠ b → oL z' u.succ.succ = oL z u) ∧
    (x.SameCycle a b → fullCycleType x' + {oL x a} = fullCycleType x + {oL x a + 2}) ∧
    (¬ x.SameCycle a b →
      fullCycleType x' + {oL x a, oL x b} = fullCycleType x + {oL x a + 1, oL x b + 1}) := by
  intro p0 p1 a' b' x0 y0 z0 x' y' z'
  have hp01 : p0 ≠ p1 := (Fin.succ_ne_zero _).symm
  have ha'0 : a' ≠ p0 := Fin.succ_ne_zero _
  have hb'0 : b' ≠ p0 := Fin.succ_ne_zero _
  have ha'1 : a' ≠ p1 := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
  have hb'1 : b' ≠ p1 := fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h)
  have ha'b' : a' ≠ b' := fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hxinv : x⁻¹ = y * z := by
    calc x⁻¹ = x⁻¹ * (x * y * z) := by rw [hxyz, mul_one]
      _ = y * z := by group
  have hyz_eq : y' * z' = x0⁻¹ * swap a' p1 * swap b' p0 := by
    apply Equiv.ext; intro v
    have h0 : x0⁻¹ = y0 * z0 := by
      simp only [x0, y0, z0, ext0_inv, ← ext0_mul, hxinv]
    refine Fin.cases ?_ (fun v1 => Fin.cases ?_ (fun u => ?_) v1) v
    · show (y' * z') p0 = (x0⁻¹ * swap a' p1 * swap b' p0) p0
      simp only [Perm.mul_apply, y', z', h0,
        swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right,
        swap_apply_of_ne_of_ne ha'b'.symm hb'1]
      have hz0b : z0 b' = a' := by simp only [z0, b', a', ext0_succ, hzb]
      rw [hz0b, swap_apply_of_ne_of_ne ha'b' ha'0, swap_apply_of_ne_of_ne ha'0 ha'1]
    · show (y' * z') p1 = (x0⁻¹ * swap a' p1 * swap b' p0) p1
      simp only [Perm.mul_apply, y', z', h0,
        swap_apply_right, swap_apply_left, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
      have hz0p0 : z0 p0 = p0 := ext0_zero _
      have hz0a : z0 a' = b' := by simp only [z0, a', b', ext0_succ, hza]
      rw [hz0p0, swap_apply_right, swap_apply_of_ne_of_ne hb'0 hb'1, hz0a]
    · by_cases hua : u = a
      · subst hua
        show (y' * z') a' = (x0⁻¹ * swap a' p1 * swap b' p0) a'
        simp only [Perm.mul_apply, y', z', h0,
          swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0, swap_apply_left]
        have hz0a : z0 a' = b' := by simp only [z0, a', b', ext0_succ, hza]
        have hz0p1 : z0 p1 = p1 := by simp only [z0, p1, ext0_succ, ext0_zero]
        rw [hz0a, swap_apply_left, swap_apply_left, hz0p1]
      · by_cases hub : u = b
        · subst hub
          show (y' * z') b' = (x0⁻¹ * swap a' p1 * swap b' p0) b'
          simp only [Perm.mul_apply, y', z', h0,
            swap_apply_left, swap_apply_of_ne_of_ne hb'1.symm hp01.symm,
            swap_apply_of_ne_of_ne ha'0.symm hp01]
          have hz0p1 : z0 p1 = p1 := by simp only [z0, p1, ext0_succ, ext0_zero]
          have hz0p0 : z0 p0 = p0 := ext0_zero _
          rw [hz0p1, swap_apply_of_ne_of_ne hb'1.symm hp01.symm, swap_apply_right, hz0p0]
        · have hu'a : u.succ.succ ≠ a' := fun h => hua (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hu'0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
          have hu'1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
          have hzub : (z u).succ.succ ≠ b' := fun h => by
            have := Fin.succ_injective _ (Fin.succ_injective _ h)
            exact hua (z.injective (this.trans hza.symm))
          have hzu0 : (z u).succ.succ ≠ p0 := Fin.succ_ne_zero _
          have hzu1 : (z u).succ.succ ≠ p1 := fun h => Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
          simp only [Perm.mul_apply, z0, y', z', h0,
            swap_apply_of_ne_of_ne hu'b hu'1, swap_apply_of_ne_of_ne hu'b hu'0,
            swap_apply_of_ne_of_ne hu'a hu'1, swap_apply_of_ne_of_ne hzub hzu0,
            swap_apply_of_ne_of_ne hzu0 hzu1, ext0_succ]
  have hxyz' : x' * y' * z' = 1 := by
    rw [mul_assoc, hyz_eq]
    calc (swap b' p0 * swap a' p1 * x0) * (x0⁻¹ * swap a' p1 * swap b' p0)
        = swap b' p0 * swap a' p1 * (x0 * x0⁻¹) * swap a' p1 * swap b' p0 := by group
      _ = swap b' p0 * (swap a' p1 * swap a' p1) * swap b' p0 := by simp [mul_assoc]
      _ = 1 := by simp
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have hz'p0 : z' p0 = a' := by
      simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
        swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right, ext0_succ, hzb, swap_apply_of_ne_of_ne ha'b' ha'0]
    have hy'p0 : y' p0 = p1 := by
      simp only [y', y0, Perm.mul_apply, swap_apply_left, p1, ext0_succ, ext0_zero]
    have hz'p1 : z' p1 = b' := by
      simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_right, swap_apply_left, ext0_zero]
    have hz'a' : z' a' = p0 := by
      simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
        swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0,
        ext0_succ, hza, swap_apply_left]
    have hz'b' : z' b' = p1 := by
      simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_left,
        swap_apply_of_ne_of_ne hb'1.symm hp01.symm, ext0_zero, ext0_succ]
    have hstep : ∀ u : Fin d,
        (∃ g ∈ G, g u.succ.succ = (y u).succ.succ) ∧
        (∃ g ∈ G, g u.succ.succ = (z u).succ.succ) := by
      intro u
      have hu0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
      have hu1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
      refine ⟨⟨y', hy', by simp only [y', y0, Perm.mul_apply, swap_apply_of_ne_of_ne hu0 hu1, ext0_succ]⟩, ?_⟩
      by_cases hua : u = a
      · subst hua
        refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', ?_⟩
        simp only [Perm.mul_apply, hza]
        change z' (y' (z' a')) = b'
        rw [hz'a', hy'p0, hz'p1]
      · by_cases hub : u = b
        · subst hub
          have hy'p1 : y' p1 = p0 := by
            simp only [y', y0, Perm.mul_apply, swap_apply_right, p0, ext0_zero]
          refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', ?_⟩
          simp only [Perm.mul_apply, hzb]
          change z' (y' (z' b')) = a'
          rw [hz'b', hy'p1, hz'p0]
        · have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hzub : (z u).succ.succ ≠ b' := fun h =>
            hua (z.injective ((Fin.succ_injective _ (Fin.succ_injective _ h)).trans hza.symm))
          have hzu0 : (z u).succ.succ ≠ p0 := Fin.succ_ne_zero _
          refine ⟨z', hz', ?_⟩
          simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_of_ne_of_ne hu'b hu1,
            swap_apply_of_ne_of_ne hu'b hu0, ext0_succ, swap_apply_of_ne_of_ne hzub hzu0]
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ u : Fin d, ∃ g ∈ G, g u.succ.succ = (g0 u).succ.succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · exact (hstep u).1
        · exact (hstep u).2
      | one => intro u; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro u
        rcases ih2 u with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 u) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by rw [Perm.mul_apply, h2, h1, Perm.mul_apply]⟩
      | inv f _ ih =>
        intro u
        rcases ih (f⁻¹ u) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        rw [perm_apply_inv] at h
        exact (Perm.inv_eq_iff_eq).mpr h.symm
    have hreach0 : ∀ v : Fin (d + 2), ∃ g ∈ G, g p0 = v := by
      intro v
      refine Fin.cases ⟨1, G.one_mem, rfl⟩ (fun v1 => Fin.cases ⟨y', hy', hy'p0⟩ (fun u => ?_) v1) v
      rcases htr_yz a u with ⟨g0, hg0, hga⟩
      rcases hlift g0 hg0 a with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by rw [Perm.mul_apply, hz'p0, hgg, hga]⟩
    intro i j
    rcases hreach0 i with ⟨gi, hgi, hi⟩
    rcases hreach0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by rw [Perm.mul_apply, ← hi, perm_inv_apply, hj]⟩
  -- fullCycleType y'
  have hny0 : ¬ y0.SameCycle p0 p1 := fun h => ext0_not_sameCycle_zero (ext0 y) 0 h.symm
  have hoy0 : oL y0 p0 = 1 := ext0_oL_zero (ext0 y)
  have hoy1 : oL y0 p1 = 1 := by rw [show oL y0 p1 = oL (ext0 y) 0 from ext0_oL_succ (ext0 y) 0, ext0_oL_zero]
  have hfy' : fullCycleType y' = 2 ::ₘ fullCycleType y := by
    have h := fullCycleType_mul_swap y0 hny0
    rw [hoy0, hoy1, ext0_fullCycleType, ext0_fullCycleType] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h1 : fullCycleType y' + ({1} + {1}) = (2 ::ₘ fullCycleType y) + ({1} + {1}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hoLy'0 : oL y' p0 = 2 := by rw [oL_mul_swap_left y0 hny0, hoy0, hoy1]
  have hoLy'_succ : ∀ u : Fin d, oL y' u.succ.succ = oL y u := by
    intro u
    have h1 : ¬ y0.SameCycle p0 u.succ.succ := fun h => ext0_not_sameCycle_zero (ext0 y) u.succ h.symm
    have h2 : ¬ y0.SameCycle p1 u.succ.succ := fun h =>
      ext0_not_sameCycle_zero y u ((ext0_sameCycle_succ (ext0 y) 0 u.succ).mp h).symm
    rw [oL_mul_swap_other y0 h1 h2, ext0_oL_succ, ext0_oL_succ]
  -- fullCycleType z'
  set z1 := swap b' p0 * z0 * swap b' p0
  have hz1_b' : z1 b' = b' := by simp [z1, z0, p0, b', ext0_zero]
  have hz1_p1 : z1 p1 = p1 := by
    simp only [z1, z0, Perm.mul_apply, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
    have hz0p1 : ext0 (ext0 z) p1 = p1 := by simp only [p1, ext0_succ, ext0_zero]
    rw [hz0p1, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
  have hnz1 : ¬ z1.SameCycle b' p1 := by
    intro hsc
    have := orbSet_eq_singleton hz1_b'
    have hmem : p1 ∈ orbSet z1 b' := mem_orbSet.mpr hsc
    rw [this, Finset.mem_singleton] at hmem
    exact hb'1 hmem.symm
  have hoz1_b' : oL z1 b' = 1 := (oL_eq_one_iff z1 b').mpr hz1_b'
  have hoz1_p1 : oL z1 p1 = 1 := (oL_eq_one_iff z1 p1).mpr hz1_p1
  have hfz1 : fullCycleType z1 = fullCycleType z + {1} + {1} := by
    have hinv : swap b' p0 = (swap b' p0)⁻¹ := by simp
    rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], fullCycleType_conj,
      ext0_fullCycleType, ext0_fullCycleType]
  have hfz' : fullCycleType z' = 2 ::ₘ fullCycleType z := by
    have h := fullCycleType_mul_swap z1 hnz1
    rw [hoz1_b', hoz1_p1, hfz1] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h1 : fullCycleType z' + ({1} + {1}) = (2 ::ₘ fullCycleType z) + ({1} + {1}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hz'p0 : z' p0 = a' := by
    simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
      swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right, ext0_succ, hzb, swap_apply_of_ne_of_ne ha'b' ha'0]
  have hz'a' : z' a' = p0 := by
    simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
      swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0,
      ext0_succ, hza, swap_apply_left]
  have hoLz'0 : oL z' p0 = 2 := oL_eq_two_of_involution (by rw [hz'p0]; exact ha'0) (by rw [hz'p0, hz'a'])
  have hoLz'_succ : ∀ u : Fin d, u ≠ a → u ≠ b → oL z' u.succ.succ = oL z u := by
    intro u hua hub
    have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
    have hu'1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
    have h1 : ¬ z1.SameCycle b' u.succ.succ := by
      intro hsc; have hmem : u.succ.succ ∈ orbSet z1 b' := mem_orbSet.mpr hsc
      rw [orbSet_eq_singleton hz1_b', Finset.mem_singleton] at hmem; exact hu'b hmem
    have h2 : ¬ z1.SameCycle p1 u.succ.succ := by
      intro hsc; have hmem : u.succ.succ ∈ orbSet z1 p1 := mem_orbSet.mpr hsc
      rw [orbSet_eq_singleton hz1_p1, Finset.mem_singleton] at hmem; exact hu'1 hmem
    rw [oL_mul_swap_other z1 h1 h2]
    have hu'0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
    have hfix : swap b' p0 u.succ.succ = u.succ.succ := swap_apply_of_ne_of_ne hu'b hu'0
    have hinv : swap b' p0 = (swap b' p0)⁻¹ := by simp
    have hcard : (orbSet z1 u.succ.succ).card = (orbSet z0 u.succ.succ).card := by
      refine Finset.card_bij (fun w _ => swap b' p0 w) ?_ (fun _ _ _ _ h => (swap b' p0).injective h) ?_
      · intro w hw
        rcases mem_orbSet.mp hw with ⟨k, hk⟩
        rw [mem_orbSet]; refine ⟨k, ?_⟩
        rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], conj_zpow,
          Perm.mul_apply, Perm.mul_apply, ← hinv, hfix] at hk
        have := congrArg (swap b' p0) hk
        simpa using this
      · intro w hw
        rcases mem_orbSet.mp hw with ⟨k, hk⟩
        refine ⟨swap b' p0 w, mem_orbSet.mpr ⟨k, ?_⟩, by simp⟩
        rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], conj_zpow,
          Perm.mul_apply, Perm.mul_apply, ← hinv, hfix, hk]
    change (orbSet z1 u.succ.succ).card = oL z u
    rw [hcard, show (orbSet z0 u.succ.succ).card = oL z0 u.succ.succ from rfl,
      ext0_oL_succ, ext0_oL_succ]
  -- fullCycleType x' via x1 = swap a' p1 * x0 and x' = swap b' p0 * x1
  set x1 := swap a' p1 * x0
  have hnx0 : ¬ x0.SameCycle a' p1 := fun h =>
    ext0_not_sameCycle_zero x a ((ext0_sameCycle_succ (ext0 x) a.succ 0).mp h)
  have hox0_a : oL x0 a' = oL x a := by rw [ext0_oL_succ, ext0_oL_succ]
  have hox0_b : oL x0 b' = oL x b := by rw [ext0_oL_succ, ext0_oL_succ]
  have hox0_p1 : oL x0 p1 = 1 := by rw [ext0_oL_succ, ext0_oL_zero]
  have hfx1 : fullCycleType x1 + {oL x a} = fullCycleType x + {oL x a + 1} + {1} := by
    have h := fullCycleType_swap_mul x0 hnx0
    rw [hox0_a, hox0_p1, ext0_fullCycleType, ext0_fullCycleType] at h
    have hpair : ({oL x a, 1} : Multiset ℕ) = {oL x a} + {1} := rfl
    rw [hpair] at h
    have h1 : (fullCycleType x1 + {oL x a}) + {1} = (fullCycleType x + {oL x a + 1} + {1}) + {1} := by
      rw [add_assoc, h]; abel
    exact add_right_cancel h1
  have hx1_p0 : x1 p0 = p0 := by
    simp only [x1, x0, Perm.mul_apply]
    have hx0p0 : ext0 (ext0 x) p0 = p0 := ext0_zero _
    rw [hx0p0, swap_apply_of_ne_of_ne ha'0.symm hp01]
  have hnx1 : ¬ x1.SameCycle b' p0 := by
    intro hsc; have hmem : b' ∈ orbSet x1 p0 := mem_orbSet.mpr hsc.symm
    rw [orbSet_eq_singleton hx1_p0, Finset.mem_singleton] at hmem; exact hb'0 hmem
  have hox1_p0 : oL x1 p0 = 1 := (oL_eq_one_iff x1 p0).mpr hx1_p0
  have hx'_eq : x' = swap b' p0 * x1 := mul_assoc _ _ _
  have hfx'_step := fullCycleType_swap_mul x1 hnx1
  rw [← hx'_eq, hox1_p0] at hfx'_step
  refine ⟨hxyz', htr', hfy', hfz', hoLy'0, hoLz'0, hoLy'_succ, hoLz'_succ, ?_, ?_⟩
  · intro hsc
    have hsc0 : x0.SameCycle a' b' :=
      (ext0_sameCycle_succ (ext0 x) a.succ b.succ).mpr ((ext0_sameCycle_succ x a b).mpr hsc)
    have hsc1 : x1.SameCycle a' b' := (sameCycle_swap_mul x0 hnx0 b').mpr (Or.inl hsc0)
    have hox1_b : oL x1 b' = oL x a + 1 := by
      rw [← oL_of_sameCycle hsc1, oL_swap_mul_left x0 hnx0, hox0_a, hox0_p1]
    rw [hox1_b] at hfx'_step
    have hpair : ({oL x a + 1, 1} : Multiset ℕ) = {oL x a + 1} + {1} := rfl
    rw [hpair] at hfx'_step
    have h1 : (fullCycleType x' + {oL x a}) + ({oL x a + 1} + {1}) =
        (fullCycleType x + {oL x a + 2}) + ({oL x a + 1} + {1}) := by
      calc (fullCycleType x' + {oL x a}) + ({oL x a + 1} + {1})
          = (fullCycleType x' + ({oL x a + 1} + {1})) + {oL x a} := by abel
        _ = (fullCycleType x1 + {oL x a}) + {oL x a + 1 + 1} := by rw [hfx'_step]; abel
        _ = (fullCycleType x + {oL x a + 2}) + ({oL x a + 1} + {1}) := by
            rw [hfx1, show oL x a + 1 + 1 = oL x a + 2 by omega]; abel
    exact add_right_cancel h1
  · intro hnsc
    have hna : ¬ x0.SameCycle a' b' := fun h =>
      hnsc ((ext0_sameCycle_succ x a b).mp ((ext0_sameCycle_succ (ext0 x) a.succ b.succ).mp h))
    have hnp1 : ¬ x0.SameCycle p1 b' := fun h =>
      ext0_not_sameCycle_zero x b ((ext0_sameCycle_succ (ext0 x) 0 b.succ).mp h).symm
    have hox1_b : oL x1 b' = oL x b := by rw [oL_swap_mul_other x0 hna hnp1, hox0_b]
    rw [hox1_b] at hfx'_step
    have hpair1 : ({oL x b, 1} : Multiset ℕ) = {oL x b} + {1} := rfl
    have hpair2 : ({oL x a, oL x b} : Multiset ℕ) = {oL x a} + {oL x b} := rfl
    have hpair3 : ({oL x a + 1, oL x b + 1} : Multiset ℕ) = {oL x a + 1} + {oL x b + 1} := rfl
    rw [hpair1] at hfx'_step; rw [hpair2, hpair3]
    have h1 : (fullCycleType x' + ({oL x a} + {oL x b})) + {1} =
        (fullCycleType x + ({oL x a + 1} + {oL x b + 1})) + {1} := by
      calc (fullCycleType x' + ({oL x a} + {oL x b})) + {1}
          = (fullCycleType x' + ({oL x b} + {1})) + {oL x a} := by abel
        _ = (fullCycleType x1 + {oL x a}) + {oL x b + 1} := by rw [hfx'_step]; abel
        _ = (fullCycleType x + ({oL x a + 1} + {oL x b + 1})) + {1} := by rw [hfx1]; abel
    exact add_right_cancel h1

/-- Applying `subdiv_z2_add_y2` to a single-cycle `HasR1 d d b (2 ::ₘ cr)` creates a `(2, 2)` edge
    and adds `2` to `b` and `c`. -/
private lemma hasR1Edge_subdiv_z2_create22 {d : ℕ} {b cr : Multiset ℕ}
    (hr : HasR1 d d b (2 ::ₘ cr)) :
    HasR1Edge (d + 2) (d + 2) (2 ::ₘ b) (2 ::ₘ 2 ::ₘ cr) 2 2 := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  have hfx_sing : fullCycleType x = {d} := by simpa using hfx
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self 2 cr) with ⟨a, ha⟩
  set b0 := z a
  have hab : a ≠ b0 := by
    intro heq
    have := (oL_eq_one_iff z a).mpr heq.symm; omega
  have hzb : z b0 = a := by
    have hsub : ({a, b0} : Finset (Fin d)) ⊆ orbSet z a := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · rw [hv]; exact self_mem_orbSet z a
      · rw [hv]; exact mem_orbSet.mpr ⟨1, by simp [b0]⟩
    have heq : ({a, b0} : Finset (Fin d)) = orbSet z a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact le_of_eq ha)
    have hzb_mem : z b0 ∈ ({a, b0} : Finset (Fin d)) := by
      rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [b0, pow_two]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzb_mem
    rcases hzb_mem with h | h
    · exact h
    · exact absurd (z.injective h) hab.symm
  rcases subdiv_z2_add_y2 hxyz htr hab rfl hzb with
    ⟨hxyz', htr', hfy', hfz', hoLy0, hoLz0, _, _, hfx_same, _⟩
  have hsc_x : x.SameCycle a b0 := by
    have hoLa : oL x a = d := oL_eq_of_fullCycleType_singleton hfx_sing a
    have huniv : orbSet x a = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLa)
    exact mem_orbSet.mp (huniv ▸ Finset.mem_univ b0)
  have hfx_s := hfx_same hsc_x
  rw [oL_eq_of_fullCycleType_singleton hfx_sing a, hfx_sing] at hfx_s
  have hfx' : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) =
      (d + 2) ::ₘ Multiset.replicate (d + 2 - (d + 2)) 1 := by
    have h1 : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) + {d} =
        ({d + 2} : Multiset ℕ) + {d} := by rw [hfx_s, add_comm]
    have h2 := add_right_cancel h1
    simpa using h2
  exact ⟨_, _, _, 0, hxyz', htr', hfx', by rw [hfy', hfy], by rw [hfz', hfz], hoLy0, hoLz0⟩

/-- Applying `subdiv_z2_add_y2` to `HasR1Edge d d (w ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v`
    preserves the marked edge `(w, v)` and adds `2` to both `b` and `c`. -/
private lemma hasR1Edge_subdiv_z2_preserve {d w v : ℕ} {br cr : Multiset ℕ}
    (hr : HasR1Edge d d (w ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v) :
    HasR1Edge (d + 2) (d + 2) (w ::ₘ 2 ::ₘ br) (v ::ₘ 2 ::ₘ 2 ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hfx_sing : fullCycleType x = {d} := by simpa using hfx
  rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨a, hnz_u, ha⟩
  set b0 := z a
  have hab : a ≠ b0 := fun heq => by have := (oL_eq_one_iff z a).mpr heq.symm; omega
  have hzb : z b0 = a := by
    have hsub : ({a, b0} : Finset (Fin d)) ⊆ orbSet z a := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hq | hq
      · rw [hq]; exact self_mem_orbSet z a
      · rw [hq]; exact mem_orbSet.mpr ⟨1, by simp [b0]⟩
    have heq : ({a, b0} : Finset (Fin d)) = orbSet z a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact le_of_eq ha)
    have hzb_mem : z b0 ∈ ({a, b0} : Finset (Fin d)) := by
      rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [b0, pow_two]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzb_mem
    rcases hzb_mem with h | h
    · exact h
    · exact absurd (z.injective h) hab.symm
  have hua : u ≠ a := fun h => hnz_u (h ▸ SameCycle.refl z u)
  have hub : u ≠ b0 := fun h => hnz_u (h ▸ ⟨1, by simpa using hzb⟩)
  rcases subdiv_z2_add_y2 hxyz htr hab rfl hzb with
    ⟨hxyz', htr', hfy', hfz', _, _, hoLy_s, hoLz_s, hfx_same, _⟩
  have hsc_x : x.SameCycle a b0 := by
    have hoLa : oL x a = d := oL_eq_of_fullCycleType_singleton hfx_sing a
    have huniv : orbSet x a = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLa)
    exact mem_orbSet.mp (huniv ▸ Finset.mem_univ b0)
  have hfx_s := hfx_same hsc_x
  rw [oL_eq_of_fullCycleType_singleton hfx_sing a, hfx_sing] at hfx_s
  have hfx' : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) =
      (d + 2) ::ₘ Multiset.replicate (d + 2 - (d + 2)) 1 := by
    have h1 : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) + {d} =
        ({d + 2} : Multiset ℕ) + {d} := by rw [hfx_s, add_comm]
    simpa using add_right_cancel h1
  refine ⟨_, _, _, u.succ.succ, hxyz', htr', hfx', ?_, ?_, (hoLy_s u).trans hyu, (hoLz_s u hua hub).trans hzu⟩
  · rw [hfy', hfy, Multiset.cons_swap]
  · rw [hfz', hfz, Multiset.cons_swap]

/-- Generalized genus-raising handle lift: works for any `1 ≤ f ≤ d` and arbitrary `b_rem, c_rem`
    (possibly empty), returning a marked edge `(w + 2, v + 2)` at dart `0`. -/
private lemma hasR1_lift_handle_2_gen {d f w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1 d f (w ::ₘ b_rem) (v ::ₘ c_rem)) :
    HasR1Edge (d + 2) (f + 2) ((w + 2) ::ₘ b_rem) ((v + 2) ::ₘ c_rem) (w + 2) (v + 2) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨u₁, hu₁⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₂, hu₂⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₂ with ⟨e₂, he₂_z, he₂_x⟩
  have hoe₁_y : oL y e₁ = w := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₂_z : oL z e₂ = v := (oL_of_sameCycle he₂_z).symm.trans hu₂
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  rcases lift_opW hxyz htr e₁ with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hoLy₁_0, hoLz₁_0, _, _, _, hoLz₁_succ⟩
  set t₁ := swap e₁.succ (0 : Fin (d + 1))
  set ty₁ := swap (y e₁).succ (0 : Fin (d + 1))
  set x₁ := ext0 x * ty₁
  set y₁ := ext0 y * t₁
  set z₁ := ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
    rw [hoe₁_x, hfx] at hfx₁
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = (w + 1) ::ₘ b_rem := by
    rw [hoe₁_y, hfy] at hfy₁
    exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ c_rem := by rw [hfz₁, hfz, multiset_add_singleton]
  have hnx₁ : ¬ (ext0 x).SameCycle (y e₁).succ 0 := ext0_not_sameCycle_zero x (y e₁)
  have hoLx₁_ye₂ : oL x₁ (y₁ e₂.succ) = f + 1 := by
    have hleft : oL x₁ (y e₁).succ = f + 1 := by
      rw [oL_mul_swap_left (ext0 x) hnx₁, ext0_oL_succ, ext0_oL_zero, hoe₁_x]
    by_cases heq : e₂ = e₁
    · subst heq
      have hy1_val : y₁ e₂.succ = 0 := by
        show ext0 y (swap e₂.succ 0 e₂.succ) = 0; rw [swap_apply_left, ext0_zero]
      rw [hy1_val]
      have hsc0 : x₁.SameCycle (y e₂).succ 0 :=
        (sameCycle_mul_swap (ext0 x) hnx₁ 0).mpr (Or.inr (SameCycle.refl _ 0))
      rw [← oL_of_sameCycle hsc0, hleft]
    · have hne : e₂.succ ≠ e₁.succ := fun h => heq (Fin.succ_injective _ h)
      have hy1_val : y₁ e₂.succ = (y e₂).succ := by
        show ext0 y (swap e₁.succ 0 e₂.succ) = (y e₂).succ
        rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e₂), ext0_succ]
      rw [hy1_val]
      have hsc_e : (ext0 x).SameCycle (y e₁).succ (y e₂).succ :=
        (ext0_sameCycle_succ x (y e₁) (y e₂)).mpr (he₁_x.symm.trans he₂_x)
      have hsc1 : x₁.SameCycle (y e₁).succ (y e₂).succ :=
        (sameCycle_mul_swap (ext0 x) hnx₁ (y e₂).succ).mpr (Or.inl hsc_e)
      rw [← oL_of_sameCycle hsc1, hleft]
  have hoLz₁_e₂ : oL z₁ e₂.succ = v := (hoLz₁_succ e₂).1.trans hoe₂_z
  rcases lift_opB hxyz₁ htr₁ e₂.succ with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hoLy₂_0, hoLz₂_0, hz₂_sc0, hz₂_other, _, hy₂_succ⟩
  set t₂ := swap e₂.succ.succ (0 : Fin (d + 2))
  set ty₂ := swap (y₁ e₂.succ).succ (0 : Fin (d + 2))
  set x₂ := ext0 x₁ * ty₂
  set y₂ := ext0 y₁
  set z₂ := t₂ * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
    rw [hoLx₁_ye₂, hfx₁_eq] at hfx₂
    have hsub : d + 2 - (f + 2) = d - f := by omega
    rw [hsub]
    exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
  have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ (w + 1) ::ₘ b_rem := by rw [hfy₂, hfy₁_eq, multiset_add_singleton]
  have hfz₂_eq : fullCycleType z₂ = 1 ::ₘ (v + 1) ::ₘ c_rem := by
    rw [hoLz₁_e₂, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
  set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
  set p₂ : Fin (d + 2) := 0
  have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
  have hnz₁ : ¬ z₁.SameCycle e₂.succ 0 := ext0_not_sameCycle_zero z e₂
  have hz₂_p₁ := hz₂_other (0 : Fin (d + 1)) hnz₁
  have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz₂_sc0.trans hsc.symm)
  have hoLy₂_p₁ : oL y₂ p₁ = w + 1 := by rw [(hy₂_succ 0).1, hoLy₁_0, hoe₁_y]
  have hoLz₂_p₁ : oL z₂ p₁ = 1 := by rw [hz₂_p₁.1, hoLz₁_0]
  have hoLz₂_p₂ : oL z₂ p₂ = v + 1 := by rw [hoLz₂_0, hoLz₁_e₂]
  rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
  have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = (w + 2) ::ₘ b_rem := by
    rw [hoLy₂_p₁, hoLy₂_0, hfy₂_eq] at hfy₃
    have hpair : ({w + 1, 1} : Multiset ℕ) = {w + 1} + {1} := rfl
    rw [hpair] at hfy₃
    exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = (v + 2) ::ₘ c_rem := by
    rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
    have hpair : ({1, v + 1} : Multiset ℕ) = {1} + {v + 1} := rfl
    rw [hpair] at hfz₃
    exact add_right_cancel (by rw [hfz₃, show 1 + (v + 1) = v + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  have hoLy₃_p₂ : oL (y₂ * swap p₁ p₂) p₂ = w + 2 := by
    have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hoLy₂_0]
  have hoLz₃_p₂ : oL (swap p₁ p₂ * z₂) p₂ = v + 2 := by
    have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
  exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
    hoLy₃_p₂, hoLz₃_p₂⟩

/-- Iterate `lift_opA` `t` times on a marked edge `(w, v)` of `HasR1Edge` (preserving `f`, adding `t`
    to `d`, `w`, `v`). -/
private lemma hasR1Edge_lift_opA_iter (t : ℕ) :
    ∀ {d f w v : ℕ} {br cr : Multiset ℕ}, f ≤ d →
    HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v →
    HasR1Edge (d + t) f ((w + t) ::ₘ br) ((v + t) ::ₘ cr) (w + t) (v + t) := by
  induction t with
  | zero => intro d f w v br cr _ hr; simpa using hr
  | succ t ih =>
    intro d f w v br cr hfd hr
    rcases ih hfd hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_same, _, hz_same⟩
    have hfx_eq : fullCycleType (swap u.succ 0 * ext0 x * swap u.succ 0) =
        f ::ₘ Multiset.replicate (d + t + 1 - f) 1 := by
      rw [hfx', hfx, Multiset.cons_add]
      have hrep : Multiset.replicate (d + t - f) 1 + {1} = Multiset.replicate (d + t + 1 - f) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [hrep]
    have hfy_eq : fullCycleType (swap u.succ 0 * ext0 y) = (w + t + 1) ::ₘ br := by
      rw [hyu, hfy] at hfy'
      exact add_right_cancel (by rw [hfy']; simp only [← Multiset.singleton_add]; abel)
    have hfz_eq : fullCycleType (ext0 z * swap u.succ 0) = (v + t + 1) ::ₘ cr := by
      rw [hzu, hfz] at hfz'
      exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
    exact hasR1Edge_cast (by omega) rfl ⟨_, _, _, u.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
      by rw [(hy_same u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_same u (SameCycle.refl _ _)).1, hzu]; omega⟩

/-- Lift a disjoint cycle pair `(w', v')` by a handle lift (`+2` to `d, f, w', v'`) followed by `t`
    applications of `lift_opA` (`+t` to `d, w', v'`), while preserving a marked edge `(w, v)`. -/
private lemma hasR1Edge_lift_handle_2_opA_preserve (t : ℕ) {d f w v w' v' : ℕ}
    {br cr : Multiset ℕ} (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) (v ::ₘ v' ::ₘ cr) w v) :
    HasR1Edge (d + 2 + t) (f + 2) (w ::ₘ (w' + 2 + t) ::ₘ br) (v ::ₘ (v' + 2 + t) ::ₘ cr) w v := by
  have hstep0 : ∃ (x y z : Perm (Fin (d + 2))) (u e : Fin (d + 2)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 ∧
      fullCycleType y = w ::ₘ (w' + 2) ::ₘ br ∧
      fullCycleType z = v ::ₘ (v' + 2) ::ₘ cr ∧
      oL y u = w ∧ oL z u = v ∧ oL y e = w' + 2 ∧ oL z e = v' + 2 ∧
      ¬ y.SameCycle e u ∧ ¬ z.SameCycle e u := by
    rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
    rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₁, hny_u, hu₁⟩
    rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨u₂, hnz_u, hu₂⟩
    rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
    rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₂ with ⟨e₂, he₂_z, he₂_x⟩
    have hoe₁_y : oL y e₁ = w' := (oL_of_sameCycle he₁_y).symm.trans hu₁
    have hoe₂_z : oL z e₂ = v' := (oL_of_sameCycle he₂_z).symm.trans hu₂
    have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
    have hny_e1u : ¬ y.SameCycle e₁ u := fun h => hny_u (he₁_y.trans h).symm
    have hnz_e2u : ¬ z.SameCycle e₂ u := fun h => hnz_u (he₂_z.trans h).symm
    rcases lift_opW hxyz htr e₁ with
      ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hoLy₁_0, hoLz₁_0, hy1_sc0, hy1_other, _, hoLz₁_succ⟩
    set x₁ := ext0 x * swap (y e₁).succ (0 : Fin (d + 1))
    set y₁ := ext0 y * swap e₁.succ (0 : Fin (d + 1))
    set z₁ := ext0 z
    have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
      rw [hoe₁_x, hfx] at hfx₁
      exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
    have hfy₁_eq : fullCycleType y₁ = w ::ₘ (w' + 1) ::ₘ br := by
      rw [hoe₁_y, hfy] at hfy₁
      exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
    have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ v' ::ₘ cr := by rw [hfz₁, hfz, multiset_add_singleton]
    have hnx₁ : ¬ (ext0 x).SameCycle (y e₁).succ 0 := ext0_not_sameCycle_zero x (y e₁)
    have hoLx₁_ye₂ : oL x₁ (y₁ e₂.succ) = f + 1 := by
      have hleft : oL x₁ (y e₁).succ = f + 1 := by
        rw [oL_mul_swap_left (ext0 x) hnx₁, ext0_oL_succ, ext0_oL_zero, hoe₁_x]
      by_cases heq : e₂ = e₁
      · subst heq
        have hy1_val : y₁ e₂.succ = 0 := by
          show ext0 y (swap e₂.succ 0 e₂.succ) = 0; rw [swap_apply_left, ext0_zero]
        rw [hy1_val]
        have hsc0 : x₁.SameCycle (y e₂).succ 0 :=
          (sameCycle_mul_swap (ext0 x) hnx₁ 0).mpr (Or.inr (SameCycle.refl _ 0))
        rw [← oL_of_sameCycle hsc0, hleft]
      · have hne : e₂.succ ≠ e₁.succ := fun h => heq (Fin.succ_injective _ h)
        have hy1_val : y₁ e₂.succ = (y e₂).succ := by
          show ext0 y (swap e₁.succ 0 e₂.succ) = (y e₂).succ
          rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e₂), ext0_succ]
        rw [hy1_val]
        have hsc_e : (ext0 x).SameCycle (y e₁).succ (y e₂).succ :=
          (ext0_sameCycle_succ x (y e₁) (y e₂)).mpr (he₁_x.symm.trans he₂_x)
        have hsc1 : x₁.SameCycle (y e₁).succ (y e₂).succ :=
          (sameCycle_mul_swap (ext0 x) hnx₁ (y e₂).succ).mpr (Or.inl hsc_e)
        rw [← oL_of_sameCycle hsc1, hleft]
    have hoLz₁_e₂ : oL z₁ e₂.succ = v' := (hoLz₁_succ e₂).1.trans hoe₂_z
    rcases lift_opB hxyz₁ htr₁ e₂.succ with
      ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hoLy₂_0, hoLz₂_0, hz₂_sc0, hz₂_other, _, hy₂_succ⟩
    set x₂ := ext0 x₁ * swap (y₁ e₂.succ).succ (0 : Fin (d + 2))
    set y₂ := ext0 y₁
    set z₂ := swap e₂.succ.succ (0 : Fin (d + 2)) * ext0 z₁
    have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
      rw [hoLx₁_ye₂, hfx₁_eq] at hfx₂
      rw [show d + 2 - (f + 2) = d - f by omega]
      exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
    have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ w ::ₘ (w' + 1) ::ₘ br := by
      rw [hfy₂, hfy₁_eq, multiset_add_singleton]
    have hfz₂_eq : fullCycleType z₂ = 1 ::ₘ v ::ₘ (v' + 1) ::ₘ cr := by
      rw [hoLz₁_e₂, hfz₁_eq] at hfz₂
      exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
    set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
    set p₂ : Fin (d + 2) := 0
    have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
    have hnz₁ : ¬ z₁.SameCycle e₂.succ 0 := ext0_not_sameCycle_zero z e₂
    have hz₂_p₁ := hz₂_other (0 : Fin (d + 1)) hnz₁
    have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz₂_sc0.trans hsc.symm)
    have hoLy₂_p₁ : oL y₂ p₁ = w' + 1 := by rw [(hy₂_succ 0).1, hoLy₁_0, hoe₁_y]
    have hoLz₂_p₁ : oL z₂ p₁ = 1 := by rw [hz₂_p₁.1, hoLz₁_0]
    have hoLz₂_p₂ : oL z₂ p₂ = v' + 1 := by rw [hoLz₂_0, hoLz₁_e₂]
    rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
    have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = w ::ₘ (w' + 2) ::ₘ br := by
      rw [hoLy₂_p₁, hoLy₂_0, hfy₂_eq] at hfy₃
      have hpair : ({w' + 1, 1} : Multiset ℕ) = {w' + 1} + {1} := rfl
      rw [hpair] at hfy₃
      exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
    have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = v ::ₘ (v' + 2) ::ₘ cr := by
      rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
      have hpair : ({1, v' + 1} : Multiset ℕ) = {1} + {v' + 1} := rfl
      rw [hpair] at hfz₃
      exact add_right_cancel (by rw [hfz₃, show 1 + (v' + 1) = v' + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
    have hny₂_p1u : ¬ y₂.SameCycle p₁ u.succ.succ := by
      intro hsc
      have h1 : y₁.SameCycle 0 u.succ := ((hy₂_succ 0).2 u.succ).mp hsc
      exact (hy1_other u hny_e1u).2 (hy1_sc0.trans h1)
    have hny₂_p2u : ¬ y₂.SameCycle p₂ u.succ.succ := fun h => ext0_not_sameCycle_zero y₁ u.succ h.symm
    have hnz1_e2u : ¬ z₁.SameCycle e₂.succ u.succ := fun h => hnz_e2u ((hoLz₁_succ e₂).2 u |>.mp h)
    have hnz₂_u := hz₂_other u.succ hnz1_e2u
    have hnz₂_p1u : ¬ z₂.SameCycle p₁ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_swap_zero_mul_iff z₁ e₂.succ 0 u.succ).mp hsc
      exact ext0_not_sameCycle_zero z u h1.symm
    have hnz₂_p2u : ¬ z₂.SameCycle p₂ u.succ.succ := fun h => hnz₂_u.2 (hz₂_sc0.trans h)
    have hoLy₃_u : oL (y₂ * swap p₁ p₂) u.succ.succ = w := by
      rw [oL_mul_swap_other y₂ hny₂_p1u hny₂_p2u, (hy₂_succ u.succ).1, (hy1_other u hny_e1u).1, hyu]
    have hoLz₃_u : oL (swap p₁ p₂ * z₂) u.succ.succ = v := by
      rw [oL_swap_mul_other z₂ hnz₂_p1u hnz₂_p2u, hnz₂_u.1, (hoLz₁_succ u).1, hzu]
    have hoLy₃_p2 : oL (y₂ * swap p₁ p₂) p₂ = w' + 2 := by
      have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hoLy₂_0]
    have hoLz₃_p2 : oL (swap p₁ p₂ * z₂) p₂ = v' + 2 := by
      have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
    have hny₃_p2u : ¬ (y₂ * swap p₁ p₂).SameCycle p₂ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rcases (sameCycle_mul_swap y₂ hny₂ u.succ.succ).mp (h1.trans hsc) with ha | hb
      · exact hny₂_p1u ha
      · exact hny₂_p2u hb
    have hnz₃_p2u : ¬ (swap p₁ p₂ * z₂).SameCycle p₂ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rcases (sameCycle_swap_mul z₂ hnz₂ u.succ.succ).mp (h1.trans hsc) with ha | hb
      · exact hnz₂_p1u ha
      · exact hnz₂_p2u hb
    exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, u.succ.succ, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
      hoLy₃_u, hoLz₃_u, hoLy₃_p2, hoLz₃_p2, hny₃_p2u, hnz₃_p2u⟩
  have hiter : ∀ k : ℕ, ∃ (x y z : Perm (Fin (d + 2 + k))) (u e : Fin (d + 2 + k)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (f + 2) ::ₘ Multiset.replicate (d + 2 + k - (f + 2)) 1 ∧
      fullCycleType y = w ::ₘ (w' + 2 + k) ::ₘ br ∧
      fullCycleType z = v ::ₘ (v' + 2 + k) ::ₘ cr ∧
      oL y u = w ∧ oL z u = v ∧ oL y e = w' + 2 + k ∧ oL z e = v' + 2 + k ∧
      ¬ y.SameCycle e u ∧ ¬ z.SameCycle e u := by
    intro k
    induction k with
    | zero => simpa using hstep0
    | succ k ih =>
      rcases ih with ⟨x, y, z, u, e, hxyz, htr, hfx, hfy, hfz, hyu, hzu, hye, hze, hny, hnz⟩
      rcases lift_opA hxyz htr e with
        ⟨hxyz', htr', hfx', hfy', hfz', hy_other, hy_same, hz_other, hz_same⟩
      have hfx_eq : fullCycleType (swap e.succ 0 * ext0 x * swap e.succ 0) =
          (f + 2) ::ₘ Multiset.replicate (d + 2 + k + 1 - (f + 2)) 1 := by
        rw [hfx', hfx, Multiset.cons_add]
        have hrep : Multiset.replicate (d + 2 + k - (f + 2)) 1 + {1} =
            Multiset.replicate (d + 2 + k + 1 - (f + 2)) 1 := by
          rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
        rw [hrep]
      have hfy_eq : fullCycleType (swap e.succ 0 * ext0 y) = w ::ₘ (w' + 2 + (k + 1)) ::ₘ br := by
        rw [hye, hfy] at hfy'
        exact add_right_cancel (by rw [hfy', show w' + 2 + (k + 1) = w' + 2 + k + 1 by omega]; simp only [← Multiset.singleton_add]; abel)
      have hfz_eq : fullCycleType (ext0 z * swap e.succ 0) = v ::ₘ (v' + 2 + (k + 1)) ::ₘ cr := by
        rw [hze, hfz] at hfz'
        exact add_right_cancel (by rw [hfz', show v' + 2 + (k + 1) = v' + 2 + k + 1 by omega]; simp only [← Multiset.singleton_add]; abel)
      refine ⟨_, _, _, u.succ, e.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
        (hy_other u hny).1.trans hyu, (hz_other u hnz).1.trans hzu,
        by rw [(hy_same e (SameCycle.refl _ _)).1, hye]; omega,
        by rw [(hz_same e (SameCycle.refl _ _)).1, hze]; omega,
        (hy_other u hny).2, (hz_other u hnz).2⟩
  rcases hiter t with ⟨x, y, z, u, _, hxyz, htr, hfx, hfy, hfz, hyu, hzu, _, _, _, _⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

/-- Generalized single-cycle torus gluing onto `HasR1`, allowing `f = 1` and `b_rem = 0`. -/
private lemma hasR1_glue_torus_gen {d d₂ f w w₂ : ℕ} {b_rem c b₂_rem c₂ : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1 d f (w ::ₘ b_rem) c)
    {x₂ y₂ z₂ : Perm (Fin d₂)} (u₂ : Fin d₂)
    (hxyz₂ : x₂ * y₂ * z₂ = 1) (htr₂ : Transitive x₂ y₂ z₂)
    (hfx₂ : fullCycleType x₂ = {d₂})
    (hfy₂ : fullCycleType y₂ = w₂ ::ₘ b₂_rem)
    (hfz₂ : fullCycleType z₂ = c₂)
    (hou₂ : oL y₂ u₂ = w₂) :
    HasR1 (d + d₂) (f + d₂) ((w + w₂) ::ₘ (b_rem + b₂_rem)) (c + c₂) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨u₁, hu₁⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  have hoe₁_y : oL y e₁ = w := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  have hox₂ : oL x₂ (y₂ u₂) = d₂ := oL_eq_of_fullCycleType_singleton hfx₂ (y₂ u₂)
  set i₁ := finSumFinEquiv (Sum.inl e₁)
  set i₂ := finSumFinEquiv (Sum.inr u₂)
  set j₁ := finSumFinEquiv (Sum.inl (y e₁))
  set j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
  have hnx : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y e₁) (y₂ u₂)
  have hny : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ e₁ u₂
  have hfx' : fullCycleType (permSum x x₂ * swap j₁ j₂) =
      (f + d₂) ::ₘ Multiset.replicate (d + d₂ - (f + d₂)) 1 := by
    have h := fullCycleType_mul_swap (permSum x x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_x, hox₂, hfx, hfx₂] at h
    have hpair : ({f, d₂} : Multiset ℕ) = {f} + {d₂} := rfl
    rw [hpair] at h; rw [show d + d₂ - (f + d₂) = d - f by omega]
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hfy' : fullCycleType (permSum y y₂ * swap i₁ i₂) = (w + w₂) ::ₘ (b_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_y, hou₂, hfy, hfy₂] at h
    have hpair : ({w, w₂} : Multiset ℕ) = {w} + {w₂} := rfl
    rw [hpair] at h
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  exact ⟨permSum x x₂ * swap j₁ j₂, permSum y y₂ * swap i₁ i₂, permSum z z₂,
    permSum_glue_alg hxyz hxyz₂ e₁ u₂, permSum_glue_transitive hxyz hxyz₂ htr htr₂ e₁ u₂,
    hfx', hfy', by rw [permSum_fullCycleType, hfz, hfz₂]⟩

/-- Single-cycle torus gluing preserving a disjoint marked edge `(w, v)`. -/
private lemma hasR1Edge_glue_torus_preserve {d d₂ f w v w' w₂ : ℕ}
    {br c b₂_rem c₂ : Multiset ℕ} (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) c w v)
    {x₂ y₂ z₂ : Perm (Fin d₂)} (u₂ : Fin d₂)
    (hxyz₂ : x₂ * y₂ * z₂ = 1) (htr₂ : Transitive x₂ y₂ z₂)
    (hfx₂ : fullCycleType x₂ = {d₂}) (hfy₂ : fullCycleType y₂ = w₂ ::ₘ b₂_rem)
    (hfz₂ : fullCycleType z₂ = c₂) (hou₂ : oL y₂ u₂ = w₂) :
    HasR1Edge (d + d₂) (f + d₂) (w ::ₘ (w' + w₂) ::ₘ (br + b₂_rem)) (c + c₂) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₁, hny_u, hu₁⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  have hoe₁_y : oL y e₁ = w' := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  have hox₂ : oL x₂ (y₂ u₂) = d₂ := oL_eq_of_fullCycleType_singleton hfx₂ (y₂ u₂)
  set i₁ := finSumFinEquiv (Sum.inl e₁)
  set i₂ := finSumFinEquiv (Sum.inr u₂)
  set j₁ := finSumFinEquiv (Sum.inl (y e₁))
  set j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
  set u' := finSumFinEquiv (Sum.inl u : Fin d ⊕ Fin d₂)
  have hnx : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y e₁) (y₂ u₂)
  have hny : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ e₁ u₂
  have hfx' : fullCycleType (permSum x x₂ * swap j₁ j₂) =
      (f + d₂) ::ₘ Multiset.replicate (d + d₂ - (f + d₂)) 1 := by
    have h := fullCycleType_mul_swap (permSum x x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_x, hox₂, hfx, hfx₂] at h
    have hpair : ({f, d₂} : Multiset ℕ) = {f} + {d₂} := rfl
    rw [hpair] at h; rw [show d + d₂ - (f + d₂) = d - f by omega]
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hfy' : fullCycleType (permSum y y₂ * swap i₁ i₂) = w ::ₘ (w' + w₂) ::ₘ (br + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_y, hou₂, hfy, hfy₂] at h
    have hpair : ({w', w₂} : Multiset ℕ) = {w'} + {w₂} := rfl
    rw [hpair] at h
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hny_u1 : ¬ (permSum y y₂).SameCycle i₁ u' := fun h =>
    hny_u (he₁_y.trans ((permSum_sameCycle_inl y y₂ e₁ u).mp h)).symm
  have hny_u2 : ¬ (permSum y y₂).SameCycle i₂ u' := fun h =>
    permSum_not_sameCycle_lr y y₂ u u₂ h.symm
  exact ⟨permSum x x₂ * swap j₁ j₂, permSum y y₂ * swap i₁ i₂, permSum z z₂, u',
    permSum_glue_alg hxyz hxyz₂ e₁ u₂, permSum_glue_transitive hxyz hxyz₂ htr htr₂ e₁ u₂,
    hfx', hfy', by rw [permSum_fullCycleType, hfz, hfz₂],
    by rw [oL_mul_swap_other (permSum y y₂) hny_u1 hny_u2, permSum_oL_inl, hyu],
    by rw [permSum_oL_inl, hzu]⟩

/-- Concrete genus-1 torus `T4 = ({4}, {4}, {2, 2})`. -/
private lemma torus_T4_data :
    ∃ (x y z : Perm (Fin 4)) (u : Fin 4),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {4} ∧ fullCycleType y = 4 ::ₘ 0 ∧ fullCycleType z = {2, 2} ∧ oL y u = 4 := by
  let x : Perm (Fin 4) := formPermProd [[0, 1, 2, 3]]
  let y : Perm (Fin 4) := formPermProd [[0, 1, 2, 3]]
  let z : Perm (Fin 4) := formPermProd [[0, 2], [1, 3]]
  have hfx : fullCycleType x = {4} := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3]] : List (List (Fin 4))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  refine ⟨x, y, z, 0, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    hfx, hfx, ?_, oL_eq_of_fullCycleType_singleton hfx 0⟩
  have hc := cycleType_formPermProd ([[0, 2], [1, 3]] : List (List (Fin 4))) (by decide) (by decide) (by decide)
  simp only [fullCycleType, z, hc]; decide

/-- Concrete genus-1 torus `T6 = ({6}, {4, 2}, {2, 2, 2})`. -/
private lemma torus_T6_data :
    ∃ (x y z : Perm (Fin 6)) (u : Fin 6),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {6} ∧ fullCycleType y = 2 ::ₘ {4} ∧ fullCycleType z = {2, 2, 2} ∧ oL y u = 2 := by
  let x : Perm (Fin 6) := formPermProd [[0, 1, 2, 3, 4, 5]]
  let y : Perm (Fin 6) := formPermProd [[0, 3], [1, 2, 4, 5]]
  let z : Perm (Fin 6) := formPermProd [[0, 4], [1, 3], [2, 5]]
  refine ⟨x, y, z, 0, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    ?_, ?_, ?_, oL_eq_two_of_involution (by decide) (by decide)⟩
  · have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 3], [1, 2, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 4], [1, 3], [2, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide

/-- Concrete genus-1 torus `T8 = ({8}, {3, 3, 2}, {2, 2, 2, 2})`. -/
private lemma torus_T8_data :
    ∃ (x y z : Perm (Fin 8)) (u : Fin 8),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {8} ∧ fullCycleType y = 2 ::ₘ {3, 3} ∧ fullCycleType z = {2, 2, 2, 2} ∧ oL y u = 2 := by
  let x : Perm (Fin 8) := formPermProd [[0, 1, 2, 3, 4, 5, 6, 7]]
  let y : Perm (Fin 8) := formPermProd [[0, 3, 5], [1, 4, 7], [2, 6]]
  let z : Perm (Fin 8) := formPermProd [[0, 4], [1, 5], [2, 7], [3, 6]]
  refine ⟨x, y, z, 2, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    ?_, ?_, ?_, oL_eq_two_of_involution (by decide) (by decide)⟩
  · have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5, 6, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 3, 5], [1, 4, 7], [2, 6]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 4], [1, 5], [2, 7], [3, 6]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide

/-- Explicit genus-1 base map `T5 = ({5}, {2, 3}, {3, 2})` with marked edge `(2, 3)`. -/
private lemma hasR1Edge_T5_23 : HasR1Edge 5 5 {2, 3} {3, 2} 2 3 := by
  let x : Perm (Fin 5) := formPermProd [[0, 1, 2, 3, 4]]
  let y : Perm (Fin 5) := formPermProd [[0, 2], [1, 3, 4]]
  let z : Perm (Fin 5) := formPermProd [[0, 3], [1, 2, 4]]
  have hxyz : x * y * z = 1 := Equiv.ext (fun v => by fin_cases v <;> decide)
  have htr : Transitive x y z := transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide)
  have hfx : fullCycleType x = 5 ::ₘ Multiset.replicate (5 - 5) 1 := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  have hfy : fullCycleType y = {2, 3} := by
    have hc := cycleType_formPermProd ([[0, 2], [1, 3, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  have hfz : fullCycleType z = {3, 2} := by
    have hc := cycleType_formPermProd ([[0, 3], [1, 2, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide
  have hy2 : oL y 2 = 2 := oL_eq_two_of_involution (by decide) (by decide)
  have hz2 : oL z 2 = 3 := by
    have hmem : oL z 2 ∈ ({3, 2} : Multiset ℕ) := hfz ▸ oL_mem_fullCycleType z 2
    have hne2 : oL z 2 ≠ 2 := by
      intro h2
      have hsub : ({2, z 2} : Finset (Fin 5)) ⊆ orbSet z 2 := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]; exact self_mem_orbSet z 2
        · rw [hv]; exact mem_orbSet.mpr ⟨1, by simp⟩
      have hne : (2 : Fin 5) ≠ z 2 := by decide
      have heq : ({2, z 2} : Finset (Fin 5)) = orbSet z 2 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact le_of_eq h2)
      have hz22 : z (z 2) ∈ ({2, z 2} : Finset (Fin 5)) := by
        rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [pow_two]⟩
      have hne_a : z (z 2) ≠ 2 := by decide
      have hne_b : z (z 2) ≠ z 2 := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz22
      exact hz22.elim hne_a hne_b
    simp at hmem; omega
  exact ⟨x, y, z, 2, hxyz, htr, hfx, hfy, hfz, hy2, hz2⟩

/-- Explicit genus-1 base map `T6_33 = ({6}, {2, 2, 2}, {3, 3})` with marked edge `(2, 3)`. -/
private lemma hasR1Edge_T6_33 : HasR1Edge 6 6 {2, 2, 2} {3, 3} 2 3 := by
  let x : Perm (Fin 6) := formPermProd [[0, 1, 2, 3, 4, 5]]
  let y : Perm (Fin 6) := formPermProd [[0, 3], [1, 4], [2, 5]]
  let z : Perm (Fin 6) := formPermProd [[0, 2, 4], [1, 3, 5]]
  have hxyz : x * y * z = 1 := Equiv.ext (fun v => by fin_cases v <;> decide)
  have htr : Transitive x y z := transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide)
  have hfx : fullCycleType x = 6 ::ₘ Multiset.replicate (6 - 6) 1 := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  have hfy : fullCycleType y = {2, 2, 2} := by
    have hc := cycleType_formPermProd ([[0, 3], [1, 4], [2, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  have hfz : fullCycleType z = {3, 3} := by
    have hc := cycleType_formPermProd ([[0, 2, 4], [1, 3, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide
  have hy0 : oL y 0 = 2 := oL_eq_two_of_involution (by decide) (by decide)
  have hz0 : oL z 0 = 3 := by
    have hmem : oL z 0 ∈ ({3, 3} : Multiset ℕ) := hfz ▸ oL_mem_fullCycleType z 0
    simp at hmem; omega
  exact ⟨x, y, z, 0, hxyz, htr, hfx, hfy, hfz, hy0, hz0⟩

/-- `lift_opB` on `HasR1`, creating a marked `(1, v + 1)` edge at dart `0`. -/
private lemma hasR1_lift_opB {d f v : ℕ} {b cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1 d f b (v ::ₘ cr)) :
    HasR1Edge (d + 1) (f + 1) (1 ::ₘ b) ((v + 1) ::ₘ cr) 1 (v + 1) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v cr) with ⟨u₀, hu₀⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hez, hex⟩
  have hoe_z : oL z e = v := (oL_of_sameCycle hez).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  rcases lift_opB hxyz htr e with ⟨hxyz', htr', hfx', hfy', hfz', hoLy0, hoLz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x * swap (y e).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx'; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  have hfy_eq : fullCycleType (ext0 y) = 1 ::ₘ b := by rw [hfy', hfy, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap e.succ 0 * ext0 z) = (v + 1) ::ₘ cr := by
    rw [hoe_z, hfz] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, 0, hxyz', htr', hfx_eq, hfy_eq, hfz_eq, hoLy0, by rw [hoLz0, hoe_z]⟩

/-- `lift_opB` on `HasR1Edge`, adding `1` to `b` and `+1` to a disjoint `v' ∈ cr`, preserving `(w, v)`. -/
private lemma hasR1Edge_lift_opB_preserve {d f w v v' : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1Edge d f (w ::ₘ br) (v ::ₘ v' ::ₘ cr) w v) :
    HasR1Edge (d + 1) (f + 1) (w ::ₘ 1 ::ₘ br) (v ::ₘ (v' + 1) ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨u₀, hnz_u, hu₀⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hez, hex⟩
  have hoe_z : oL z e = v' := (oL_of_sameCycle hez).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  have hnz_eu : ¬ z.SameCycle e u := fun h => hnz_u (hez.trans h).symm
  rcases lift_opB hxyz htr e with ⟨hxyz', htr', hfx', hfy', hfz', _, _, _, hz_other, _, hy_succ⟩
  have hfx_eq : fullCycleType (ext0 x * swap (y e).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx'; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  have hfy_eq : fullCycleType (ext0 y) = w ::ₘ 1 ::ₘ br := by
    rw [hfy', hfy, multiset_add_singleton, Multiset.cons_swap]
  have hfz_eq : fullCycleType (swap e.succ 0 * ext0 z) = v ::ₘ (v' + 1) ::ₘ cr := by
    rw [hoe_z, hfz] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, u.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
    (hy_succ u).1.trans hyu, (hz_other u hnz_eu).1.trans hzu⟩

/-- Composite `lift_opA ∘ lift_opW` on `HasR1`: adds `+2` to `d` and `w`, `+1` to `f`, and `2` to `c`. -/
private lemma hasR1_lift_opWA {d f w : ℕ} {br c : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1 d f (w ::ₘ br) c) :
    HasR1 (d + 2) (f + 1) ((w + 2) ::ₘ br) (2 ::ₘ c) := by
  have h1 := hasR1Edge_symm (hasR1_lift_opB hf1 hfd (hasR1_symm hr))
  have h2 := hasR1Edge_lift_opA_iter 1 (by omega) h1
  rcases h2 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
  exact ⟨x, y, z, hxyz, htr, hfx, by simpa [add_assoc] using hfy, by simpa using hfz⟩

/-- Composite `lift_opA ∘ lift_opW` preserving a disjoint marked edge `(w, v)`. -/
private lemma hasR1Edge_lift_opWA_preserve {d f w v w' : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) (v ::ₘ cr) w v) :
    HasR1Edge (d + 2) (f + 1) (w ::ₘ (w' + 2) ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₀, hny_u, hu₀⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hey, hex⟩
  have hoe_y : oL y e = w' := (oL_of_sameCycle hey).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  have hny_eu : ¬ y.SameCycle e u := fun h => hny_u (hey.trans h).symm
  rcases lift_opW hxyz htr e with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, hy1_sc0, hy1_other, _, hz1_succ⟩
  set x₁ := ext0 x * swap (y e).succ (0 : Fin (d + 1))
  set y₁ := ext0 y * swap e.succ (0 : Fin (d + 1))
  set z₁ := ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx₁; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = w ::ₘ (w' + 1) ::ₘ br := by
    rw [hoe_y, hfy] at hfy₁
    exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ cr := by rw [hfz₁, hfz, multiset_add_singleton]
  have hny1 : ¬ y₁.SameCycle 0 u.succ := fun h => (hy1_other u hny_eu).2 (hy1_sc0.trans h)
  have hnz1 : ¬ z₁.SameCycle 0 u.succ := fun h => ext0_not_sameCycle_zero z u h.symm
  rcases lift_opA hxyz₁ htr₁ 0 with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_other, _, hz2_other, _⟩
  have hfx₂_eq : fullCycleType (swap (0 : Fin (d + 1)).succ 0 * ext0 x₁ * swap (0 : Fin (d + 1)).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 2 - (f + 1)) 1 := by
    rw [hfx₂, hfx₁_eq, Multiset.cons_add]
    have hrep : Multiset.replicate (d + 1 - (f + 1)) 1 + {1} = Multiset.replicate (d + 2 - (f + 1)) 1 := by
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
    rw [hrep]
  have hfy₂_eq : fullCycleType (swap (0 : Fin (d + 1)).succ 0 * ext0 y₁) = w ::ₘ (w' + 2) ::ₘ br := by
    rw [hy1_0, hoe_y, hfy₁_eq] at hfy₂
    exact add_right_cancel (by rw [hfy₂, show w' + 1 + 1 = w' + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  have hfz₂_eq : fullCycleType (ext0 z₁ * swap (0 : Fin (d + 1)).succ 0) = v ::ₘ 2 ::ₘ cr := by
    rw [hz1_0, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, u.succ.succ, hxyz₂, htr₂, hfx₂_eq, hfy₂_eq, hfz₂_eq,
    (hy2_other u.succ hny1).1.trans ((hy1_other u hny_eu).1.trans hyu),
    (hz2_other u.succ hnz1).1.trans ((hz1_succ u).1.trans hzu)⟩

/-- Construct a marked `(2, v)` edge for `v ≥ 4` from `HasR1 d f br (1 ::ₘ (v - 3) ::ₘ cr)` via
    two `lift_opB` steps and `raise_genus_merge_yz`. -/
private lemma hasR1Edge_w2_ge4 {d f v : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hv4 : 4 ≤ v)
    (hr : HasR1 d f br (1 ::ₘ (v - 3) ::ₘ cr)) :
    HasR1Edge (d + 2) (f + 2) (2 ::ₘ br) (v ::ₘ cr) 2 v := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self 1 _) with ⟨u₁, hu₁⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_z, he₁_x⟩
  have hoe₁_z : oL z e₁ = 1 := (oL_of_sameCycle he₁_z).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  rcases lift_opB hxyz htr e₁ with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  set x₁ := ext0 x * swap (y e₁).succ (0 : Fin (d + 1))
  set y₁ := ext0 y
  set z₁ := swap e₁.succ (0 : Fin (d + 1)) * ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe₁_x, hfx] at hfx₁; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = 1 ::ₘ br := by rw [hfy₁, hfy, multiset_add_singleton]
  have hfz₁_eq : fullCycleType z₁ = 2 ::ₘ (v - 3) ::ₘ cr := by
    rw [hoe₁_z, hfz] at hfz₁
    exact add_right_cancel (by rw [hfz₁]; simp only [← Multiset.singleton_add]; abel)
  have hz1_0_eq : oL z₁ 0 = 2 := by rw [hz1_0, hoe₁_z]
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₁_eq ▸ Multiset.mem_cons_self (f + 1) _) with ⟨g₁, hg₁⟩
  rcases exists_other_elem_of_fullCycleType z₁ 0 (by rw [hz1_0_eq, hfz₁_eq]) with ⟨u₂, hnz₁_0, hu₂⟩
  rcases exists_face_dart_z_gen hxyz₁ htr₁ (by omega) hfx₁_eq hg₁ u₂ with ⟨e₂, he₂_z, he₂_x⟩
  have hoe₂_z : oL z₁ e₂ = v - 3 := (oL_of_sameCycle he₂_z).symm.trans hu₂
  have hoe₂_x : oL x₁ (y₁ e₂) = f + 1 := (oL_of_sameCycle he₂_x).symm.trans hg₁
  have hnz₁_e20 : ¬ z₁.SameCycle e₂ 0 := fun h => hnz₁_0 (he₂_z.trans h).symm
  rcases lift_opB hxyz₁ htr₁ e₂ with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_0, hz2_0, hz2_sc0, hz2_other, _, hy2_succ⟩
  set x₂ := ext0 x₁ * swap (y₁ e₂).succ (0 : Fin (d + 2))
  set y₂ := ext0 y₁
  set z₂ := swap e₂.succ (0 : Fin (d + 2)) * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
    rw [hoe₂_x, hfx₁_eq] at hfx₂; rw [show d + 2 - (f + 2) = d + 1 - (f + 1) by omega]
    exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
  have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ 1 ::ₘ br := by rw [hfy₂, hfy₁_eq, multiset_add_singleton]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ (v - 2) ::ₘ cr := by
    rw [hoe₂_z, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂, show v - 3 + 1 = v - 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
  set p₂ : Fin (d + 2) := 0
  have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
  have hz₂_p₁ := hz2_other 0 hnz₁_e20
  have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz2_sc0.trans hsc.symm)
  have hoLy₂_p₁ : oL y₂ p₁ = 1 := by rw [(hy2_succ 0).1, hy1_0]
  have hoLz₂_p₁ : oL z₂ p₁ = 2 := by rw [hz₂_p₁.1, hz1_0_eq]
  have hoLz₂_p₂ : oL z₂ p₂ = v - 2 := by rw [hz2_0, hoe₂_z]; omega
  rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
  have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = 2 ::ₘ br := by
    rw [hoLy₂_p₁, hy2_0, hfy₂_eq] at hfy₃
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at hfy₃
    exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = v ::ₘ cr := by
    rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
    have hpair : ({2, v - 2} : Multiset ℕ) = {2} + {v - 2} := rfl
    rw [hpair] at hfz₃
    exact add_right_cancel (by rw [hfz₃, show 2 + (v - 2) = v by omega]; simp only [← Multiset.singleton_add]; abel)
  have hoLy₃_0 : oL (y₂ * swap p₁ p₂) p₂ = 2 := by
    have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hy2_0]
  have hoLz₃_0 : oL (swap p₁ p₂ * z₂) p₂ = v := by
    have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
  exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
    hoLy₃_0, hoLz₃_0⟩

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2, 3, 4}`. -/
private lemma multiset_card_sum_1234_u {b : Multiset ℕ}
    (hbpos : ∀ x ∈ b, 1 ≤ x) (hb_le4 : ∀ x ∈ b, x ≤ 4) :
    b.card = b.count 1 + b.count 2 + b.count 3 + b.count 4 ∧
    b.sum = b.count 1 + 2 * b.count 2 + 3 * b.count 3 + 4 * b.count 4 := by
  have hpart := (Multiset.filter_add_not (2 ≤ ·) b).symm
  have hlt : b.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (b.count 1) 1 := by
    ext x; rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [if_neg (Ne.symm hx1)]
      split_ifs with hx2
      · rfl
      · exact Multiset.count_eq_zero.mpr (fun hm => by have := hbpos x hm; omega)
  rcases multiset_card_sum_234
      (fun x hx => (Multiset.mem_filter.mp hx).2)
      (fun x hx => hb_le4 x (Multiset.mem_filter.mp hx).1) with ⟨hge_c, hge_s⟩
  have hcnt_f : ∀ v, 2 ≤ v → (b.filter (2 ≤ ·)).count v = b.count v := fun v hv => by
    rw [Multiset.count_filter]; simp [hv]
  rw [hcnt_f 2 (by decide), hcnt_f 3 (by decide), hcnt_f 4 (by decide)] at hge_c hge_s
  have hc_eq := congrArg Multiset.card hpart
  have hs_eq := congrArg Multiset.sum hpart
  rw [hlt] at hc_eq hs_eq
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add,
    Multiset.sum_replicate, smul_eq_mul, mul_one] at hc_eq hs_eq
  rw [hge_c] at hc_eq; rw [hge_s] at hs_eq
  exact ⟨by omega, by omega⟩

/-- Star case (`|b| = 1`) of universal `HasR1` for all `h ≥ 0`, `1 ≤ f ≤ d`. -/
private lemma hasR1_star_left (h : ℕ) :
    ∀ {d f : ℕ} {c : Multiset ℕ},
    1 ≤ f → f ≤ d → c ≠ 0 → (∀ y ∈ c, 1 ≤ y) → c.sum = d →
    1 + c.card + 2 * h = f + 1 → HasR1 d f {d} c := by
  induction h with
  | zero =>
    intro d f c hf1 hfd hc0 hcpos hcsum hrh
    have hg_le : ({d} + c).gcd * c.card ≤ d := by
      have hge : ∀ y ∈ c, ({d} + c).gcd ≤ y := fun y hy =>
        dvd_le_of_pos (hcpos y hy) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
      have := multiset_sum_ge_mul_card hge
      rw [hcsum, mul_comm] at this; exact this
    have hmt := universal_multiTree (({d} : Multiset ℕ).card + c.card) rfl (by simp) hc0
      (by intro x hx; rw [Multiset.mem_singleton.mp hx]; omega) hcpos (by simp) hcsum
      (by simp only [Multiset.card_singleton]; simpa [show 1 + c.card - 1 = c.card by omega] using hg_le)
    exact hasR1_cast rfl (by simp only [Multiset.card_singleton]; omega) (hasR1_of_multiTree hmt)
  | succ h ih =>
    intro d f c hf1 hfd hc0 hcpos hcsum hrh
    by_cases hge3 : ∃ v ∈ c, 3 ≤ v
    · rcases hge3 with ⟨v, hv_mem, hv3⟩
      obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_mem
      have hc'pos : ∀ y ∈ (v - 2) ::ₘ cr, 1 ≤ y := fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy'; · omega
        · exact hcpos y (Multiset.mem_cons_of_mem hy')
      have hc'sum : ((v - 2) ::ₘ cr).sum = d - 2 := by
        rw [Multiset.sum_cons] at hcsum ⊢; omega
      have hprev := ih (d := d - 2) (f := f - 2) (c := (v - 2) ::ₘ cr)
        (by rw [Multiset.card_cons] at hrh; omega) (by omega) (by simp) hc'pos hc'sum
        (by rw [Multiset.card_cons] at hrh ⊢; omega)
      have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (w := d - 2) (v := v - 2) (b_rem := 0) (c_rem := cr)
        (by rw [Multiset.card_cons] at hrh; omega) (by omega) hprev
      rcases hl with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
      have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hcsum; omega
      have hf2 : f - 2 + 2 = f := by rw [Multiset.card_cons] at hrh; omega
      have hv2 : v - 2 + 2 = v := by omega
      exact hasR1_cast hd2 hf2 ⟨x, y, z, hxyz, htr, hfx, by simpa [hd2] using hfy, by simpa [hv2] using hfz⟩
    · push Not at hge3
      have hcle2 : ∀ y ∈ c, y ≤ 2 := fun y hy => by have := hge3 y hy; omega
      have hcs := multiset_card_sum_12 hcpos hcle2
      have hk2 : 2 ≤ c.count 2 := by clear * - hcs hcsum hfd hrh; omega
      rcases multiset_sub_replicate (m := c) (v := 2) (k := 2) hk2 with ⟨c', hc'_eq⟩
      have hc'_card : c'.card + 2 = c.card := by
        have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hc'_sum : c'.sum + 4 = d := by
        have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      by_cases hc'0 : c' = 0
      · subst hc'0
        have hd4 : d = 4 := by simpa using hc'_sum.symm
        have hf4 : f = 4 := by
          have : c.card = 2 := by simpa using hc'_card.symm
          clear * - hfd hrh hd4 this; omega
        rcases torus_T4_data with ⟨x₂, y₂, z₂, _, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _⟩
        have hrep : c = {2, 2} := by simpa using hc'_eq
        exact hasR1_cast hd4.symm hf4.symm ⟨x₂, y₂, z₂, hxyz₂, htr₂, by simpa using hfx₂,
          by simpa [hd4] using hfy₂, hrep ▸ hfz₂⟩
      · have hc'pos : ∀ y ∈ c', 1 ≤ y := fun y hy => hcpos y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))
        have hc'c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'0
        have hprev := ih (d := d - 4) (f := f - 4) (c := c')
          (by clear * - hrh hc'_card hc'c1; omega) (by clear * - hfd hrh hc'_card hc'c1 hc'_sum; omega)
          hc'0 hc'pos (by omega) (by clear * - hrh hc'_card; omega)
        rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
        have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4) (w := d - 4) (b_rem := 0)
          (by clear * - hrh hc'_card hc'c1; omega)
          (by clear * - hfd hrh hc'_card hc'c1 hc'_sum; omega) hprev
          u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
        have hd4 : d - 4 + 4 = d := by omega
        have hf4 : f - 4 + 4 = f := by clear * - hrh hc'_card hc'c1; omega
        have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
        have hres := hasR1_cast hd4 hf4 hgl
        rw [hd4, add_zero, add_comm c', ← hrep2, ← hc'_eq] at hres
        exact hres

/-- Helper: genus-1 `HasR1` when `c ⊆ {1, 2}` and `d` is arbitrary (`s ≥ 0`, any `gcd`). -/
private lemma hasR1_h1_c_le2 :
    ∀ (d : ℕ) {f : ℕ} {b c : Multiset ℕ},
    2 ≤ f → f ≤ d → 1 ≤ b.card → 1 ≤ c.card →
    (∀ x ∈ b, 1 ≤ x) → (∀ y ∈ c, 1 ≤ y ∧ y ≤ 2) →
    b.sum = d → c.sum = d →
    b.card + c.card + 2 = f + 1 → HasR1 d f b c := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro f b c hf2 hfd hb1 hc1 hbpos hc12 hbsum hcsum hrh
    by_cases hbc1 : b.card = 1 ∨ c.card = 1
    · rcases hbc1 with hb_eq1 | hc_eq1
      · rcases Multiset.card_eq_one.mp hb_eq1 with ⟨w, rfl⟩
        have hwd : w = d := by simpa using hbsum
        subst hwd
        exact hasR1_star_left 1 (by omega) hfd (Multiset.card_pos.mp (by omega))
          (fun y hy => (hc12 y hy).1) hcsum (by simpa using hrh)
      · rcases Multiset.card_eq_one.mp hc_eq1 with ⟨v, rfl⟩
        have hvd : v = d := by simpa using hcsum
        subst hvd
        exact hasR1_symm (hasR1_star_left 1 (by omega) hfd (Multiset.card_pos.mp (by omega))
          hbpos hbsum (by simpa [add_comm] using hrh))
    · have hb2 : 2 ≤ b.card := by omega
      have hc2 : 2 ≤ c.card := by omega
      have hcs := multiset_card_sum_12 (fun y hy => (hc12 y hy).1) (fun y hy => (hc12 y hy).2)
      have hk_eq : c.count 2 = b.card + (d - f) + 1 := by clear * - hcs hcsum hfd hrh; omega
      -- Check if there is an odd element in b + c
      by_cases hodd : ∃ u ∈ b + c, Odd u
      · -- Case 1: max(b) >= 5 -> T4
        by_cases h5 : ∃ w ∈ b, 5 ≤ w
        · rcases h5 with ⟨w, hw_mem, hw5⟩
          obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_mem
          have hk3 : 3 ≤ c.count 2 := by clear * - hk_eq hb2; omega
          rcases multiset_sub_replicate (m := c) (v := 2) (k := 2) (by omega) with ⟨c', hc'_eq⟩
          have h2c' : 2 ∈ c' := Multiset.count_pos.mp (by
            have := congrArg (Multiset.count 2) hc'_eq
            simp only [Multiset.count_add, Multiset.count_replicate_self] at this; omega)
          have hodd' : ∃ u ∈ ((w - 4) ::ₘ br) + c', Odd u := by
            rcases hodd with ⟨u, hu_mem, hu_odd⟩
            rcases Multiset.mem_add.mp hu_mem with hub | huc
            · rcases Multiset.mem_cons.mp hub with huw | hub'
              · rw [huw] at hu_odd
                exact ⟨w - 4, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
                  by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩⟩
              · exact ⟨u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hub')), hu_odd⟩
            · rw [hc'_eq] at huc
              rcases Multiset.mem_add.mp huc with h2 | huc'
              · have := (Multiset.mem_replicate.mp h2).2; rcases hu_odd with ⟨m, hm⟩; omega
              · exact ⟨u, Multiset.mem_add.mpr (Or.inr huc'), hu_odd⟩
          have hgcd1 : (((w - 4) ::ₘ br) + c').gcd = 1 := by
            rcases hodd' with ⟨u, hu_m, hu_o⟩
            exact multiset_gcd_eq_one_of_mem_two_odd (Multiset.mem_add.mpr (Or.inr h2c')) hu_m hu_o
          have hc'_card : c'.card + 2 = c.card := by
            have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
          have hc'_sum : c'.sum + 4 = d := by
            have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
          have hmt := universal_multiTree (((w - 4) ::ₘ br).card + c'.card) (d := d - 4) rfl
            (by simp) (multiset_ne_zero_of_mem h2c')
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega) (by omega)
            (by rw [hgcd1, one_mul, Multiset.card_cons] at *; clear * - hrh hc'_card hfd hc'_sum; omega)
          rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
          have hr0 : HasR1 (d - 4) (f - 4) ((w - 4) ::ₘ br) c' :=
            hasR1_cast rfl (by rw [Multiset.card_cons] at hrh ⊢; clear * - hrh hc'_card; omega)
              (hasR1_of_multiTree hmt)
          have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4)
            (by clear * - hrh hb2 hcs hk_eq; omega)
            (by clear * - hfd hrh hb2 hcs hk_eq; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
          have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrh hb2 hcs hk_eq; omega) hgl
          have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
          rw [show w - 4 + 4 = w by omega, add_zero, add_comm c', ← hrep2, ← hc'_eq] at hres
          exact hres
        · push Not at h5
          have hble4 : ∀ x ∈ b, x ≤ 4 := fun x hx => by have := h5 x hx; omega
          have hb_cs := multiset_card_sum_1234_u hbpos hble4
          have hbal : 2 * b.count 4 + b.count 3 = b.count 1 + 2 * (d - f) + 2 + c.count 1 := by
            clear * - hb_cs hbsum hcs hcsum hk_eq; omega
          -- Case 2: b.count 3 >= 3 -> T8
          by_cases hb3 : 3 ≤ b.count 3
          · rcases multiset_sub_replicate (m := b) (v := 3) (k := 3) hb3 with ⟨br, hbr_eq⟩
            have hk4 : 4 ≤ c.count 2 := by
              have : 3 ≤ b.card := by clear * - hb_cs hb3; omega
              clear * - hk_eq this; omega
            rcases multiset_sub_replicate (m := c) (v := 2) (k := 4) hk4 with ⟨c', hc'_eq⟩
            have hbr_card : br.card + 3 = b.card := by
              have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
            have hbr_sum : br.sum + 9 = d := by
              have := congrArg Multiset.sum hbr_eq; rw [hbsum] at this
              simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
            have hc'_card : c'.card + 4 = c.card := by
              have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
            have hc'_sum : c'.sum + 8 = d := by
              have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
              simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
            have hc'_ne : c' ≠ 0 := by intro h0; subst h0; simp at hc'_sum; omega
            have hc'_c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'_ne
            have hgcd1 : ((1 ::ₘ br) + c').gcd = 1 :=
              multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 br)))
            have hmt := universal_multiTree ((1 ::ₘ br).card + c'.card) (d := d - 8) rfl
              (by simp) hc'_ne
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (hbr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
              (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
              (by rw [Multiset.sum_cons]; omega) (by omega)
              (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hrh hbr_card hc'_card hfd hbr_sum; omega)
            rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
            have hr0 : HasR1 (d - 8) (f - 8) (1 ::ₘ br) c' :=
              hasR1_cast rfl (by rw [Multiset.card_cons]; clear * - hrh hbr_card hc'_card; omega)
                (hasR1_of_multiTree hmt)
            have hgl := hasR1_glue_torus_gen (d := d - 8) (f := f - 8)
              (by clear * - hrh hbr_card hc'_card hc'_c1; omega)
              (by clear * - hfd hrh hbr_card hc'_card hbr_sum; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
            have hres := hasR1_cast (d' := d) (f' := f) (by omega)
              (by clear * - hrh hbr_card hc'_card hc'_c1; omega) hgl
            have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
            have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
            rw [show (1 + 2) ::ₘ (br + {3, 3}) = b by rw [hbr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
              show c' + {2, 2, 2, 2} = c by rw [add_comm, ← hrep4, ← hc'_eq]] at hres
            exact hres
          -- Case 3: b.count 4 >= 2 -> T6
          · by_cases hb4 : 2 ≤ b.count 4
            · rcases multiset_sub_replicate (m := b) (v := 4) (k := 2) hb4 with ⟨br, hbr_eq⟩
              have hk3 : 3 ≤ c.count 2 := by clear * - hk_eq hb2; omega
              rcases multiset_sub_replicate (m := c) (v := 2) (k := 3) hk3 with ⟨c', hc'_eq⟩
              have hbr_card : br.card + 2 = b.card := by
                have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hbr_sum : br.sum + 8 = d := by
                have := congrArg Multiset.sum hbr_eq; rw [hbsum] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hc'_card : c'.card + 3 = c.card := by
                have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hc'_sum : c'.sum + 6 = d := by
                have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hodd' : ∃ u ∈ (2 ::ₘ br) + c', Odd u := by
                rcases hodd with ⟨u, hu_mem, hu_odd⟩
                rcases Multiset.mem_add.mp hu_mem with hub | huc
                · rw [hbr_eq] at hub
                  rcases Multiset.mem_add.mp hub with h4 | hub'
                  · have := (Multiset.mem_replicate.mp h4).2; rcases hu_odd with ⟨m, hm⟩; omega
                  · exact ⟨u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hub')), hu_odd⟩
                · rw [hc'_eq] at huc
                  rcases Multiset.mem_add.mp huc with h2 | huc'
                  · have := (Multiset.mem_replicate.mp h2).2; rcases hu_odd with ⟨m, hm⟩; omega
                  · exact ⟨u, Multiset.mem_add.mpr (Or.inr huc'), hu_odd⟩
              have hgcd1 : ((2 ::ₘ br) + c').gcd = 1 := by
                rcases hodd' with ⟨u, hu_m, hu_o⟩
                exact multiset_gcd_eq_one_of_mem_two_odd
                  (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 br))) hu_m hu_o
              have hc'_ne : c' ≠ 0 := by intro h0; subst h0; simp at hc'_sum; omega
              have hc'_c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'_ne
              have hmt := universal_multiTree ((2 ::ₘ br).card + c'.card) (d := d - 6) rfl
                (by simp) hc'_ne
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (hbr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                (by rw [Multiset.sum_cons]; omega) (by omega)
                (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hrh hbr_card hc'_card hfd hbr_sum; omega)
              rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
              have hr0 : HasR1 (d - 6) (f - 6) (2 ::ₘ br) c' :=
                hasR1_cast rfl (by rw [Multiset.card_cons]; clear * - hrh hbr_card hc'_card; omega)
                  (hasR1_of_multiTree hmt)
              have hgl := hasR1_glue_torus_gen (d := d - 6) (f := f - 6)
                (by clear * - hrh hbr_card hc'_card hc'_c1; omega)
                (by clear * - hfd hrh hbr_card hc'_card hbr_sum; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
              have hres := hasR1_cast (d' := d) (f' := f) (by omega)
                (by clear * - hrh hbr_card hc'_card hc'_c1; omega) hgl
              have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
              have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
              rw [show (2 + 2) ::ₘ (br + {4}) = b by rw [hbr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
                show c' + {2, 2, 2} = c by rw [add_comm, ← hrep3_2, ← hc'_eq]] at hres
              exact hres
            -- Case 4: b4 <= 1, b3 <= 2 => 2*b4 + b3 <= 4
            · by_cases hs : f < d
              · have hs1 : d - f = 1 := by clear * - hbal hb3 hb4 hs; omega
                have hb4_1 : b.count 4 = 1 := by clear * - hbal hb3 hb4 hs; omega
                have h4b : 4 ∈ b := Multiset.count_pos.mp (by omega)
                have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h4b
                obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
                  (f := f - 1) (b := 2 ::ₘ br) (c := cr)
                  (by clear * - hrh hb2 hc2; omega) (by omega) (by simp)
                  (by rw [Multiset.card_cons] at hc2; omega)
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
                  (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
                  (by rw [Multiset.sum_cons] at hcsum; omega)
                  (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                have hres := hasR1_lift_opWA (d := d - 2) (f := f - 1) (by clear * - hrh hb2 hc2; omega) (by omega) hprev
                exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega) (by clear * - hrh hb2 hc2; omega) hres
              · have hfd_eq : f = d := by omega
                subst f
                -- Peel 2 in b via subdiv_z2_add_y2
                by_cases h2b : 2 ∈ b
                · have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                  obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h2b
                  obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                  have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
                    (f := d - 2) (b := br) (c := cr)
                    (by clear * - hrh hb2 hc2; omega) le_rfl
                    (by rw [Multiset.card_cons] at hb2; omega) (by rw [Multiset.card_cons] at hc2; omega)
                    (fun x hx => hbpos x (Multiset.mem_cons_of_mem hx))
                    (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                    (by rw [Multiset.sum_cons] at hbsum; omega)
                    (by rw [Multiset.sum_cons] at hcsum; omega)
                    (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega)
                  have h2c' : 2 ∈ cr := Multiset.count_pos.mp (by
                    have := Multiset.count_cons_self 2 cr
                    clear * - hk_eq hb2 this; omega)
                  obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c'
                  rcases hasR1Edge_subdiv_z2_create22 hprev with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                  exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                    (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                -- Peel 1 in b via lift_opB (2 -> 1 in c)
                · by_cases h1b : 1 ∈ b
                  · have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                    obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h1b
                    obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                    have hprev := ih (d - 1) (by rw [Multiset.sum_cons] at hbsum; omega)
                      (f := d - 1) (b := br) (c := 1 ::ₘ cr)
                      (by clear * - hrh hb2 hc2; omega) le_rfl
                      (by rw [Multiset.card_cons] at hb2; omega) (by simp)
                      (fun x hx => hbpos x (Multiset.mem_cons_of_mem hx))
                      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hc12 y (Multiset.mem_cons_of_mem hy')))
                      (by rw [Multiset.sum_cons] at hbsum; omega)
                      (by rw [Multiset.sum_cons] at hcsum ⊢; omega)
                      (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                    rcases hasR1_lift_opB (d := d - 1) (f := d - 1) (by clear * - hrh hb2 hc2; omega) le_rfl hprev with
                      ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                    exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                      (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                  -- Peel 1 in c via lift_opW (4 -> 3 in b, or if b4=0 then b=(3,3), c=(2,2,2))
                  · by_cases h1c : 1 ∈ c
                    · have hb4_1 : b.count 4 = 1 := by
                        have h1z : b.count 1 = 0 := Multiset.count_eq_zero.mpr h1b
                        have hc1_pos : 1 ≤ c.count 1 := Multiset.count_pos.mpr h1c
                        clear * - hbal hb3 hb4 h1z hc1_pos; omega
                      have h4b : 4 ∈ b := Multiset.count_pos.mp (by omega)
                      obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h4b
                      obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h1c
                      have hprev := ih (d - 1) (by rw [Multiset.sum_cons] at hbsum; omega)
                        (f := d - 1) (b := 3 ::ₘ br) (c := cr)
                        (by clear * - hrh hb2 hc2; omega) le_rfl
                        (by simp) (by rw [Multiset.card_cons] at hc2; omega)
                        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
                        (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                        (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
                        (by rw [Multiset.sum_cons] at hcsum; omega)
                        (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                      rcases hasR1Edge_symm (hasR1_lift_opB (d := d - 1) (f := d - 1) (by clear * - hrh hb2 hc2; omega) le_rfl (hasR1_symm hprev)) with
                        ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                      exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                        (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                    -- Remaining: b1=0, b2=0, c1=0, b4<=1, b3<=2, 2*b4+b3=2 => b={3,3}, c={2,2,2}!
                    · have h1z : b.count 1 = 0 := Multiset.count_eq_zero.mpr h1b
                      have h2z : b.count 2 = 0 := Multiset.count_eq_zero.mpr h2b
                      have hc1z : c.count 1 = 0 := Multiset.count_eq_zero.mpr h1c
                      have hb3_2 : b.count 3 = 2 := by clear * - hbal hb_cs hb2 h1z h2z hc1z hb3 hb4; omega
                      have hb4_0 : b.count 4 = 0 := by clear * - hbal h1z hc1z hb3_2; omega
                      have hd6 : d = 6 := by clear * - hb_cs hbsum h1z h2z hb3_2 hb4_0; omega
                      have hb_eq : b = {3, 3} := by
                        have hall : ∀ x ∈ b, x = 3 := fun x hx => by
                          have h1 := hbpos x hx; have h4 := hble4 x hx
                          have hn1 : x ≠ 1 := fun h => h1b (h ▸ hx)
                          have hn2 : x ≠ 2 := fun h => h2b (h ▸ hx)
                          have hn4 : x ≠ 4 := fun h => by
                            have := Multiset.count_pos.mpr (h ▸ hx); omega
                          omega
                        rw [multiset_eq_replicate_of_all_eq hall, show b.card = 2 by clear * - hb_cs h1z h2z hb3_2 hb4_0; omega]; rfl
                      have hc_eq : c = {2, 2, 2} := by
                        have hall : ∀ y ∈ c, y = 2 := fun y hy => by
                          have := hc12 y hy
                          have hn1 : y ≠ 1 := fun h => h1c (h ▸ hy); omega
                        rw [multiset_eq_replicate_of_all_eq hall, show c.card = 3 by clear * - hcs hcsum hc1z hd6; omega]; rfl
                      rcases hasR1Edge_symm hasR1Edge_T6_33 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                      exact hasR1_cast hd6.symm hd6.symm ⟨x, y, z, hxyz, htr, hfx, hb_eq.symm ▸ hfy, hc_eq.symm ▸ hfz⟩
      -- Case B: ALL elements of b + c are EVEN (c = 2^k)!
      · push Not at hodd
        have hb_even : ∀ x ∈ b, Even x := fun x hx =>
          Nat.not_odd_iff_even.mp (hodd x (Multiset.mem_add.mpr (Or.inl hx)))
        have hc_eq2 : ∀ y ∈ c, y = 2 := fun y hy => by
          have hev := Nat.not_odd_iff_even.mp (hodd y (Multiset.mem_add.mpr (Or.inr hy)))
          have := hc12 y hy; rcases hev with ⟨m, hm⟩; omega
        have hb_ge2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by
          have := hbpos x hx; rcases hb_even x hx with ⟨m, hm⟩; omega
        have h4b : ∃ w ∈ b, 4 ≤ w := by
          by_contra hno; push Not at hno
          have h2b : ∀ x ∈ b, x = 2 := fun x hx => by
            have := hb_ge2 x hx; have := hno x hx; rcases hb_even x hx with ⟨m, hm⟩; omega
          have hbs : b.sum = 2 * b.card := by
            rw [multiset_eq_replicate_of_all_eq h2b]; simp [mul_comm]
          have hcs2 : c.sum = 2 * c.card := by
            rw [multiset_eq_replicate_of_all_eq hc_eq2]; simp [mul_comm]
          clear * - hbs hcs2 hbsum hcsum hfd hrh; omega
        rcases h4b with ⟨w, hw_mem, hw4⟩
        obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_mem
        have h2c : 2 ∈ c := by
          have hc_ne : c ≠ 0 := Multiset.card_pos.mp (by omega)
          rcases Multiset.exists_mem_of_ne_zero hc_ne with ⟨y, hy⟩
          exact hc_eq2 y hy ▸ hy
        obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
        by_cases hs : f < d
        · have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
            (f := f - 1) (b := (w - 2) ::ₘ br) (c := cr)
            (by clear * - hrh hb2 hc2; omega) (by omega) (by simp) (by rw [Multiset.card_cons] at hc2; omega)
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
            (by rw [Multiset.sum_cons] at hcsum; omega)
            (by simp only [Multiset.card_cons] at hrh ⊢; omega)
          have hres := hasR1_lift_opWA (d := d - 2) (f := f - 1) (by clear * - hrh hb2 hc2; omega) (by omega) hprev
          have hres' : HasR1 d f ((w - 2 + 2) ::ₘ br) (2 ::ₘ cr) :=
            hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega) (by clear * - hrh hb2 hc2; omega) hres
          rwa [show w - 2 + 2 = w by omega] at hres'
        · have hfd_eq : f = d := by omega
          subst f
          -- s = 0, all even, c = 2^k => w = 4 and br = 2^r -> T6 + subdiv_z2_add_y2!
          have h2br : 2 ∈ br := by
            by_contra hn2
            have hge4 : ∀ x ∈ br, 4 ≤ x := fun x hx => by
              have := hb_ge2 x (Multiset.mem_cons_of_mem hx)
              have hev := hb_even x (Multiset.mem_cons_of_mem hx)
              have hne : x ≠ 2 := fun h => hn2 (h ▸ hx)
              rcases hev with ⟨m, hm⟩; omega
            have hbrs := multiset_sum_ge_mul_card hge4
            have hcs2 : (2 ::ₘ cr).sum = 2 * (2 ::ₘ cr).card := by
              rw [multiset_eq_replicate_of_all_eq hc_eq2]; simp; omega
            rw [Multiset.sum_cons] at hbsum
            rw [Multiset.card_cons] at hrh hb2
            clear * - hbrs hbsum hcs2 hcsum hrh hb2 hw4; omega
          obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2br
          have h2cr : 2 ∈ cr := by
            have hcr_ne : cr ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_cons] at hc2; omega)
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨y, hy⟩
            exact hc_eq2 y (Multiset.mem_cons_of_mem hy) ▸ hy
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2cr
          have hprev := ih (d - 2) (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            (f := d - 2) (b := w ::ₘ br') (c := 2 ::ₘ cr')
            (by clear * - hrh hb2 hc2; omega) le_rfl (by simp) (by simp)
            (fun x hx => by
              rcases Multiset.mem_cons.mp hx with rfl | hx'
              · omega
              · exact hbpos x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx')))
            (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
            (by simp only [Multiset.sum_cons] at hbsum ⊢; omega)
            (by simp only [Multiset.sum_cons] at hcsum ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh ⊢; omega)
          rcases hasR1Edge_subdiv_z2_create22 hprev with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
          exact hasR1_cast (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            ⟨x, y, z, hxyz, htr, hfx, by rw [hfy, Multiset.cons_swap], hfz⟩

/-- Universal Plain `HasR1` Theorem: every higher-genus (`h ≥ 1`) single-non-digon profile
    `(d, f, b, c)` with `2 ≤ f ≤ d`, `b ≠ 0`, `c ≠ 0`, `|b| + |c| + 2h = f + 1` is realizable
    (unconditionally for ALL `s ≥ 0` and ALL `gcd ≥ 1`). -/
private lemma hasR1_universal (h : ℕ) :
    ∀ {d f : ℕ} {b c : Multiset ℕ},
    1 ≤ h → 2 ≤ f → f ≤ d → b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 1 ≤ x) → (∀ y ∈ c, 1 ≤ y) →
    b.sum = d → c.sum = d →
    b.card + c.card + 2 * h = f + 1 → HasR1 d f b c := by
  induction h with
  | zero => intro _ _ _ _ hh; omega
  | succ h ih =>
    intro d f b c _ hf2 hfd hb0 hc0 hbpos hcpos hbsum hcsum hrh
    by_cases hstar : b.card = 1 ∨ c.card = 1
    · rcases hstar with hb1 | hc1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨w, rfl⟩
        have hwd : w = d := by simpa using hbsum
        subst hwd
        exact hasR1_star_left (h + 1) (by omega) hfd hc0 hcpos hcsum (by simpa using hrh)
      · rcases Multiset.card_eq_one.mp hc1 with ⟨v, rfl⟩
        have hvd : v = d := by simpa using hcsum
        subst hvd
        exact hasR1_symm (hasR1_star_left (h + 1) (by omega) hfd hb0 hbpos hbsum (by simpa [add_comm] using hrh))
    · have hb2 : 2 ≤ b.card := by have := Multiset.card_pos.mpr hb0; omega
      have hc2 : 2 ≤ c.card := by have := Multiset.card_pos.mpr hc0; omega
      by_cases hh0 : h = 0
      · subst hh0
        by_cases hge3 : (∃ w ∈ b, 3 ≤ w) ∧ (∃ v ∈ c, 3 ≤ v)
        · -- h = 1, max(b) >= 3 and max(c) >= 3
          by_cases heven : 2 ∣ (b + c).gcd
          · rcases hge3 with ⟨⟨w, hw_m, hw3⟩, ⟨v, hv_m, hv3⟩⟩
            obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_m
            obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_m
            have h2dvd : ∀ x ∈ (w ::ₘ br) + (v ::ₘ cr), 2 ∣ x := fun x hx =>
              heven.trans (Multiset.gcd_dvd hx)
            have hw4 : 4 ≤ w := by
              rcases h2dvd w (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩; omega
            have hv4 : 4 ≤ v := by
              rcases h2dvd v (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩; omega
            have hs1 : f < d := by
              have hge2 : ∀ x ∈ br + cr, 2 ≤ x := fun x hx => by
                have hx' : x ∈ (w ::ₘ br) + (v ::ₘ cr) := by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                  · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h))
                rcases h2dvd x hx' with ⟨m, hm⟩
                have hpos : 1 ≤ x := by
                  rcases Multiset.mem_add.mp hx' with h | h
                  · exact hbpos x h
                  · exact hcpos x h
                omega
              have htot := multiset_sum_ge_mul_card hge2
              rw [Multiset.sum_add, Multiset.card_add] at htot
              rw [Multiset.sum_cons] at hbsum hcsum
              rw [Multiset.card_cons, Multiset.card_cons] at hrh
              omega
            set B0 := (w - 3) ::ₘ br
            set C0 := (v - 3) ::ₘ cr
            set g0 := (B0 + C0).gcd
            have hg0_odd : Odd g0 := by
              have hdvd : g0 ∣ w - 3 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
              have hw_odd : Odd (w - 3) := by
                rcases h2dvd w (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩
                exact ⟨m - 2, by omega⟩
              exact Odd.of_dvd_nat hw_odd hdvd
            have hg0_le : g0 * (B0.card + C0.card - 1) ≤ d - 3 := by
              have hcop2 : Nat.Coprime 2 g0 := by
                rcases hg0_odd with ⟨m, hm⟩; rw [hm, Nat.coprime_two_left]; exact ⟨m, rfl⟩
              have hrest_ge : ∀ x ∈ br + cr, 2 * g0 ≤ x := fun x hx => by
                have h2x : 2 ∣ x := h2dvd x (by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                  · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                have hgx : g0 ∣ x := Multiset.gcd_dvd (by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                  · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                have hxpos : 0 < x := by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact hbpos x (Multiset.mem_cons_of_mem h)
                  · exact hcpos x (Multiset.mem_cons_of_mem h)
                exact dvd_le_of_pos hxpos (hcop2.mul_dvd_of_dvd_of_dvd h2x hgx)
              have hsum_rc := multiset_sum_ge_mul_card hrest_ge
              have hw_ge : g0 ≤ w - 3 := dvd_le_of_pos (by omega)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
              have hv_ge : g0 ≤ v - 3 := dvd_le_of_pos (by omega)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
              have hw_ge' : g0 + 3 ≤ w := by omega
              have hv_ge' : g0 + 3 ≤ v := by omega
              rw [Multiset.sum_add] at hsum_rc
              rw [Multiset.sum_cons] at hbsum hcsum
              simp only [B0, C0, Multiset.card_cons, Multiset.card_add] at hsum_rc ⊢
              have hle2 : 2 * (g0 * (br.card + cr.card + 1) + 3) ≤ 2 * d := by
                nlinarith only [hsum_rc, hw_ge', hv_ge', hbsum, hcsum]
              rw [show br.card + 1 + (cr.card + 1) - 1 = br.card + cr.card + 1 by omega]
              omega
            have hmt := universal_multiTree (B0.card + C0.card) (d := d - 3) rfl
              (by simp [B0]) (by simp [C0])
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcpos y (Multiset.mem_cons_of_mem hy')))
              (by simp [B0]; rw [Multiset.sum_cons] at hbsum; omega)
              (by simp [C0]; rw [Multiset.sum_cons] at hcsum; omega) hg0_le
            have hr0 : HasR1 (d - 3) (f - 2) B0 C0 :=
              hasR1_cast rfl (by simp only [B0, C0, Multiset.card_cons] at *; omega) (hasR1_of_multiTree hmt)
            have h1 := hasR1_lift_handle_2_gen (d := d - 3) (f := f - 2) (by omega) (by omega) hr0
            have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 3 + 2) (f := f - 2 + 2) (by omega) h1
            rcases h2 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
            exact hasR1_cast (by omega) (by omega)
              ⟨x, y, z, hxyz, htr, hfx, by rwa [show w - 3 + 2 + 1 = w by omega] at hfy,
                by rwa [show v - 3 + 2 + 1 = v by omega] at hfz⟩
          · -- Not all even: WLOG b has an odd element!
            have hodd_ex : (∃ u ∈ b, Odd u) ∨ (∃ u ∈ c, Odd u) := by
              by_contra hno; push Not at hno
              apply heven
              rw [Multiset.dvd_gcd]
              intro x hx
              rcases Multiset.mem_add.mp hx with h | h
              · rcases Nat.not_odd_iff_even.mp (hno.1 x h) with ⟨m, rfl⟩; exact ⟨m, by omega⟩
              · rcases Nat.not_odd_iff_even.mp (hno.2 x h) with ⟨m, rfl⟩; exact ⟨m, by omega⟩
            have hside : ∀ (X Y : Multiset ℕ), 2 ≤ X.card → 2 ≤ Y.card →
                (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y) → X.sum = d → Y.sum = d →
                X.card + Y.card + 2 = f + 1 →
                (∃ w ∈ X, 3 ≤ w) → (∃ v ∈ Y, 3 ≤ v) → (∃ u ∈ X, Odd u) →
                HasR1 d f X Y := by
              intro X Y hX2 hY2 hXp hYp hXs hYs hrhXY ⟨wX, hwX_m, hwX3⟩ ⟨vY, hvY_m, hvY3⟩ ⟨u, hu_m, hu_odd⟩
              obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem hvY_m
              set Y0 := (vY - 2) ::ₘ Yr
              have hlift_from : ∀ (w0 : ℕ) (Xr : Multiset ℕ), X = w0 ::ₘ Xr → 3 ≤ w0 →
                  (((w0 - 2) ::ₘ Xr) + Y0).gcd * (X.card + (vY ::ₘ Yr).card - 1) ≤ d - 2 →
                  HasR1 d f X (vY ::ₘ Yr) := by
                intro w0 Xr hXeq hw03 hgd
                have hmt := universal_multiTree (((w0 - 2) ::ₘ Xr).card + Y0.card) (d := d - 2) rfl
                  (by simp) (by simp [Y0])
                  (fun x hx => by
                    rcases Multiset.mem_cons.mp hx with rfl | hx'; · omega
                    · exact hXp x (hXeq ▸ Multiset.mem_cons_of_mem hx'))
                  (fun y hy => by
                    rcases Multiset.mem_cons.mp hy with rfl | hy'; · omega
                    · exact hYp y (Multiset.mem_cons_of_mem hy'))
                  (by rw [hXeq, Multiset.sum_cons] at hXs; simp; omega)
                  (by rw [Multiset.sum_cons] at hYs; simp [Y0]; omega)
                  (by simpa [hXeq, Y0] using hgd)
                have hr0 : HasR1 (d - 2) (f - 2) ((w0 - 2) ::ₘ Xr) Y0 :=
                  hasR1_cast rfl (by simp only [Y0, Multiset.card_cons] at *; rw [hXeq, Multiset.card_cons] at hrhXY; omega)
                    (hasR1_of_multiTree hmt)
                rcases hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hr0 with
                  ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hYs; omega
                have hf2' : f - 2 + 2 = f := by omega
                rw [show w0 - 2 + 2 = w0 by omega, ← hXeq] at hfy
                rw [show vY - 2 + 2 = vY by omega] at hfz
                exact hasR1_cast hd2 hf2' ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
              by_cases h1X : 1 ∈ X
              · obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hwX_m
                have h1Xr : 1 ∈ Xr := by
                  rw [hXeq] at h1X
                  exact (Multiset.mem_cons.mp h1X).elim (fun h => by omega) (fun h => h)
                have hg1 : (((wX - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                  multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1Xr)))
                exact hlift_from wX Xr hXeq hwX3 (by rw [hg1, one_mul]; omega)
              · by_cases h2X : 2 ∈ X
                · obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hwX_m
                  have h2Xr : 2 ∈ Xr := by
                    rw [hXeq] at h2X
                    exact (Multiset.mem_cons.mp h2X).elim (fun h => by omega) (fun h => h)
                  have hodd_X0 : ∃ z ∈ (wX - 2) ::ₘ Xr, Odd z := by
                    rw [hXeq] at hu_m
                    rcases Multiset.mem_cons.mp hu_m with huw | hu'
                    · rw [huw] at hu_odd
                      exact ⟨wX - 2, Multiset.mem_cons_self _ _, by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩⟩
                    · exact ⟨u, Multiset.mem_cons_of_mem hu', hu_odd⟩
                  rcases hodd_X0 with ⟨z0, hz0_m, hz0_o⟩
                  have hg1 : (((wX - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                    multiset_gcd_eq_one_of_mem_two_odd
                      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h2Xr)))
                      (Multiset.mem_add.mpr (Or.inl hz0_m)) hz0_o
                  exact hlift_from wX Xr hXeq hwX3 (by rw [hg1, one_mul]; omega)
                · have hX3 : ∀ x ∈ X, 3 ≤ x := fun x hx => by
                    have := hXp x hx; have hn1 : x ≠ 1 := fun h => h1X (h ▸ hx)
                    have hn2 : x ≠ 2 := fun h => h2X (h ▸ hx); omega
                  obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hu_m
                  have hu3 : 3 ≤ u := hX3 u hu_m
                  by_cases hu_eq3 : u = 3
                  · have hg1 : (((u - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                      multiset_gcd_eq_one_of_mem_one (by rw [hu_eq3]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 Xr)))
                    exact hlift_from u Xr hXeq hu3 (by rw [hg1, one_mul]; omega)
                  · have hXr_ne : Xr ≠ 0 := Multiset.card_pos.mp (by rw [hXeq, Multiset.card_cons] at hX2; omega)
                    rcases Multiset.exists_mem_of_ne_zero hXr_ne with ⟨w2, hw2_m⟩
                    have hw2_3 : 3 ≤ w2 := hX3 w2 (hXeq ▸ Multiset.mem_cons_of_mem hw2_m)
                    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hw2_m
                    set g1 := (((u - 2) ::ₘ w2 ::ₘ R) + Y0).gcd
                    set g2 := (((w2 - 2) ::ₘ u ::ₘ R) + Y0).gcd
                    have hcop : Nat.Coprime g1 g2 := by
                      rw [Nat.coprime_iff_gcd_eq_one]
                      set k := Nat.gcd g1 g2
                      have hk1 : k ∣ g1 := Nat.gcd_dvd_left g1 g2
                      have hk2 : k ∣ g2 := Nat.gcd_dvd_right g1 g2
                      have hku1 : k ∣ u - 2 := hk1.trans (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                      have hku2 : k ∣ u := hk2.trans (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                      have hk2_dvd : k ∣ 2 := by rw [show 2 = u - (u - 2) by omega]; exact Nat.dvd_sub hku2 hku1
                      have hk_odd : Odd k := Odd.of_dvd_nat hu_odd hku2
                      have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk2_dvd
                      rcases hk_odd with ⟨m, hm⟩; omega
                    by_cases hg1_1 : g1 = 1
                    · exact hlift_from u (w2 ::ₘ R) hXeq hu3 (by change g1 * _ ≤ _; rw [hg1_1, one_mul]; omega)
                    · by_cases hg2_1 : g2 = 1
                      · exact hlift_from w2 (u ::ₘ R) (by rw [hXeq, Multiset.cons_swap]) hw2_3
                          (by change g2 * _ ≤ _; rw [hg2_1, one_mul]; omega)
                      · have hg1_odd : Odd g1 := Odd.of_dvd_nat (by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                        have hg2_odd : Odd g2 := Odd.of_dvd_nat hu_odd
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                        have hg1_3 : 3 ≤ g1 := by rcases hg1_odd with ⟨m, hm⟩; omega
                        have hg2_3 : 3 ≤ g2 := by rcases hg2_odd with ⟨m, hm⟩; omega
                        have hRY_ge : ∀ x ∈ R + Y0, g1 * g2 ≤ x := fun x hx => by
                          have h1 : g1 ∣ x := Multiset.gcd_dvd (by
                            rcases Multiset.mem_add.mp hx with h | h
                            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
                            · exact Multiset.mem_add.mpr (Or.inr h))
                          have h2 : g2 ∣ x := Multiset.gcd_dvd (by
                            rcases Multiset.mem_add.mp hx with h | h
                            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
                            · exact Multiset.mem_add.mpr (Or.inr h))
                          have hpos : 0 < x := by
                            rcases Multiset.mem_add.mp hx with h | h
                            · exact hXp x (hXeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))
                            · rcases Multiset.mem_cons.mp h with rfl | hy'; · omega
                              · exact hYp x (Multiset.mem_cons_of_mem hy')
                          exact dvd_le_of_pos hpos (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
                        have hsum_RY := multiset_sum_ge_mul_card hRY_ge
                        have hu1_ge : g1 ≤ u - 2 := dvd_le_of_pos (by omega)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                        have hw2_ge : g1 ≤ w2 := dvd_le_of_pos (by omega)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                        rw [Multiset.sum_add, Multiset.card_add] at hsum_RY
                        rw [hXeq, Multiset.sum_cons, Multiset.sum_cons] at hXs
                        rw [Multiset.sum_cons] at hYs
                        have hY0s : Y0.sum + 2 = d := by simp [Y0]; omega
                        have hY0c : Y0.card = (vY ::ₘ Yr).card := by simp [Y0]
                        have hu1_ge' : g1 + 2 ≤ u := by omega
                        rw [hXeq, Multiset.card_cons, Multiset.card_cons] at hX2
                        have h3g : 3 * g1 ≤ g1 * g2 := by
                          rw [mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
                        have hsum3 : (R.card + Y0.card) * (3 * g1) ≤ R.sum + Y0.sum :=
                          le_trans (Nat.mul_le_mul_left _ h3g) hsum_RY
                        have hle2 : 2 * (g1 * (R.card + Y0.card + 1) + 2) ≤ 2 * d := by
                          nlinarith only [hsum3, hu1_ge', hw2_ge, hXs, hY0s]
                        have hgd1 : g1 * (R.card + 1 + 1 + (vY ::ₘ Yr).card - 1) ≤ d - 2 := by
                          rw [← hY0c, show R.card + 1 + 1 + Y0.card - 1 = R.card + Y0.card + 1 by omega]
                          omega
                        exact hlift_from u (w2 ::ₘ R) hXeq hu3 (by
                          change g1 * (X.card + (vY ::ₘ Yr).card - 1) ≤ d - 2
                          rw [hXeq, Multiset.card_cons, Multiset.card_cons]; exact hgd1)
            rcases hodd_ex with hodd_b | hodd_c
            · exact hside b c hb2 hc2 hbpos hcpos hbsum hcsum hrh hge3.1 hge3.2 hodd_b
            · exact hasR1_symm (hside c b hc2 hb2 hcpos hbpos hcsum hbsum (by omega) hge3.2 hge3.1 hodd_c)
        · -- One of b, c is ⊆ {1, 2}
          by_cases hc_le2 : ∀ y ∈ c, y ≤ 2
          · exact hasR1_h1_c_le2 d hf2 hfd (by omega) (by omega) hbpos
              (fun y hy => ⟨hcpos y hy, hc_le2 y hy⟩) hbsum hcsum hrh
          · have hb_le2 : ∀ x ∈ b, x ≤ 2 := by
              intro x hx; by_contra hgt
              apply hc_le2; intro y hy; by_contra hgt2
              exact hge3 ⟨⟨x, hx, by omega⟩, ⟨y, hy, by omega⟩⟩
            exact hasR1_symm (hasR1_h1_c_le2 d hf2 hfd (by omega) (by omega) hcpos
              (fun x hx => ⟨hbpos x hx, hb_le2 x hx⟩) hcsum hbsum (by omega))
      · -- h + 1 >= 2 (i.e. h >= 1)
        have hh1 : 1 ≤ h := by omega
        by_cases hge3 : (∃ w ∈ b, 3 ≤ w) ∧ (∃ v ∈ c, 3 ≤ v)
        · rcases hge3 with ⟨⟨w, hw_m, hw3⟩, ⟨v, hv_m, hv3⟩⟩
          obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_m
          obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_m
          have hprev := ih (d := d - 2) (f := f - 2) (b := (w - 2) ::ₘ br) (c := (v - 2) ::ₘ cr)
            hh1 (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega)
            (by omega) (by simp) (by simp)
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcpos y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
            (by rw [Multiset.sum_cons] at hcsum ⊢; omega)
            (by rw [Multiset.card_cons, Multiset.card_cons] at hrh ⊢; omega)
          rcases hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega) (by omega) hprev with
            ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
          have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hbsum; omega
          have hf2' : f - 2 + 2 = f := by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
          rw [show w - 2 + 2 = w by omega] at hfy
          rw [show v - 2 + 2 = v by omega] at hfz
          exact hasR1_cast hd2 hf2' ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
        · -- h >= 1, one of b, c is ⊆ {1, 2} -> T4, T8, or T6 drops h+1 -> h!
          have hdrop : ∀ (X Y : Multiset ℕ), 2 ≤ X.card → 2 ≤ Y.card →
              (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y ∧ y ≤ 2) → X.sum = d → Y.sum = d →
              X.card + Y.card + 2 * (h + 1) = f + 1 → HasR1 d f X Y := by
            intro X Y hX2 hY2 hXp hY12 hXs hYs hrhXY
            have hYcs := multiset_card_sum_12 (fun y hy => (hY12 y hy).1) (fun y hy => (hY12 y hy).2)
            have hk_eq : Y.count 2 = X.card + (d - f) + 2 * h + 1 := by
              clear * - hYcs hYs hfd hrhXY; omega
            by_cases h5 : ∃ w ∈ X, 5 ≤ w
            · rcases h5 with ⟨w, hw_m, hw5⟩
              obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw_m
              have hk2 : 2 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
              rcases multiset_sub_replicate (m := Y) (v := 2) (k := 2) hk2 with ⟨Y', hY'_eq⟩
              have hY'_card : Y'.card + 2 = Y.card := by
                have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hY'_sum : Y'.sum + 4 = d := by
                have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hprev := ih (d := d - 4) (f := f - 4) (b := (w - 4) ::ₘ Xr) (c := Y')
                hh1 (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by clear * - hfd hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hX2 hh1; omega))
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (Multiset.mem_cons_of_mem hx')))
                (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                (by rw [Multiset.sum_cons] at hXs ⊢; omega) (by omega)
                (by rw [Multiset.card_cons] at hrhXY ⊢; clear * - hrhXY hY'_card; omega)
              rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
              have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4)
                (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by clear * - hfd hrhXY hX2 hY'_card hk_eq hYcs hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
              have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega) hgl
              have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
              rw [show w - 4 + 4 = w by omega, add_zero, add_comm Y', ← hrep2, ← hY'_eq] at hres
              exact hres
            · push Not at h5
              have hXle4 : ∀ x ∈ X, x ≤ 4 := fun x hx => by have := h5 x hx; omega
              have hXcs := multiset_card_sum_1234_u hXp hXle4
              have hbal : 2 * X.count 4 + X.count 3 = X.count 1 + 2 * (d - f) + 4 * h + 2 + Y.count 1 := by
                clear * - hXcs hXs hYcs hYs hk_eq; omega
              by_cases hX3 : 3 ≤ X.count 3
              · rcases multiset_sub_replicate (m := X) (v := 3) (k := 3) hX3 with ⟨Xr, hXr_eq⟩
                have hk4 : 4 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
                rcases multiset_sub_replicate (m := Y) (v := 2) (k := 4) hk4 with ⟨Y', hY'_eq⟩
                have hXr_card : Xr.card + 3 = X.card := by
                  have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hXr_sum : Xr.sum + 9 = d := by
                  have := congrArg Multiset.sum hXr_eq; rw [hXs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hY'_card : Y'.card + 4 = Y.card := by
                  have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hY'_sum : Y'.sum + 8 = d := by
                  have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hprev := ih (d := d - 8) (f := f - 8) (b := 1 ::ₘ Xr) (c := Y')
                  hh1 (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hXcs hX3 hh1; omega))
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                  (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                  (by rw [Multiset.sum_cons]; omega) (by omega)
                  (by rw [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card; omega)
                rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
                have hgl := hasR1_glue_torus_gen (d := d - 8) (f := f - 8)
                  (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hXcs hX3 hYcs hk_eq hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
                have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega) hgl
                have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
                have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
                rw [show (1 + 2) ::ₘ (Xr + {3, 3}) = X by rw [hXr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
                  show Y' + {2, 2, 2, 2} = Y by rw [add_comm, ← hrep4, ← hY'_eq]] at hres
                exact hres
              · have hX4 : 2 ≤ X.count 4 := by clear * - hbal hX3 hh1; omega
                rcases multiset_sub_replicate (m := X) (v := 4) (k := 2) hX4 with ⟨Xr, hXr_eq⟩
                have hk3 : 3 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
                rcases multiset_sub_replicate (m := Y) (v := 2) (k := 3) hk3 with ⟨Y', hY'_eq⟩
                have hXr_card : Xr.card + 2 = X.card := by
                  have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hXr_sum : Xr.sum + 8 = d := by
                  have := congrArg Multiset.sum hXr_eq; rw [hXs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hY'_card : Y'.card + 3 = Y.card := by
                  have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hY'_sum : Y'.sum + 6 = d := by
                  have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hprev := ih (d := d - 6) (f := f - 6) (b := 2 ::ₘ Xr) (c := Y')
                  hh1 (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hX2 hh1; omega))
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                  (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                  (by rw [Multiset.sum_cons]; omega) (by omega)
                  (by rw [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card; omega)
                rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
                have hgl := hasR1_glue_torus_gen (d := d - 6) (f := f - 6)
                  (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hX2 hYcs hk_eq hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
                have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega) hgl
                have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
                have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
                rw [show (2 + 2) ::ₘ (Xr + {4}) = X by rw [hXr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
                  show Y' + {2, 2, 2} = Y by rw [add_comm, ← hrep3_2, ← hY'_eq]] at hres
                exact hres
          by_cases hc_le2 : ∀ y ∈ c, y ≤ 2
          · exact hdrop b c hb2 hc2 hbpos (fun y hy => ⟨hcpos y hy, hc_le2 y hy⟩) hbsum hcsum hrh
          · have hb_le2 : ∀ x ∈ b, x ≤ 2 := by
              intro x hx; by_contra hgt
              apply hc_le2; intro y hy; by_contra hgt2
              exact hge3 ⟨⟨x, hx, by omega⟩, ⟨y, hy, by omega⟩⟩
            exact hasR1_symm (hdrop c b hc2 hb2 hcpos (fun x hx => ⟨hbpos x hx, hb_le2 x hx⟩) hcsum hbsum (by omega))

/-- Torus drop helper for `hasR1Edge_23_s0` when `h ≥ 2`, `X ≥ 3`, and `Y` is all `2`s. -/
private lemma hasR1Edge_23_s0_torus_drop {d h w0 v0 : ℕ} {X Y : Multiset ℕ}
    (hh2 : 2 ≤ h) (hw2 : 2 ≤ w0) (hwv : w0 + v0 = 5)
    (hX3 : ∀ x ∈ X, 3 ≤ x) (hY2 : ∀ y ∈ Y, y = 2)
    (hXs : w0 + X.sum = d) (hYs : v0 + Y.sum = d)
    (hrhXY : X.card + Y.card + 2 * h + 1 = d)
    (ihXY : ∀ {d' h' : ℕ} {X' Y' : Multiset ℕ}, d' < d → 1 ≤ h' →
      (∀ x ∈ X', 1 ≤ x) → (∀ y ∈ Y', 1 ≤ y) →
      w0 + X'.sum = d' → v0 + Y'.sum = d' →
      (w0 ::ₘ X').card + (v0 ::ₘ Y').card + 2 * h' = d' + 1 →
      HasR1Edge d' d' (w0 ::ₘ X') (v0 ::ₘ Y') w0 v0) :
    HasR1Edge d d (w0 ::ₘ X) (v0 ::ₘ Y) w0 v0 := by
  have hYs_eq : Y.sum = 2 * Y.card := by
    rw [multiset_eq_replicate_of_all_eq hY2]; simp [mul_comm]
  have hYc_eq : Y.card = X.card + 2 * h + 1 - v0 := by clear * - hYs hYs_eq hrhXY; omega
  have hYcnt2 : Y.count 2 = Y.card := by
    conv_lhs => rw [multiset_eq_replicate_of_all_eq hY2]
    exact Multiset.count_replicate_self 2 Y.card
  by_cases h5 : ∃ w' ∈ X, 5 ≤ w'
  · rcases h5 with ⟨w', hw'_m, hw'5⟩
    obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw'_m
    have hk2 : 2 ≤ Y.count 2 := by
      rw [Multiset.card_cons] at hYc_eq; clear * - hYc_eq hYcnt2 hh2 hw2 hwv; omega
    rcases multiset_sub_replicate (m := Y) (v := 2) (k := 2) hk2 with ⟨Y', hY'_eq⟩
    have hY'_card : Y'.card + 2 = Y.card := by
      have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
    have hY'_sum : Y'.sum + 4 = Y.sum := by
      have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
    have hprev := ihXY (d' := d - 4) (h' := h - 1) (X' := (w' - 4) ::ₘ Xr) (Y' := Y')
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega) (by clear * - hh2; omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (Multiset.mem_cons_of_mem hx'); omega))
      (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
      (by rw [Multiset.sum_cons] at hXs ⊢; clear * - hXs hw'5; omega) (by clear * - hYs hY'_sum; omega)
      (by simp only [Multiset.card_cons] at hrhXY ⊢; clear * - hrhXY hY'_card hh2; omega)
    rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
    have hgl := hasR1Edge_glue_torus_preserve (d := d - 4) (f := d - 4)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5 hw2; omega) le_rfl
      hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
    have hres := hasR1Edge_cast (d' := d) (f' := d)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega) hgl
    have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
    rw [show w' - 4 + 4 = w' by omega, add_zero,
      show (v0 ::ₘ Y') + {2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep2, ← hY'_eq]] at hres
    exact hres
  · push Not at h5
    have hXle4 : ∀ x ∈ X, x ≤ 4 := fun x hx => by have := h5 x hx; omega
    have hXcs := multiset_card_sum_234 (fun x hx => by have := hX3 x hx; omega) hXle4
    have hX2z : X.count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hX3 2 hm; omega)
    have hbal : 2 * X.count 4 + X.count 3 = 4 * h - 3 := by
      clear * - hXcs hX2z hXs hYs hYs_eq hrhXY hwv hh2; omega
    by_cases hX3_ge : 3 ≤ X.count 3
    · rcases multiset_sub_replicate (m := X) (v := 3) (k := 3) hX3_ge with ⟨Xr, hXr_eq⟩
      have hXc3 : 3 ≤ X.card := by clear * - hXcs hX3_ge; omega
      have hk4 : 4 ≤ Y.count 2 := by clear * - hYc_eq hYcnt2 hXc3 hh2 hw2 hwv; omega
      rcases multiset_sub_replicate (m := Y) (v := 2) (k := 4) hk4 with ⟨Y', hY'_eq⟩
      have hXr_card : Xr.card + 3 = X.card := by
        have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hXr_sum : Xr.sum + 9 = X.sum := by
        have := congrArg Multiset.sum hXr_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hY'_card : Y'.card + 4 = Y.card := by
        have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hY'_sum : Y'.sum + 8 = Y.sum := by
        have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hprev := ihXY (d' := d - 8) (h' := h - 1) (X' := 1 ::ₘ Xr) (Y' := Y')
        (by clear * - hXs hXr_sum; omega) (by clear * - hh2; omega)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx')); omega))
        (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
        (by rw [Multiset.sum_cons]; clear * - hXs hXr_sum; omega) (by clear * - hYs hY'_sum; omega)
        (by simp only [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card hh2; omega)
      rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
      have hgl := hasR1Edge_glue_torus_preserve (d := d - 8) (f := d - 8)
        (by clear * - hXs hXr_sum; omega) le_rfl hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
      have hres := hasR1Edge_cast (d' := d) (f' := d)
        (by clear * - hXs hXr_sum; omega) (by clear * - hXs hXr_sum; omega) hgl
      have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
      have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
      rw [show (1 + 2) ::ₘ (Xr + {3, 3}) = X by rw [hXr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
        show (v0 ::ₘ Y') + {2, 2, 2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep4, ← hY'_eq]] at hres
      exact hres
    · have hX4_ge : 2 ≤ X.count 4 := by clear * - hbal hX3_ge hh2; omega
      rcases multiset_sub_replicate (m := X) (v := 4) (k := 2) hX4_ge with ⟨Xr, hXr_eq⟩
      have hXc2 : 2 ≤ X.card := by clear * - hXcs hX4_ge; omega
      have hk3 : 3 ≤ Y.count 2 := by clear * - hYc_eq hYcnt2 hXc2 hh2 hw2 hwv; omega
      rcases multiset_sub_replicate (m := Y) (v := 2) (k := 3) hk3 with ⟨Y', hY'_eq⟩
      have hXr_card : Xr.card + 2 = X.card := by
        have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hXr_sum : Xr.sum + 8 = X.sum := by
        have := congrArg Multiset.sum hXr_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hY'_card : Y'.card + 3 = Y.card := by
        have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hY'_sum : Y'.sum + 6 = Y.sum := by
        have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hprev := ihXY (d' := d - 6) (h' := h - 1) (X' := 2 ::ₘ Xr) (Y' := Y')
        (by clear * - hXs hXr_sum; omega) (by clear * - hh2; omega)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx')); omega))
        (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
        (by rw [Multiset.sum_cons]; clear * - hXs hXr_sum; omega) (by clear * - hYs hY'_sum; omega)
        (by simp only [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card hh2; omega)
      rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
      have hgl := hasR1Edge_glue_torus_preserve (d := d - 6) (f := d - 6)
        (by clear * - hXs hXr_sum; omega) le_rfl hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
      have hres := hasR1Edge_cast (d' := d) (f' := d)
        (by clear * - hXs hXr_sum; omega) (by clear * - hXs hXr_sum; omega) hgl
      have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
      have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
      rw [show (2 + 2) ::ₘ (Xr + {4}) = X by rw [hXr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
        show (v0 ::ₘ Y') + {2, 2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep3_2, ← hY'_eq]] at hres
      exact hres

/-- Marked `(2, 3)` edge for `s = 0`, `h ≥ 1`, all `d`. -/
private lemma hasR1Edge_23_s0 :
    ∀ (d : ℕ) {h : ℕ} {br cr : Multiset ℕ},
    1 ≤ h → (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
    2 + br.sum = d → 3 + cr.sum = d →
    (2 ::ₘ br).card + (3 ::ₘ cr).card + 2 * h = d + 1 →
    HasR1Edge d d (2 ::ₘ br) (3 ::ₘ cr) 2 3 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro h br cr hh hbrp hcrp hbs hcs hrh
    have hrh' : br.card + cr.card + 2 * h + 1 = d := by
      rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
    by_cases hstar : br = 0 ∨ cr = 0
    · rcases hstar with rfl | rfl
      · simp only [Multiset.sum_zero, add_zero] at hbs
        simp only [Multiset.card_zero] at hrh'
        omega
      · simp only [Multiset.sum_zero, add_zero] at hcs
        have hbr_ne : br ≠ 0 := by intro h0; subst h0; simp at hbs; omega
        have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr hbr_ne
        simp only [Multiset.card_zero] at hrh'
        omega
    · have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inl h0))
      have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inr h0))
      -- Case 1: max(br) >= 3 and max(cr) >= 3 -> handle lift preserve
      by_cases h33 : (∃ w' ∈ br, 3 ≤ w') ∧ (∃ v' ∈ cr, 3 ≤ v')
      · rcases h33 with ⟨⟨w', hw'_m, hw'3⟩, ⟨v', hv'_m, hv'3⟩⟩
        obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
        obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
        have hprev : HasR1Edge (d - 2) (d - 2) (2 ::ₘ (w' - 2) ::ₘ br') (3 ::ₘ (v' - 2) ::ₘ cr') 2 3 := by
          by_cases hh1 : h = 1
          · subst hh1
            have h1in : 1 ∈ (w' - 2) ::ₘ br' ∨ 1 ∈ (v' - 2) ::ₘ cr' := by
              by_contra hno; push Not at hno
              have hb2 : ∀ x ∈ (w' - 2) ::ₘ br', 2 ≤ x := fun x hx => by
                have hpos : 1 ≤ x :=
                  (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx'))
                have hne : x ≠ 1 := fun heq => hno.1 (heq ▸ hx); omega
              have hc2 : ∀ y ∈ (v' - 2) ::ₘ cr', 2 ≤ y := fun y hy => by
                have hpos : 1 ≤ y :=
                  (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy'))
                have hne : y ≠ 1 := fun heq => hno.2 (heq ▸ hy); omega
              have hs1 := multiset_sum_ge_mul_card hb2
              have hs2 := multiset_sum_ge_mul_card hc2
              rw [Multiset.sum_cons] at hbs hcs hs1 hs2
              simp only [Multiset.card_cons] at hrh' hs1 hs2
              omega
            have hmt := universal_multiTree_edgeAt (d - 2) (w := 2) (v := 3)
              (b_rem := (w' - 2) ::ₘ br') (c_rem := (v' - 2) ::ₘ cr')
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega) (by omega) (by omega) (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs ⊢; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega) h1in
            exact hasR1Edge_cast rfl (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
              (hasR1Edge_of_multiTreeEdgeAt hmt)
          · exact ih (d - 2) (by omega) (h := h - 1) (br := (w' - 2) ::ₘ br') (cr := (v' - 2) ::ₘ cr')
              (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs ⊢; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
        have hl := hasR1Edge_lift_handle_2_opA_preserve 0 (d := d - 2) (f := d - 2) (by omega) le_rfl hprev
        have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
        rwa [show w' - 2 + 2 + 0 = w' by omega, show v' - 2 + 2 + 0 = v' by omega] at hl'
      -- Case 2: 1 in br -> lift_opB_preserve
      · by_cases h1b : 1 ∈ br
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h1b
          have hv2 : ∃ v' ∈ cr, 2 ≤ v' := by
            by_contra hno; push Not at hno
            have h1c : ∀ y ∈ cr, y = 1 := fun y hy => by have := hcrp y hy; have := hno y hy; omega
            have hcs1 : cr.sum = cr.card := by rw [multiset_eq_replicate_of_all_eq h1c]; simp
            rw [Multiset.card_cons] at hrh'; omega
          rcases hv2 with ⟨v', hv'_m, hv'2⟩
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
          have hprev := ih (d - 1) (by omega) (h := h) (br := br') (cr := (v' - 1) ::ₘ cr') hh
            (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbs; omega)
            (by rw [Multiset.sum_cons] at hcs ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
          have hl := hasR1Edge_lift_opB_preserve (d := d - 1) (f := d - 1) (by omega) le_rfl hprev
          have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
          rwa [show v' - 1 + 1 = v' by omega] at hl'
        -- Case 3: 1 in cr -> lift_opW_preserve (via symm + lift_opB_preserve)
        · by_cases h1c : 1 ∈ cr
          · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h1c
            have hw2 : ∃ w' ∈ br, 2 ≤ w' := by
              by_contra hno; push Not at hno
              have h1b' : ∀ x ∈ br, x = 1 := fun x hx => by have := hbrp x hx; have := hno x hx; omega
              have hbs1 : br.sum = br.card := by rw [multiset_eq_replicate_of_all_eq h1b']; simp
              rw [Multiset.card_cons] at hrh'; omega
            rcases hw2 with ⟨w', hw'_m, hw'2⟩
            obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
            have hprev := ih (d - 1) (by omega) (h := h) (br := (w' - 1) ::ₘ br') (cr := cr') hh
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
            have hl := hasR1Edge_symm (hasR1Edge_lift_opB_preserve (d := d - 1) (f := d - 1) (by omega) le_rfl (hasR1Edge_symm hprev))
            have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
            rwa [show w' - 1 + 1 = w' by omega] at hl'
          -- Now br >= 2, cr >= 2, and one of br, cr is supported on {2}
          · have hbr2 : ∀ x ∈ br, 2 ≤ x := fun x hx => by
              have := hbrp x hx; have hn : x ≠ 1 := fun heq => h1b (heq ▸ hx); omega
            have hcr2 : ∀ y ∈ cr, 2 ≤ y := fun y hy => by
              have := hcrp y hy; have hn : y ≠ 1 := fun heq => h1c (heq ▸ hy); omega
            by_cases hcr_all2 : ∀ y ∈ cr, y = 2
            · by_cases h2b : 2 ∈ br
              · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2b
                have hcr_ge2 : 2 ≤ cr.card := by
                  by_contra hlt
                  have hcr1' : cr.card = 1 := by omega
                  have hcs_eq : cr.sum = 2 := by
                    rw [multiset_eq_replicate_of_all_eq hcr_all2, hcr1']; rfl
                  have hd5 : d = 5 := by omega
                  rw [Multiset.sum_cons] at hbs
                  have hbr'_ne : br' ≠ 0 := by intro h0; subst h0; simp at hbs; omega
                  rcases Multiset.exists_mem_of_ne_zero hbr'_ne with ⟨x, hx⟩
                  have hx2 := hbr2 x (Multiset.mem_cons_of_mem hx)
                  have hxle := Multiset.le_sum_of_mem hx
                  omega
                have hcr_cnt : 2 ≤ cr.count 2 := by
                  rw [multiset_eq_replicate_of_all_eq hcr_all2, Multiset.count_replicate_self]; exact hcr_ge2
                rcases multiset_sub_replicate (m := cr) (v := 2) (k := 2) hcr_cnt with ⟨cr'', hcr_eq⟩
                have hrep2 : Multiset.replicate 2 2 = (2 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) := rfl
                rw [hrep2, Multiset.cons_add, Multiset.cons_add, zero_add] at hcr_eq
                subst hcr_eq
                have hprev := ih (d - 2) (by omega) (h := h) (br := br') (cr := 2 ::ₘ cr'') hh
                  (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
                  (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbs; omega)
                  (by rw [Multiset.sum_cons] at hcs; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_subdiv_z2_preserve hprev)
              · have hbr3 : ∀ x ∈ br, 3 ≤ x := fun x hx => by
                  have := hbr2 x hx; have hn : x ≠ 2 := fun heq => h2b (heq ▸ hx); omega
                by_cases hh1 : h = 1
                · subst hh1
                  have hcs_eq : cr.sum = 2 * cr.card := by
                    rw [multiset_eq_replicate_of_all_eq hcr_all2]; simp [mul_comm]
                  have hbr_ge := multiset_sum_ge_mul_card hbr3
                  have hbr_c1 : br.card = 1 := by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr1; omega
                  have hcr_c1 : cr.card = 1 := by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr_c1; omega
                  have hd5 : d = 5 := by clear * - hcs hcs_eq hcr_c1; omega
                  rcases Multiset.card_eq_one.mp hbr_c1 with ⟨x, rfl⟩
                  rcases Multiset.card_eq_one.mp hcr_c1 with ⟨y, rfl⟩
                  have hx3 : x = 3 := by simp [hd5] at hbs; omega
                  have hy2 : y = 2 := by simp [hd5] at hcs; omega
                  subst hx3; subst hy2
                  exact hasR1Edge_cast hd5.symm hd5.symm hasR1Edge_T5_23
                · exact hasR1Edge_23_s0_torus_drop (w0 := 2) (v0 := 3) (by omega) (by omega) (by omega) hbr3 hcr_all2 hbs hcs hrh'
                    (fun hlt hh' hXp hYp hXs' hYs' hrh' => ih _ hlt hh' hXp hYp hXs' hYs' hrh')
            · -- br must be supported on {2}
              have hbr_all2 : ∀ x ∈ br, x = 2 := by
                intro x hx; by_contra hne
                have hx3 : 3 ≤ x := by have := hbr2 x hx; omega
                apply hcr_all2; intro y hy; by_contra hne2
                have hy3 : 3 ≤ y := by have := hcr2 y hy; omega
                exact h33 ⟨⟨x, hx, hx3⟩, ⟨y, hy, hy3⟩⟩
              by_cases h2c : 2 ∈ cr
              · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c
                have hbr_ge2 : 2 ≤ br.card := by
                  by_contra hlt
                  have hbr1' : br.card = 1 := by omega
                  have hbs_eq : br.sum = 2 := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2, hbr1']; rfl
                  have hd4 : d = 4 := by omega
                  rw [Multiset.sum_cons] at hcs; omega
                have hbr_cnt : 2 ≤ br.count 2 := by
                  rw [multiset_eq_replicate_of_all_eq hbr_all2, Multiset.count_replicate_self]; exact hbr_ge2
                rcases multiset_sub_replicate (m := br) (v := 2) (k := 2) hbr_cnt with ⟨br'', hbr_eq⟩
                have hrep2 : Multiset.replicate 2 2 = (2 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) := rfl
                rw [hrep2, Multiset.cons_add, Multiset.cons_add, zero_add] at hbr_eq
                subst hbr_eq
                have hprev := ih (d - 2) (by omega) (h := h) (br := 2 ::ₘ br'') (cr := cr') hh
                  (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
                  (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbs; omega)
                  (by rw [Multiset.sum_cons] at hcs; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                exact hasR1Edge_cast (by omega) (by omega)
                  (hasR1Edge_symm (hasR1Edge_subdiv_z2_preserve (hasR1Edge_symm hprev)))
              · have hcr3 : ∀ y ∈ cr, 3 ≤ y := fun y hy => by
                  have := hcr2 y hy; have hn : y ≠ 2 := fun heq => h2c (heq ▸ hy); omega
                by_cases hh1 : h = 1
                · subst hh1
                  have hbs_eq : br.sum = 2 * br.card := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2]; simp [mul_comm]
                  have hcr_ge := multiset_sum_ge_mul_card hcr3
                  have hcr_c1 : cr.card = 1 := by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr1; omega
                  have hbr_c2 : br.card = 2 := by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr_c1; omega
                  have hd6 : d = 6 := by clear * - hbs hbs_eq hbr_c2; omega
                  rcases Multiset.card_eq_one.mp hcr_c1 with ⟨y, rfl⟩
                  have hy3 : y = 3 := by simp [hd6] at hcs; omega
                  subst hy3
                  have hbr_eq : br = {2, 2} := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2, hbr_c2]; rfl
                  subst hbr_eq
                  exact hasR1Edge_cast hd6.symm hd6.symm hasR1Edge_T6_33
                · exact hasR1Edge_symm (hasR1Edge_23_s0_torus_drop (d := d) (h := h) (w0 := 3) (v0 := 2) (by omega) (by omega) (by omega) hcr3 hbr_all2 hcs hbs
                    (by omega) (fun hlt hh' hXp hYp hXs' hYs' hrh' =>
                      hasR1Edge_symm (ih _ hlt hh' hYp hXp hYs' hXs' (by omega))))

/-- Marked `(2, 2)` edge for `h ≥ 1`, all `2 ≤ f ≤ d`. -/
private lemma hasR1Edge_22 :
    ∀ (d : ℕ) {h f : ℕ} {br cr : Multiset ℕ},
    1 ≤ h → 2 ≤ f → f ≤ d →
    (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
    2 + br.sum = d → 2 + cr.sum = d →
    (2 ::ₘ br).card + (2 ::ₘ cr).card + 2 * h = f + 1 →
    HasR1Edge d f (2 ::ₘ br) (2 ::ₘ cr) 2 2 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro h f br cr hh hf2 hfd hbrp hcrp hbs hcs hrh
    have hrh' : br.card + cr.card + 2 * h + 1 = f := by
      rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
    by_cases hstar : br = 0 ∨ cr = 0
    · rcases hstar with rfl | rfl
      · simp at hbs; omega
      · simp at hcs; omega
    · have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inl h0))
      have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inr h0))
      -- Case 1: s = 0 and (2 in br or 2 in cr) -> subdiv_z2_add_y2 creates (2, 2)!
      by_cases hs2 : f = d ∧ (2 ∈ cr ∨ 2 ∈ br)
      · rcases hs2 with ⟨hfd_eq, h2c | h2b⟩
        · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c
          have hplain := hasR1_universal h (d := d - 2) (f := d - 2) (b := br) (c := 2 ::ₘ cr')
            hh (by omega) le_rfl (fun h0 => hstar (Or.inl h0)) (by simp)
            hbrp hcrp (by omega) (by omega) (by omega)
          exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_subdiv_z2_create22 hplain)
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2b
          have hplain := hasR1_universal h (d := d - 2) (f := d - 2) (b := cr) (c := 2 ::ₘ br')
            hh (by omega) le_rfl (fun h0 => hstar (Or.inr h0)) (by simp)
            hcrp hbrp (by omega) (by omega) (by omega)
          exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_symm (hasR1Edge_subdiv_z2_create22 hplain))
      -- Case 2: 1 in br -> lift_opB_preserve
      · by_cases h1b : 1 ∈ br
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h1b
          have hv2 : ∃ v' ∈ cr, 2 ≤ v' := by
            by_contra hno; push Not at hno
            have h1c : ∀ y ∈ cr, y = 1 := fun y hy => by have := hcrp y hy; have := hno y hy; omega
            have hcs1 : cr.sum = cr.card := by rw [multiset_eq_replicate_of_all_eq h1c]; simp
            rw [Multiset.card_cons] at hrh'; omega
          rcases hv2 with ⟨v', hv'_m, hv'2⟩
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
          have hprev := ih (d - 1) (by omega) (h := h) (f := f - 1) (br := br') (cr := (v' - 1) ::ₘ cr')
            hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
            (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbs; omega)
            (by rw [Multiset.sum_cons] at hcs ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
          have hl := hasR1Edge_lift_opB_preserve (d := d - 1) (f := f - 1)
            (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) hprev
          have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
          rwa [show v' - 1 + 1 = v' by omega] at hl'
        -- Case 3: 1 in cr -> lift_opW_preserve
        · by_cases h1c : 1 ∈ cr
          · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h1c
            have hw2 : ∃ w' ∈ br, 2 ≤ w' := by
              by_contra hno; push Not at hno
              have h1b' : ∀ x ∈ br, x = 1 := fun x hx => by have := hbrp x hx; have := hno x hx; omega
              have hbs1 : br.sum = br.card := by rw [multiset_eq_replicate_of_all_eq h1b']; simp
              rw [Multiset.card_cons] at hrh'; omega
            rcases hw2 with ⟨w', hw'_m, hw'2⟩
            obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
            have hprev := ih (d - 1) (by omega) (h := h) (f := f - 1) (br := (w' - 1) ::ₘ br') (cr := cr')
              hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
            have hl := hasR1Edge_symm (hasR1Edge_lift_opB_preserve (d := d - 1) (f := f - 1)
              (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) (hasR1Edge_symm hprev))
            have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
            rwa [show w' - 1 + 1 = w' by omega] at hl'
          -- Now br >= 2, cr >= 2
          · have hbr2 : ∀ x ∈ br, 2 ≤ x := fun x hx => by
              have := hbrp x hx; have hn : x ≠ 1 := fun heq => h1b (heq ▸ hx); omega
            have hcr2 : ∀ y ∈ cr, 2 ≤ y := fun y hy => by
              have := hcrp y hy; have hn : y ≠ 1 := fun heq => h1c (heq ▸ hy); omega
            -- Case 4: 2 in cr or 2 in br (so s >= 1, and other side has >= 3!) -> lift_opWA_preserve
            by_cases h2in : 2 ∈ cr ∨ 2 ∈ br
            · have hs1 : f < d := by
                by_contra hge; exact hs2 ⟨by omega, h2in⟩
              have hwa_step : ∀ (X Y : Multiset ℕ), 1 ≤ X.card → 1 ≤ Y.card →
                  (∀ x ∈ X, 2 ≤ x) → (∀ y ∈ Y, 2 ≤ y) →
                  2 + X.sum = d → 2 + Y.sum = d →
                  X.card + Y.card + 2 * h + 1 = f → (∃ w' ∈ X, 3 ≤ w') → 2 ∈ Y →
                  HasR1Edge d f (2 ::ₘ X) (2 ::ₘ Y) 2 2 := by
                intro X Y hX1 hY1 hX2 hY2 hXs hYs hrhXY hX3 h2Y
                rcases hX3 with ⟨w', hw'_m, hw'3⟩
                obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw'_m
                obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem h2Y
                have hprev : HasR1Edge (d - 2) (f - 1) (2 ::ₘ (w' - 2) ::ₘ Xr) (2 ::ₘ Yr) 2 2 := by
                  by_cases hYr0 : Yr = 0
                  · subst hYr0; simp at hYs; omega
                  · exact ih (d - 2) (by omega) (h := h) (f := f - 1) (br := (w' - 2) ::ₘ Xr) (cr := Yr)
                      hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrhXY; omega) (by omega)
                      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX2 x (Multiset.mem_cons_of_mem hx'); omega))
                      (fun y hy => by have := hY2 y (Multiset.mem_cons_of_mem hy); omega)
                      (by rw [Multiset.sum_cons] at hXs ⊢; omega)
                      (by rw [Multiset.sum_cons] at hYs; omega)
                      (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                have hl := hasR1Edge_lift_opWA_preserve (d := d - 2) (f := f - 1)
                  (by rw [Multiset.card_cons, Multiset.card_cons] at hrhXY; omega) (by omega) hprev
                have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                rwa [show w' - 2 + 2 = w' by omega] at hl'
              have hpair : ((∃ w' ∈ br, 3 ≤ w') ∧ 2 ∈ cr) ∨ ((∃ v' ∈ cr, 3 ≤ v') ∧ 2 ∈ br) := by
                have hnot_both2 : ¬ ((∀ x ∈ br, x = 2) ∧ (∀ y ∈ cr, y = 2)) := by
                  rintro ⟨h1, h2⟩
                  have hbs2 : br.sum = 2 * br.card := by rw [multiset_eq_replicate_of_all_eq h1]; simp [mul_comm]
                  have hcs2 : cr.sum = 2 * cr.card := by rw [multiset_eq_replicate_of_all_eq h2]; simp [mul_comm]
                  omega
                rcases h2in with h2c | h2b
                · by_cases h3b : ∃ w' ∈ br, 3 ≤ w'
                  · exact Or.inl ⟨h3b, h2c⟩
                  · push Not at h3b
                    have hbr_all2 : ∀ x ∈ br, x = 2 := fun x hx => by have := hbr2 x hx; have := h3b x hx; omega
                    have h2b : 2 ∈ br := by
                      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hbr1) with ⟨x, hx⟩
                      exact hbr_all2 x hx ▸ hx
                    have h3c : ∃ v' ∈ cr, 3 ≤ v' := by
                      by_contra hno; push Not at hno
                      exact hnot_both2 ⟨hbr_all2, fun y hy => by have := hcr2 y hy; have := hno y hy; omega⟩
                    exact Or.inr ⟨h3c, h2b⟩
                · by_cases h3c : ∃ v' ∈ cr, 3 ≤ v'
                  · exact Or.inr ⟨h3c, h2b⟩
                  · push Not at h3c
                    have hcr_all2 : ∀ y ∈ cr, y = 2 := fun y hy => by have := hcr2 y hy; have := h3c y hy; omega
                    have h2c : 2 ∈ cr := by
                      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcr1) with ⟨y, hy⟩
                      exact hcr_all2 y hy ▸ hy
                    have h3b : ∃ w' ∈ br, 3 ≤ w' := by
                      by_contra hno; push Not at hno
                      exact hnot_both2 ⟨fun x hx => by have := hbr2 x hx; have := hno x hx; omega, hcr_all2⟩
                    exact Or.inl ⟨h3b, h2c⟩
              rcases hpair with ⟨h3b, h2c⟩ | ⟨h3c, h2b⟩
              · exact hwa_step br cr hbr1 hcr1 hbr2 hcr2 hbs hcs hrh' h3b h2c
              · exact hasR1Edge_symm (hwa_step cr br hcr1 hbr1 hcr2 hbr2 hcs hbs (by omega) h3c h2b)
            -- Case 5: ALL of br >= 3 and ALL of cr >= 3!
            · push Not at h2in
              have hbr3 : ∀ x ∈ br, 3 ≤ x := fun x hx => by
                have := hbr2 x hx; have hn : x ≠ 2 := fun heq => h2in.2 (heq ▸ hx); omega
              have hcr3 : ∀ y ∈ cr, 3 ≤ y := fun y hy => by
                have := hcr2 y hy; have hn : y ≠ 2 := fun heq => h2in.1 (heq ▸ hy); omega
              rcases multiset_min_exists (Multiset.card_pos.mp hbr1) with ⟨mb, hmb_m, hmb_min⟩
              rcases multiset_min_exists (Multiset.card_pos.mp hcr1) with ⟨mc, hmc_m, hmc_min⟩
              have hmb3 : 3 ≤ mb := hbr3 mb hmb_m
              have hmc3 : 3 ≤ mc := hcr3 mc hmc_m
              by_cases hh2 : 2 ≤ h
              · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hmb_m
                obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hmc_m
                have hprev := ih (d - 2) (by omega) (h := h - 1) (f := f - 2)
                  (br := (mb - 2) ::ₘ br') (cr := (mc - 2) ::ₘ cr')
                  (by omega) (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hbr3 x (Multiset.mem_cons_of_mem hx'); omega))
                  (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => by have := hcr3 y (Multiset.mem_cons_of_mem hy'); omega))
                  (by rw [Multiset.sum_cons] at hbs ⊢; omega)
                  (by rw [Multiset.sum_cons] at hcs ⊢; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                have hl := hasR1Edge_lift_handle_2_opA_preserve 0 (d := d - 2) (f := f - 2)
                  (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) hprev
                have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                rwa [show mb - 2 + 2 + 0 = mb by omega, show mc - 2 + 2 + 0 = mc by omega] at hl'
              · -- h = 1: WLOG mb <= mc; then t = mb - 3 <= d - f unconditionally!
                have hh1 : h = 1 := by omega
                subst hh1
                have hsolve : ∀ (X Y : Multiset ℕ) (m1 m2 : ℕ),
                    1 ≤ X.card → 1 ≤ Y.card → m1 ∈ X → m2 ∈ Y →
                    (∀ x ∈ X, m1 ≤ x) → (∀ y ∈ Y, m2 ≤ y) →
                    3 ≤ m1 → m1 ≤ m2 → 2 + X.sum = d → 2 + Y.sum = d →
                    X.card + Y.card + 3 = f → HasR1Edge d f (2 ::ₘ X) (2 ::ₘ Y) 2 2 := by
                  intro X Y m1 m2 hX1 hY1 hm1_m hm2_m hm1_min hm2_min hm1_3 hm12 hXs hYs hrhXY
                  obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hm1_m
                  obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem hm2_m
                  set t := m1 - 3
                  have hXge := multiset_sum_ge_mul_card hm1_min
                  have hYge := multiset_sum_ge_mul_card (fun y hy => hm12.trans (hm2_min y hy))
                  have ht_le : t ≤ d - f := by
                    have hK2 : 2 ≤ (m1 ::ₘ Xr).card + (m2 ::ₘ Yr).card := by omega
                    have hm1_eq : m1 = t + 3 := by omega
                    have hle2 : 2 * (t + f) ≤ 2 * d := by
                      nlinarith only [hXge, hYge, hXs, hYs, hrhXY, hK2, hm1_eq]
                    omega
                  have hmt := universal_multiTree_edgeAt (d - 2 - t) (w := 2) (v := 2)
                    (b_rem := 1 ::ₘ Xr) (c_rem := (m2 - m1 + 1) ::ₘ Yr)
                    (by simp only [Multiset.card_cons] at hrhXY ⊢; omega) (by omega) (by omega) (by omega)
                    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hm1_min x (Multiset.mem_cons_of_mem hx'); omega))
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => by have := hm2_min y (Multiset.mem_cons_of_mem hy'); omega))
                    (by rw [Multiset.sum_cons] at hXs ⊢; omega)
                    (by rw [Multiset.sum_cons] at hYs ⊢; omega)
                    (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                    (Or.inl (Multiset.mem_cons_self 1 Xr))
                  have hr0 : HasR1Edge (d - 2 - t) (f - 2) (2 ::ₘ 1 ::ₘ Xr) (2 ::ₘ (m2 - m1 + 1) ::ₘ Yr) 2 2 :=
                    hasR1Edge_cast rfl (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                      (hasR1Edge_of_multiTreeEdgeAt hmt)
                  have hl := hasR1Edge_lift_handle_2_opA_preserve t (d := d - 2 - t) (f := f - 2)
                    (by simp only [Multiset.card_cons] at hrhXY; omega) (by omega) hr0
                  have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                  rwa [show 1 + 2 + t = m1 by omega, show m2 - m1 + 1 + 2 + t = m2 by omega] at hl'
                by_cases hle_m : mb ≤ mc
                · exact hsolve br cr mb mc hbr1 hcr1 hmb_m hmc_m hmb_min hmc_min hmb3 hle_m hbs hcs hrh'
                · exact hasR1Edge_symm (hsolve cr br mc mb hcr1 hbr1 hmc_m hmb_m hmc_min hmb_min hmc3
                    (by omega) hcs hbs (by omega))

/-- Universal Higher-Genus Marked-Edge Theorem: every higher-genus (`h ≥ 1`) single-non-digon
    profile `(d, f, w ::ₘ br, v ::ₘ cr)` with `2 ≤ f ≤ d`, `w, v ≥ 1`, `(w, v) ≠ (1, 1)` admits a
    transitive realization with a marked `(w, v)` edge (unconditionally for ALL `s ≥ 0`, ALL `gcd`). -/
private lemma hasR1Edge_universal {d h f w v : ℕ} {br cr : Multiset ℕ}
    (hh : 1 ≤ h) (hf2 : 2 ≤ f) (hfd : f ≤ d)
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hwv3 : 3 ≤ w + v)
    (hbrp : ∀ x ∈ br, 1 ≤ x) (hcrp : ∀ y ∈ cr, 1 ≤ y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hrh : (w ::ₘ br).card + (v ::ₘ cr).card + 2 * h = f + 1) :
    HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := by
  have hrh' : br.card + cr.card + 2 * h + 1 = f := by
    rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
  -- Case 0: star (br = 0 or cr = 0)
  by_cases hstar : br = 0 ∨ cr = 0
  · rcases hstar with rfl | rfl
    · have hwd : w = d := by simpa using hbs
      subst hwd
      exact hasR1Edge_of_star_left (hasR1_universal h hh hf2 hfd (by simp) (by simp)
        (fun x hx => by rw [Multiset.mem_singleton.mp hx]; exact hw1)
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h' => by omega) (fun hy' => hcrp y hy'))
        (by simp) (by simpa using hcs) (by exact hrh))
    · have hvd : v = d := by simpa using hcs
      subst hvd
      exact hasR1Edge_symm (hasR1Edge_of_star_left (hasR1_universal h hh hf2 hfd (by simp) (by simp)
        (fun y hy => by rw [Multiset.mem_singleton.mp hy]; exact hv1)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h' => by omega) (fun hx' => hbrp x hx'))
        (by simp) (by simpa using hbs) (by rw [add_comm ({v} : Multiset ℕ).card]; exact hrh)))
  · have hbr_ne : br ≠ 0 := fun h0 => hstar (Or.inl h0)
    have hcr_ne : cr ≠ 0 := fun h0 => hstar (Or.inr h0)
    have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr hbr_ne
    have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr hcr_ne
    -- Case 1: w = 1 or v = 1
    by_cases hw_eq1 : w = 1
    · subst hw_eq1
      have hplain := hasR1_universal h (d := d - 1) (f := f - 1) (b := br) (c := (v - 1) ::ₘ cr)
        hh (by omega) (by omega) hbr_ne (by simp) hbrp
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
        (by omega) (by rw [Multiset.sum_cons]; omega)
        (by rw [Multiset.card_cons]; omega)
      have hl := hasR1_lift_opB (d := d - 1) (f := f - 1) (by omega) (by omega) hplain
      have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
      rwa [show v - 1 + 1 = v by omega] at hl'
    · by_cases hv_eq1 : v = 1
      · subst hv_eq1
        have hplain := hasR1_universal h (d := d - 1) (f := f - 1) (b := cr) (c := (w - 1) ::ₘ br)
          hh (by omega) (by omega) hcr_ne (by simp) hcrp
          (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
          (by omega) (by rw [Multiset.sum_cons]; omega)
          (by rw [Multiset.card_cons]; omega)
        have hl := hasR1Edge_symm (hasR1_lift_opB (d := d - 1) (f := f - 1) (by omega) (by omega) hplain)
        have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
        rwa [show w - 1 + 1 = w by omega] at hl'
      -- Now w >= 2 and v >= 2
      · by_cases h33 : 3 ≤ w ∧ 3 ≤ v
        · rcases h33 with ⟨hw3, hv3⟩
          by_cases hh2 : 2 ≤ h
          · have hplain := hasR1_universal (h - 1) (d := d - 2) (f := f - 2)
              (b := (w - 2) ::ₘ br) (c := (v - 2) ::ₘ cr)
              (by omega) (by omega) (by omega) (by simp) (by simp)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
              (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.sum_cons]; omega)
              (by simp only [Multiset.card_cons]; omega)
            have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hplain
            have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
            rwa [show w - 2 + 2 = w by omega, show v - 2 + 2 = v by omega] at hl'
          · -- h = 1, w >= 3, v >= 3: coprime dichotomy between (w-2, v-2) and (w-3, v-3)!
            have hh1 : h = 1 := by omega
            subst hh1
            set B1 := (w - 2) ::ₘ br
            set C1 := (v - 2) ::ₘ cr
            set g1 := (B1 + C1).gcd
            set K := br.card + cr.card + 1
            have hR4a : g1 * K ≤ d - 2 → HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := fun hgd => by
              have hmt := universal_multiTree (B1.card + C1.card) (d := d - 2) rfl
                (by simp [B1]) (by simp [C1])
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
                (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
                (by simp [B1]; omega) (by simp [C1]; omega)
                (by rw [show B1.card + C1.card - 1 = K by simp only [B1, C1, K, Multiset.card_cons]; omega]; exact hgd)
              have hr0 : HasR1 (d - 2) (f - 2) B1 C1 :=
                hasR1_cast rfl (by simp only [B1, C1, Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
              have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hr0
              have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
              rwa [show w - 2 + 2 = w by omega, show v - 2 + 2 = v by omega] at hl'
            by_cases hg1_le : g1 * K ≤ d - 2
            · exact hR4a hg1_le
            · have hg1_ge2 : 2 ≤ g1 := by
                by_contra hlt
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [B1]) (fun x hx => by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                  · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy'))
                have : g1 = 1 := by omega
                rw [this, one_mul] at hg1_le; omega
              have hw4 : 4 ≤ w := by
                have : g1 ≤ w - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self (w - 2) br))))
                omega
              have hv4 : 4 ≤ v := by
                have : g1 ≤ v - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self (v - 2) cr))))
                omega
              have hs1 : f + 1 ≤ d := by
                have hge := multiset_sum_ge_mul_card (s := B1 + C1) (m := 2) (fun x hx => by
                  have hpos : 0 < x := by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy')
                  exact le_trans hg1_ge2 (dvd_le_of_pos hpos (Multiset.gcd_dvd hx)))
                simp only [B1, C1, Multiset.sum_add, Multiset.sum_cons, Multiset.card_add, Multiset.card_cons] at hge
                omega
              set B2 := (w - 3) ::ₘ br
              set C2 := (v - 3) ::ₘ cr
              set g2 := (B2 + C2).gcd
              have hcop : Nat.Coprime g1 g2 := by
                rw [Nat.coprime_iff_gcd_eq_one]
                set k := Nat.gcd g1 g2
                have hk1 : k ∣ w - 2 := (Nat.gcd_dvd_left g1 g2).trans
                  (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hk2 : k ∣ w - 3 := (Nat.gcd_dvd_right g1 g2).trans
                  (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hk_dvd1 : k ∣ 1 := by rw [show 1 = (w - 2) - (w - 3) by omega]; exact Nat.dvd_sub hk1 hk2
                exact Nat.eq_one_of_dvd_one hk_dvd1
              have hR4b : g2 * K ≤ d - 3 → HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := fun hgd => by
                have hmt := universal_multiTree (B2.card + C2.card) (d := d - 3) rfl
                  (by simp [B2]) (by simp [C2])
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
                  (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
                  (by simp [B2]; omega) (by simp [C2]; omega)
                  (by rw [show B2.card + C2.card - 1 = K by simp only [B2, C2, K, Multiset.card_cons]; omega]; exact hgd)
                have hr0 : HasR1 (d - 3) (f - 2) B2 C2 :=
                  hasR1_cast rfl (by simp only [B2, C2, Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
                have h1 := hasR1_lift_handle_2_gen (d := d - 3) (f := f - 2) (by omega) (by omega) hr0
                have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 3 + 2) (f := f - 2 + 2) (by omega) h1
                have h2' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) h2
                rwa [show w - 3 + 2 + 1 = w by omega, show v - 3 + 2 + 1 = v by omega] at h2'
              by_cases hg2_le : g2 * K ≤ d - 3
              · exact hR4b hg2_le
              · exfalso
                have hg2_ge2 : 2 ≤ g2 := by
                  by_contra hlt
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [B2]) (fun x hx => by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy'))
                  have : g2 = 1 := by omega
                  rw [this, one_mul] at hg2_le; omega
                have hrest_ge : ∀ x ∈ br + cr, g1 * g2 ≤ x := fun x hx => by
                  have h1 : g1 ∣ x := Multiset.gcd_dvd (by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                  have h2 : g2 ∣ x := Multiset.gcd_dvd (by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                  have hxpos : 0 < x := by
                    rcases Multiset.mem_add.mp hx with h | h; exact hbrp x h; exact hcrp x h
                  exact dvd_le_of_pos hxpos (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
                have hsum_rc := multiset_sum_ge_mul_card hrest_ge
                rw [Multiset.sum_add, Multiset.card_add] at hsum_rc
                have hw1_ge : g1 ≤ w - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hv1_ge : g1 ≤ v - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
                have hw2_ge : g2 ≤ w - 3 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hv2_ge : g2 ≤ v - 3 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
                have hmax3 : 3 ≤ g1 ∨ 3 ≤ g2 := by
                  by_contra hno; push Not at hno
                  have h1 : g1 = 2 := by omega
                  have h2 : g2 = 2 := by omega
                  rw [h1, h2] at hcop; exact absurd hcop (by decide)
                rcases hmax3 with hg1_3 | hg2_3
                · have hw2_ge' : g2 + 3 ≤ w := by omega
                  have hv2_ge' : g2 + 3 ≤ v := by omega
                  have h3g : 3 * g2 ≤ g1 * g2 := Nat.mul_le_mul_right g2 hg1_3
                  have hsum3 : (br.card + cr.card) * (3 * g2) ≤ br.sum + cr.sum :=
                    le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
                  have hle2 : 2 * (g2 * K + 3) ≤ 2 * d := by
                    dsimp only [K]; nlinarith only [hsum3, hw2_ge', hv2_ge', hbs, hcs]
                  exact hg2_le (by omega)
                · have hw1_ge' : g1 + 2 ≤ w := by omega
                  have hv1_ge' : g1 + 2 ≤ v := by omega
                  have h3g : 3 * g1 ≤ g1 * g2 := by rw [mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
                  have hsum3 : (br.card + cr.card) * (3 * g1) ≤ br.sum + cr.sum :=
                    le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
                  have hle2 : 2 * (g1 * K + 2) ≤ 2 * d := by
                    dsimp only [K]; nlinarith only [hsum3, hw1_ge', hv1_ge', hbs, hcs]
                  exact hg1_le (by omega)
        -- Now min(w, v) = 2!
        · have hw2_or_v2 : w = 2 ∨ v = 2 := by omega
          have hcase_w2 : ∀ {v0 : ℕ} {X Y : Multiset ℕ}, 2 ≤ v0 →
              1 ≤ X.card → 1 ≤ Y.card → (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y) →
              2 + X.sum = d → v0 + Y.sum = d → X.card + Y.card + 2 * h + 1 = f →
              HasR1Edge d f (2 ::ₘ X) (v0 ::ₘ Y) 2 v0 := by
            intro v0 X Y hv02 hX1 hY1 hXp hYp hXs hYs hrhXY
            by_cases hv4 : 4 ≤ v0
            · have hr0 : HasR1 (d - 2) (f - 2) X (1 ::ₘ (v0 - 3) ::ₘ Y) := by
                by_cases hh1 : h = 1
                · subst hh1
                  have hg1 : (X + (1 ::ₘ (v0 - 3) ::ₘ Y)).gcd = 1 :=
                    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 1 _)))
                  have hmt := universal_multiTree (X.card + (1 ::ₘ (v0 - 3) ::ₘ Y).card) (d := d - 2) rfl
                    (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega)
                      (fun hy1 => (Multiset.mem_cons.mp hy1).elim (fun h => by omega) (fun hy2 => hYp y hy2)))
                    (by omega) (by rw [Multiset.sum_cons, Multiset.sum_cons]; omega)
                    (by rw [hg1, one_mul, Multiset.card_cons, Multiset.card_cons]; omega)
                  exact hasR1_cast rfl (by simp only [Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
                · exact hasR1_universal (h - 1) (d := d - 2) (f := f - 2)
                    (by omega) (by omega) (by omega) (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega)
                      (fun hy1 => (Multiset.mem_cons.mp hy1).elim (fun h => by omega) (fun hy2 => hYp y hy2)))
                    (by omega) (by rw [Multiset.sum_cons, Multiset.sum_cons]; omega)
                    (by simp only [Multiset.card_cons]; omega)
              exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_w2_ge4 (d := d - 2) (f := f - 2) (by omega) (by omega) hv4 hr0)
            · by_cases hv3 : v0 = 3
              · subst hv3
                by_cases hs1 : f < d
                · have hplain := hasR1_universal h (d := d - 2) (f := f - 1) (b := X) (c := 1 ::ₘ Y)
                    hh (by omega) (by omega) (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hYp y hy'))
                    (by omega) (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.card_cons]; omega)
                  have h1 := hasR1_lift_opB (d := d - 2) (f := f - 1) (by omega) (by omega) hplain
                  have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 2 + 1) (f := f - 1 + 1) (by omega) h1
                  exact hasR1Edge_cast (by omega) (by omega) h2
                · exact hasR1Edge_cast rfl (by omega)
                    (hasR1Edge_23_s0 d hh hXp hYp hXs hYs (by simp only [Multiset.card_cons]; omega))
              · have hv_eq2 : v0 = 2 := by omega
                subst hv_eq2
                exact hasR1Edge_22 d hh hf2 hfd hXp hYp hXs hYs (by simp only [Multiset.card_cons]; omega)
          rcases hw2_or_v2 with rfl | rfl
          · exact hcase_w2 (by omega) hbr1 hcr1 hbrp hcrp hbs hcs hrh'
          · exact hasR1Edge_symm (hcase_w2 (by omega) hcr1 hbr1 hcrp hbrp hcs hbs (by omega))

private def HasEdgeAt (d : ℕ) (a b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

/-- 2-edge gluing of an arbitrary `HasEdgeAt` base map onto a `HasMultiTreeEdgeAt`. -/
private lemma glue_2edge_gen {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {a₁ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x =
        a₁ + ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' =
      a₁ + ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) := by
    rw [permSum_fullCycleType, hfx₁, hfx₂]
    have h2 : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [h2]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hmerge
    have hcancel : fullCycleType y' + ({w₁} + {w₂}) = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂})
          = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁, hzu₂] at hmerge
    have hcancel : fullCycleType z' + ({v₁} + {v₂}) = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
      calc fullCycleType z' + ({v₁} + {v₂})
          = fullCycleType z' + {v₁, v₂} := rfl
        _ = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- Embed a genus-0 multi-tree with marked edge `(w, v)` directly into `HasEdgeAt`. -/
private lemma hasEdgeAt_of_multiTreeEdgeAt {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) :
    HasEdgeAt d ((b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1) b c w v := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

/-- Composable 2-edge gluing of ANY two `HasEdgeAt` maps (arbitrary face profiles `a₁, a₂`
    and arbitrary genera): merges `(w₁, w₂) ↦ w₁ + w₂` and `(v₁, v₂) ↦ v₁ + v₂`, adds face
    profiles `a₁ + a₂`, and preserves `HasEdgeAt` at the merged `(w₁ + w₂, v₁ + v₂)` edge. -/
private lemma glue_2edge_edgeAt_at {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {a₁ a₂ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasEdgeAt d₂ a₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    HasEdgeAt (d₁ + d₂) (a₁ + a₂) ((w₁ + w₂) ::ₘ (b₁' + b₂')) ((v₁ + v₂) ::ₘ (c₁' + c₂'))
      (w₁ + w₂) (v₁ + v₂) := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' = a₁ + a₂ := by
    rw [show x' = permSum x₁ x₂ from rfl, permSum_fullCycleType, hfx₁, hfx₂]
  have hny : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hnz : ¬ (permSum z₁ z₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hmerge
    have hcancel : fullCycleType y' + ({w₁} + {w₂}) = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂})
          = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) hnz
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁, hzu₂] at hmerge
    have hcancel : fullCycleType z' + ({v₁} + {v₂}) = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
      calc fullCycleType z' + ({v₁} + {v₂})
          = fullCycleType z' + {v₁, v₂} := rfl
        _ = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hy_e1 : oL y' e₁ = w₁ + w₂ := by
    rw [oL_mul_swap_left (permSum y₁ y₂) hny, permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂]
  have hz_e1 : oL z' e₁ = v₁ + v₂ := by
    have hconj : z' = permSum z₁ z₂ * swap ((permSum z₁ z₂)⁻¹ e₁) ((permSum z₁ z₂)⁻¹ e₂) := by
      have h1 : τ * permSum z₁ z₂ = permSum z₁ z₂ * ((permSum z₁ z₂)⁻¹ * τ * permSum z₁ z₂) := by group
      rw [show z' = τ * permSum z₁ z₂ from rfl, h1]
      congr 1
      apply Equiv.ext; intro k
      simp only [τ, Perm.mul_apply]
      by_cases h1k : permSum z₁ z₂ k = e₁
      · rw [h1k, swap_apply_left]
        have hk : k = (permSum z₁ z₂)⁻¹ e₁ := by rw [← h1k, perm_inv_apply]
        rw [hk, swap_apply_left]
      · by_cases h2k : permSum z₁ z₂ k = e₂
        · rw [h2k, swap_apply_right]
          have hk : k = (permSum z₁ z₂)⁻¹ e₂ := by rw [← h2k, perm_inv_apply]
          rw [hk, swap_apply_right]
        · rw [swap_apply_of_ne_of_ne h1k h2k, perm_inv_apply]
          have hne1 : k ≠ (permSum z₁ z₂)⁻¹ e₁ := fun h => h1k (by rw [h, perm_apply_inv])
          have hne2 : k ≠ (permSum z₁ z₂)⁻¹ e₂ := fun h => h2k (by rw [h, perm_apply_inv])
          rw [swap_apply_of_ne_of_ne hne1 hne2]
    have hsc1 : (permSum z₁ z₂).SameCycle e₁ ((permSum z₁ z₂)⁻¹ e₁) := ⟨-1, rfl⟩
    have hsc2 : (permSum z₁ z₂).SameCycle e₂ ((permSum z₁ z₂)⁻¹ e₂) := ⟨-1, rfl⟩
    have hnz_inv : ¬ (permSum z₁ z₂).SameCycle ((permSum z₁ z₂)⁻¹ e₁) ((permSum z₁ z₂)⁻¹ e₂) :=
      fun h => hnz ((hsc1.trans h).trans hsc2.symm)
    have hsc_z' : z'.SameCycle ((permSum z₁ z₂)⁻¹ e₁) e₁ := by
      have h1 : z' ((permSum z₁ z₂)⁻¹ e₁) = e₂ := by
        rw [hconj, Perm.mul_apply, swap_apply_left, perm_apply_inv]
      have h2 : z'.SameCycle ((permSum z₁ z₂)⁻¹ e₁) ((permSum z₁ z₂)⁻¹ e₂) := by
        rw [hconj]
        exact (sameCycle_mul_swap (permSum z₁ z₂) hnz_inv ((permSum z₁ z₂)⁻¹ e₂)).mpr
          (Or.inr (SameCycle.refl _ _))
      have h3 : z' ((permSum z₁ z₂)⁻¹ e₂) = e₁ := by
        rw [hconj, Perm.mul_apply, swap_apply_right, perm_apply_inv]
      exact h2.trans ⟨1, by simpa using h3⟩
    rw [← oL_of_sameCycle hsc_z', hconj, oL_mul_swap_left (permSum z₁ z₂) hnz_inv,
      ← oL_of_sameCycle hsc1, ← oL_of_sameCycle hsc2, permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂]
  exact ⟨x', y', z', e₁, hxyz', htr', hfx', hfy', hfz', hy_e1, hz_e1⟩

/-- Edge-preserving 2-edge gluing of a `HasEdgeAt` map onto a `HasMultiTreeEdgeAt`. -/
private lemma glue_2edge_gen_at {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {a₁ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    HasEdgeAt (d₁ + d₂)
      (a₁ + ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1))
      ((w₁ + w₂) ::ₘ (b₁' + b₂')) ((v₁ + v₂) ::ₘ (c₁' + c₂')) (w₁ + w₂) (v₁ + v₂) := by
  have h2 := hasEdgeAt_of_multiTreeEdgeAt ht₂
  have hc : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hc] at h2
  exact glue_2edge_edgeAt_at ht₁ h2

/-- Excess above 2: `e2 m = ∑ (x - 2)` over `x ∈ m`. -/
private def e2 (m : Multiset ℕ) : ℕ := (m.map (fun x => x - 2)).sum

private lemma perm_apply_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (h2 : oL p u = 2) : p (p u) = u ∧ p u ≠ u := by
  have hne : p u ≠ u := fun hf => by have := (oL_eq_one_iff p u).mpr hf; omega
  have hcy : (p.cycleOf u).IsCycle := Equiv.Perm.isCycle_cycleOf p hne
  have hord : orderOf (p.cycleOf u) = 2 := by
    rw [Equiv.Perm.IsCycle.orderOf hcy, ← oL_eq_card_cycleOf hne]; exact h2
  have hpow : (p.cycleOf u) ^ 2 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hpp : (p ^ 2) u = u := by
    have := congrArg (fun q : Perm (Fin d) => q u) hpow
    simpa [Equiv.Perm.cycleOf_pow_apply_self] using this
  exact ⟨by simpa [sq] using hpp, hne⟩

private lemma sameCycle_eq_or_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u v : Fin d}
    (h2 : oL p u = 2) (hsc : p.SameCycle u v) : v = u ∨ v = p u := by
  rcases perm_apply_apply_of_oL_two h2 with ⟨hpp, _⟩
  rcases hsc with ⟨k, rfl⟩
  have hpow : ∀ n : ℕ, (p ^ n) u = u ∨ (p ^ n) u = p u := by
    intro n; induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, hpp])
  have hinv : p⁻¹ u = p u := by rw [inv_eq_iff_eq]; exact hpp.symm
  cases k with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    have hneg : ∀ m : ℕ, (p⁻¹ ^ m) u = u ∨ (p⁻¹ ^ m) u = p u := by
      intro m; induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (by rw [h, hinv])
        · exact Or.inl (by rw [h, perm_inv_apply])
    simpa [zpow_negSucc, inv_pow] using hneg (n + 1)

private lemma hasEdgeAt_of_hasR1Edge {d f : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hr : HasR1Edge d f b c w v) :
    HasEdgeAt d (f ::ₘ Multiset.replicate (d - f) 1) b c w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

/-- Iterated `lift_opA` on a marked `HasMultiTreeEdgeAt` dart: `t` steps increment `(w₀, v₀)` by `t`. -/
private lemma hasMultiTreeEdgeAt_iter_opA :
    ∀ (t : ℕ) {d₀ w₀ v₀ : ℕ} {B' C' : Multiset ℕ},
    1 ≤ w₀ → 1 ≤ v₀ → B'.card + C'.card + 1 ≤ d₀ →
    HasMultiTreeEdgeAt d₀ (w₀ ::ₘ B') (v₀ ::ₘ C') w₀ v₀ →
    HasMultiTreeEdgeAt (d₀ + t) ((w₀ + t) ::ₘ B') ((v₀ + t) ::ₘ C') (w₀ + t) (v₀ + t) := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _ _ _ h; simpa using h
  | succ t ih =>
    intro d₀ w₀ v₀ B' C' hw₀ hv₀ hle h
    have hpre := ih hw₀ hv₀ hle h
    rcases hpre with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hy_same, _, hz_same⟩
    let sw := swap u.succ (0 : Fin (d₀ + t + 1))
    let x1 := sw * ext0 x * sw
    let y1 := sw * ext0 y
    let z1 := ext0 z * sw
    have hcard_pre : ((w₀ + t) ::ₘ B').card + ((v₀ + t) ::ₘ C').card - 1 = B'.card + C'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    have hcard_new : ((w₀ + (t + 1)) ::ₘ B').card + ((v₀ + (t + 1)) ::ₘ C').card - 1 = B'.card + C'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [hcard_pre] at hfx
    have hfx1' : fullCycleType x1 = (B'.card + C'.card + 1) ::ₘ
        Multiset.replicate (d₀ + (t + 1) - (B'.card + C'.card + 1)) 1 := by
      rw [hfx1, hfx]
      have hrep : d₀ + (t + 1) - (B'.card + C'.card + 1) = (d₀ + t - (B'.card + C'.card + 1)) + 1 := by omega
      rw [hrep, Multiset.replicate_add, Multiset.replicate_one]
      simp only [← Multiset.singleton_add]; abel
    have hfy1' : fullCycleType y1 = (w₀ + (t + 1)) ::ₘ B' := by
      rw [hyu, hfy] at hfy1
      have h2 : fullCycleType y1 + {w₀ + t} = ((w₀ + (t + 1)) ::ₘ B') + {w₀ + t} := by
        rw [hfy1, show w₀ + t + 1 = w₀ + (t + 1) by omega]; simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hfz1' : fullCycleType z1 = (v₀ + (t + 1)) ::ₘ C' := by
      rw [hzu, hfz] at hfz1
      have h2 : fullCycleType z1 + {v₀ + t} = ((v₀ + (t + 1)) ::ₘ C') + {v₀ + t} := by
        rw [hfz1, show v₀ + t + 1 = v₀ + (t + 1) by omega]; simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hyu1 : oL y1 u.succ = w₀ + (t + 1) := by
      have := (hy_same u (SameCycle.refl y u)).1; rw [hyu] at this; omega
    have hzu1 : oL z1 u.succ = v₀ + (t + 1) := by
      have := (hz_same u (SameCycle.refl z u)).1; rw [hzu] at this; omega
    exact edgeAt_cast (by omega) ⟨x1, y1, z1, u.succ, hxyz1, htr1,
      by rw [hcard_new, show d₀ + t + 1 - (B'.card + C'.card + 1) = d₀ + (t + 1) - (B'.card + C'.card + 1) by omega]; exact hfx1',
      hfy1', hfz1', hyu1, hzu1⟩

/-- Genus-0 multi-tree with TWO disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)`
    (lying on distinct `y`-cycles and distinct `z`-cycles). -/
private def HasMultiTreeTwoEdges (d : ℕ) (b c : Multiset ℕ) (w₁ v₁ w₂ v₂ : ℕ) : Prop :=
  ∃ x y z : Perm (Fin d), ∃ u₁ u₂ : Fin d,
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u₁ = w₁ ∧ oL z u₁ = v₁ ∧
    oL y u₂ = w₂ ∧ oL z u₂ = v₂ ∧
    ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂

/-- Arbitrary-face map with TWO disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
private def HasTwoEdges (d : ℕ) (a b c : Multiset ℕ) (w₁ v₁ w₂ v₂ : ℕ) : Prop :=
  ∃ x y z : Perm (Fin d), ∃ u₁ u₂ : Fin d,
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u₁ = w₁ ∧ oL z u₁ = v₁ ∧
    oL y u₂ = w₂ ∧ oL z u₂ = v₂ ∧
    ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂

private lemma hasMultiTreeTwoEdges_cast {d d' : ℕ} (hd : d = d') {b c : Multiset ℕ}
    {w₁ v₁ w₂ v₂ : ℕ} (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d' b c w₁ v₁ w₂ v₂ := by
  subst hd; exact h

private lemma hasMultiTreeTwoEdges_swap_edges {d : ℕ} {b c : Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
    (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d b c w₂ v₂ w₁ v₁ := by
  rcases h with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  exact ⟨x, y, z, u₂, u₁, hxyz, htr, hfx, hfy, hfz, hy2, hz2, hy1, hz1,
    fun hc => hny hc.symm, fun hc => hnz hc.symm⟩

private lemma hasMultiTreeTwoEdges_symm {d : ℕ} {b c : Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
    (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d c b v₁ w₁ v₂ w₂ := by
  rcases h with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, z⁻¹, g⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, g⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hij⟩
    exact ⟨g, hsub hg, hij⟩
  have hfx' : fullCycleType x⁻¹ =
      (c.card + b.card - 1) ::ₘ Multiset.replicate (d - (c.card + b.card - 1)) 1 := by
    rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  exact ⟨x⁻¹, z⁻¹, y⁻¹, u₁, u₂, hxyz', htr', hfx',
    by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy],
    by rw [oL_inv, hz1], by rw [oL_inv, hy1],
    by rw [oL_inv, hz2], by rw [oL_inv, hy2],
    fun hc => hnz ((sameCycle_inv_iff z u₁ u₂).mp hc),
    fun hc => hny ((sameCycle_inv_iff y u₁ u₂).mp hc)⟩

private lemma hasTwoEdges_of_multiTreeTwoEdges {d : ℕ} {b c : Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
    (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasTwoEdges d ((b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1)
      b c w₁ v₁ w₂ v₂ := by
  rcases h with ⟨x, y, z, u₁, u₂, rest⟩
  exact ⟨x, y, z, u₁, u₂, rest⟩

private lemma hasEdgeAt_of_r1Edge {d f : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (h : HasR1Edge d f b c w v) :
    HasEdgeAt d (f ::ₘ Multiset.replicate (d - f) 1) b c w v := by
  rcases h with ⟨x, y, z, u, rest⟩
  exact ⟨x, y, z, u, rest⟩

private lemma multiset_pair_eq_add (a b : ℕ) : ({a, b} : Multiset ℕ) = {a} + {b} := by
  rw [Multiset.singleton_add]; rfl

private lemma finset_inv_mem_of_mapsTo {α : Type*} [DecidableEq α] (S : Finset α) (a : Perm α)
    (hmaps : ∀ v ∈ S, a v ∈ S) {u : α} (hu : u ∈ S) : a⁻¹ u ∈ S := by
  have hsub : S.image a ⊆ S := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩; exact hmaps v hv
  have hcard : S.card ≤ (S.image a).card := by
    rw [Finset.card_image_of_injective S a.injective]
  have heq : S.image a = S := Finset.eq_of_subset_of_card_le hsub hcard
  have hu' : u ∈ S.image a := by rw [heq]; exact hu
  rcases Finset.mem_image.mp hu' with ⟨v, hv, hav⟩
  rw [← hav, perm_inv_apply]; exact hv

/-- Helper: in any genus-0 multi-tree (`fullCycleType x = f ::ₘ replicate (d - f) 1`),
    `oL x v = f` whenever `v` is NOT fixed by `x` (`x v ≠ v`). -/
private lemma oL_eq_f_of_multiTree {d f : ℕ} {x : Perm (Fin d)}
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    {v : Fin d} (hxv : x v ≠ v) : oL x v = f := by
  have hmem : oL x v ∈ fullCycleType x := oL_mem_fullCycleType x v
  rw [hfx, Multiset.mem_cons] at hmem
  rcases hmem with h | h
  · exact h
  · exfalso
    have h1 : oL x v = 1 := Multiset.eq_of_mem_replicate h
    exact hxv ((oL_eq_one_iff x v).mp h1)

/-- If `oL p u = 2`, then `p (p u) = u`. -/
private lemma apply_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (h2 : oL p u = 2) : p (p u) = u := by
  have hne : p u ≠ u := fun h => by have := (oL_eq_one_iff p u).mpr h; omega
  have hsc : p.SameCycle u (p (p u)) := sameCycle_of_nat_pow (k := 2) (by simp [pow_two])
  rcases sameCycle_eq_or_apply_of_oL_two h2 hsc with h | h
  · exact h
  · exact absurd (p.injective h) hne

/-- For any positive multiset `M`, `2 * M.card ≤ M.sum + M.count 1`. -/
private lemma multiset_sum_add_count1_ge_two_card (M : Multiset ℕ)
    (hpos : ∀ x ∈ M, 0 < x) : 2 * M.card ≤ M.sum + M.count 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have ih' := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
    by_cases ha1 : a = 1
    · subst ha1
      simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self]
      omega
    · simp only [Multiset.card_cons, Multiset.sum_cons,
        Multiset.count_cons_of_ne (Ne.symm ha1)]
      omega

/-- In a transitive triple `(x, y, z)`, if `u₁` and `u₂` lie on distinct `z`-cycles,
    then `u₁`'s `z`-cycle contains a dart `u` with `x (y u) ≠ y u`. -/
private lemma exists_nonfixed_on_z_cycle {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {u₁ u₂ : Fin d} (hnz : ¬ z.SameCycle u₁ u₂) :
    ∃ u : Fin d, z.SameCycle u₁ u ∧ x (y u) ≠ y u := by
  by_contra hall
  push Not at hall
  have hy_eq_zinv : ∀ u : Fin d, z.SameCycle u₁ u → y u = z⁻¹ u := by
    intro u hu
    have h1 : (x * y * z) (z⁻¹ u) = z⁻¹ u := by rw [hxyz]; rfl
    simp only [Perm.mul_apply, perm_apply_inv] at h1
    rw [hall u hu] at h1
    exact h1
  have hstab : ∀ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))),
      ∀ u : Fin d, z.SameCycle u₁ u → z.SameCycle u₁ (g u) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; intro u hu
        have hzu : z.SameCycle u₁ (z u) := hu.trans ⟨1, rfl⟩
        have hyzu : y (z u) = u := by rw [hy_eq_zinv (z u) hzu, perm_inv_apply]
        have h1 : x u = u := by
          have := hall (z u) hzu; rwa [hyzu] at this
        rwa [h1]
      · rw [hg]; intro u hu; rw [hy_eq_zinv u hu]; exact hu.trans ⟨-1, rfl⟩
      · rw [hg]; intro u hu; exact hu.trans ⟨1, rfl⟩
    | one => intro u hu; exact hu
    | mul a b _ _ ha hb => intro u hu; exact ha (b u) (hb u hu)
    | inv a _ ha =>
      intro u hu
      have hmaps : ∀ v ∈ orbSet z u₁, a v ∈ orbSet z u₁ :=
        fun v hv => mem_orbSet.mpr (ha v (mem_orbSet.mp hv))
      exact mem_orbSet.mp (finset_inv_mem_of_mapsTo (orbSet z u₁) a hmaps (mem_orbSet.mpr hu))
  rcases htr u₁ u₂ with ⟨g, hg, hgu⟩
  exact hnz (by rw [← hgu]; exact hstab g hg u₁ (SameCycle.refl z u₁))

/-- In a transitive triple `(x, y, z)` on `Fin d` with `3 ≤ d`, if `oL y u = 2` and `oL z u = 2`,
    then neither `u` nor `z u` is fixed by `x` (otherwise `{u, z u}` would be invariant). -/
private lemma x_ne_self_of_22_edge {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hd3 : 3 ≤ d)
    {u : Fin d} (hy2 : oL y u = 2) (hz2 : oL z u = 2) :
    x u ≠ u ∧ x (z u) ≠ z u := by
  have hzu_ne : z u ≠ u := fun h => by
    have := (oL_eq_one_iff z u).mpr h; omega
  have hzzu : z (z u) = u := apply_apply_of_oL_two hz2
  have hyyu : y (y u) = u := apply_apply_of_oL_two hy2
  have hinv_aux : y u ≠ z u := by
    intro hyz
    have hinv : ∀ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))),
        g u = u ∨ g u = z u := by
      have hset : ∀ g ∈ ({x, y, z} : Set (Perm (Fin d))),
          (g u = u ∨ g u = z u) ∧ (g (z u) = u ∨ g (z u) = z u) := by
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with hg | hg | hg
        · rw [hg]
          have hx1 : x (z u) = z u := by
            have h2 : (x * y * z) (z u) = z u := by rw [hxyz]; rfl
            simp only [Perm.mul_apply, hzzu, hyz] at h2
            exact h2
          have hx0 : x u = u := by
            have h1 : (x * y * z) u = u := by rw [hxyz]; rfl
            simp only [Perm.mul_apply, ← hyz, hyyu] at h1
            exact h1
          exact ⟨Or.inl hx0, Or.inr hx1⟩
        · rw [hg]; exact ⟨Or.inr hyz, Or.inl (by rw [← hyz, hyyu])⟩
        · rw [hg]; exact ⟨Or.inr rfl, Or.inl hzzu⟩
      let S : Set (Fin d) := {u, z u}
      have hstab : ∀ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))),
          g u ∈ S ∧ g (z u) ∈ S := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem g hg =>
          rcases hset g hg with ⟨h1, h2⟩
          exact ⟨by simpa [S] using h1, by simpa [S] using h2⟩
        | one => exact ⟨by simp [S], by simp [S]⟩
        | mul a b _ _ ha hb =>
          constructor
          · simp only [Perm.mul_apply]
            rcases hb.1 with hb1 | hb1 <;> rw [hb1]
            · exact ha.1
            · exact ha.2
          · simp only [Perm.mul_apply]
            rcases hb.2 with hb2 | hb2 <;> rw [hb2]
            · exact ha.1
            · exact ha.2
        | inv a _ ha =>
          have hsurj : ∀ t ∈ S, ∃ s ∈ S, a s = t := by
            by_cases h1 : a u = u
            · have h2 : a (z u) = z u := by
                rcases ha.2 with h2 | h2
                · exact absurd (a.injective (h2.trans h1.symm)) hzu_ne
                · exact h2
              intro t ht; rcases ht with ht | ht
              · rw [ht]; exact ⟨u, Or.inl rfl, h1⟩
              · rw [ht]; exact ⟨z u, Or.inr rfl, h2⟩
            · have h1' : a u = z u := (ha.1).resolve_left h1
              have h2 : a (z u) = u := by
                rcases ha.2 with h2 | h2
                · exact h2
                · exact absurd (a.injective (h2.trans h1'.symm)) hzu_ne
              intro t ht; rcases ht with ht | ht
              · rw [ht]; exact ⟨z u, Or.inr rfl, h2⟩
              · rw [ht]; exact ⟨u, Or.inl rfl, h1'⟩
          constructor
          · rcases hsurj u (Or.inl rfl) with ⟨s, hs, has⟩
            rw [← has, perm_inv_apply]; exact hs
          · rcases hsurj (z u) (Or.inr rfl) with ⟨s, hs, has⟩
            rw [← has, perm_inv_apply]; exact hs
      intro g hg
      exact (hstab g hg).1
    have hex : ∃ v : Fin d, v ≠ u ∧ v ≠ z u := by
      by_contra hall
      push Not at hall
      have hcard : Fintype.card (Fin d) ≤ ({u, z u} : Finset (Fin d)).card := by
        refine Finset.card_le_card ?_
        intro v _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : v = u
        · exact Or.inl h1
        · exact Or.inr (hall v h1)
      have hle2 : ({u, z u} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
      simp only [Fintype.card_fin] at hcard
      omega
    rcases hex with ⟨v, hvu, hvz⟩
    rcases htr u v with ⟨g, hg, hguv⟩
    rcases hinv g hg with h1 | h1 <;> rw [hguv] at h1
    · exact hvu h1
    · exact hvz h1
  constructor
  · intro hxu
    have h1 : (x * y * z) u = u := by rw [hxyz]; rfl
    simp only [Perm.mul_apply] at h1
    have hyzu : y (z u) = u := x.injective (h1.trans hxu.symm)
    have hyz : y u = z u := y.injective (by rw [hyyu, hyzu])
    exact hinv_aux hyz
  · intro hxzu
    have h1 : (x * y * z) (z u) = z u := by rw [hxyz]; rfl
    simp only [Perm.mul_apply, hzzu] at h1
    have hyz : y u = z u := x.injective (h1.trans hxzu.symm)
    exact hinv_aux hyz

/-- `lift_opA` on `u₁` (preserving `u₂`, incrementing `w₁` and `v₁` by `+1` and `d` by `+1`). -/
private lemma twoEdges_lift_opA_first {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hfd : b_rem.card + c_rem.card + 3 ≤ d)
    (ht : HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges (d + 1) ((w₁ + 1) ::ₘ w₂ ::ₘ b_rem) ((v₁ + 1) ::ₘ v₂ ::ₘ c_rem)
      (w₁ + 1) (v₁ + 1) w₂ v₂ := by
  rcases ht with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  obtain ⟨hxyz', htr', hfx', hfy', hfz', hy_ne, hy_eq, hz_ne, hz_eq⟩ :=
    lift_opA hxyz htr u₁
  have hcard : (w₁ ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  have hcard' : ((w₁ + 1) ::ₘ w₂ ::ₘ b_rem).card + ((v₁ + 1) ::ₘ v₂ ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  refine ⟨_, _, _, u₁.succ, u₂.succ, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard', hfx', hfx, hcard]
    have hrep : d + 1 - (b_rem.card + c_rem.card + 3) =
        (d - (b_rem.card + c_rem.card + 3)) + 1 := by omega
    rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
  · rw [hfy, hy1] at hfy'
    have hc : fullCycleType (swap u₁.succ 0 * ext0 y) + {w₁} =
        ((w₁ + 1) ::ₘ w₂ ::ₘ b_rem) + {w₁} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfz, hz1] at hfz'
    have hc : fullCycleType (ext0 z * swap u₁.succ 0) + {v₁} =
        ((v₁ + 1) ::ₘ v₂ ::ₘ c_rem) + {v₁} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [(hy_eq u₁ (SameCycle.refl y u₁)).1, hy1]
  · rw [(hz_eq u₁ (SameCycle.refl z u₁)).1, hz1]
  · rw [(hy_ne u₂ hny).1, hy2]
  · rw [(hz_ne u₂ hnz).1, hz2]
  · exact (hy_ne u₂ hny).2
  · exact (hz_ne u₂ hnz).2

/-- `lift_opW` on `u₁` when `d = f` (`fullCycleType x = {d - 1}`), adding `1` to `c_rem`
    and incrementing `w₁ - 1 ↦ w₁` and `d - 1 ↦ d`. -/
private lemma twoEdges_lift_opW_first {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw₁ : 2 ≤ w₁) (hdf : b_rem.card + c_rem.card + 4 = d)
    (ht : HasMultiTreeTwoEdges (d - 1) ((w₁ - 1) ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem)
      (w₁ - 1) v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ (1 ::ₘ c_rem)) w₁ v₁ w₂ v₂ := by
  rcases ht with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  have hcard_old : ((w₁ - 1) ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ c_rem).card - 1 = d - 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_old, Nat.sub_self, Multiset.replicate_zero] at hfx
  have hox : oL x (y u₁) = d - 1 := oL_eq_of_fullCycleType_singleton hfx (y u₁)
  obtain ⟨hxyz', htr', hfx', hfy', hfz', _, _, _, hy_ne, hy_eq, hz_eq⟩ :=
    lift_opW hxyz htr u₁
  apply hasMultiTreeTwoEdges_cast (show (d - 1) + 1 = d by omega)
  have hcard_new : (w₁ ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ (1 ::ₘ c_rem)).card - 1 =
      (d - 1) + 1 := by
    simp only [Multiset.card_cons]; omega
  refine ⟨_, _, _, u₁.succ, u₂.succ, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_new, Nat.sub_self, Multiset.replicate_zero]
    rw [hfx, hox] at hfx'
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  · rw [hfy, hy1, show w₁ - 1 + 1 = w₁ by omega] at hfy'
    have hc : fullCycleType (ext0 y * swap u₁.succ 0) + {w₁ - 1} =
        (w₁ ::ₘ w₂ ::ₘ b_rem) + {w₁ - 1} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfz', hfz]; simp only [← Multiset.singleton_add]; abel
  · rw [(hy_eq u₁ (SameCycle.refl y u₁)).1, hy1]; omega
  · rw [(hz_eq u₁).1, hz1]
  · rw [(hy_ne u₂ hny).1, hy2]
  · rw [(hz_eq u₂).1, hz2]
  · exact (hy_ne u₂ hny).2
  · intro hsc; exact hnz (((hz_eq u₁).2 u₂).mp hsc)

/-- Boundary-leaf wrapper (`w₁ = 1`): peels `(1, v₁)` via `lift_opB` from `HasMultiTreeEdgeAt`
    on `(w₂, v₂)` with `(v₁ - 1) ::ₘ c_rem`. -/
private lemma twoEdges_of_w1_eq_one {d v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv₁ : 2 ≤ v₁) (_hw₂ : 1 ≤ w₂) (_hv₂ : 1 ≤ v₂)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d)
    (ht : HasMultiTreeEdgeAt (d - 1) (w₂ ::ₘ b_rem) (v₂ ::ₘ (v₁ - 1) ::ₘ c_rem) w₂ v₂) :
    HasMultiTreeTwoEdges d (1 ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) 1 v₁ w₂ v₂ := by
  rcases ht with ⟨x, y, z, u₂, hxyz, htr, hfx, hfy, hfz, hy2, hz2⟩
  obtain ⟨u₁, hnz_u2, hzu₁⟩ :=
    exists_other_elem_of_fullCycleType z u₂ (k := v₁ - 1) (rest := c_rem) (by rw [hz2]; exact hfz)
  have hnz : ¬ z.SameCycle u₁ u₂ := fun h => hnz_u2 h.symm
  rcases exists_nonfixed_on_z_cycle hxyz htr hnz with ⟨u, hsc_u, hxyu⟩
  have hzu : oL z u = v₁ - 1 := by rw [← oL_of_sameCycle hsc_u, hzu₁]
  have hnz' : ¬ z.SameCycle u u₂ := fun h => hnz (hsc_u.trans h)
  have hf_old : (w₂ ::ₘ b_rem).card + (v₂ ::ₘ (v₁ - 1) ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 2 := by
    simp only [Multiset.card_cons]; omega
  have hox : oL x (y u) = b_rem.card + c_rem.card + 2 := by
    rw [hf_old] at hfx
    exact oL_eq_f_of_multiTree hfx hxyu
  obtain ⟨hxyz', htr', hfx', hfy', hfz', hy0, hz0, hsc0, hz_ne, _, hy_eq⟩ :=
    lift_opB hxyz htr u
  apply hasMultiTreeTwoEdges_cast (show (d - 1) + 1 = d by omega)
  have hcard' : (1 ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  refine ⟨_, _, _, (0 : Fin ((d - 1) + 1)), u₂.succ, hxyz', htr', ?_, ?_, ?_, hy0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_old] at hfx
    rw [hcard']
    rw [hfx, hox] at hfx'
    have hrep : (d - 1) + 1 - (b_rem.card + c_rem.card + 3) =
        d - 1 - (b_rem.card + c_rem.card + 2) := by omega
    rw [hrep]
    have hc : fullCycleType (ext0 x * swap (y u).succ 0) + {b_rem.card + c_rem.card + 2} =
        ((b_rem.card + c_rem.card + 3) ::ₘ
          Multiset.replicate (d - 1 - (b_rem.card + c_rem.card + 2)) 1) +
        {b_rem.card + c_rem.card + 2} := by
      rw [hfx']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfy', hfy]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hzu, show v₁ - 1 + 1 = v₁ by omega] at hfz'
    have hc : fullCycleType (swap u.succ 0 * ext0 z) + {v₁ - 1} =
        (v₁ ::ₘ v₂ ::ₘ c_rem) + {v₁ - 1} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hz0, hzu]; omega
  · rw [(hy_eq u₂).1, hy2]
  · rw [(hz_ne u₂ hnz').1, hz2]
  · exact fun hsc => ext0_not_sameCycle_zero y u₂ hsc.symm
  · intro hsc; exact (hz_ne u₂ hnz').2 (hsc0.trans hsc)

/-- Symmetric boundary-leaf wrapper (`v₁ = 1`). -/
private lemma twoEdges_of_v1_eq_one {d w₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw₁ : 2 ≤ w₁) (hw₂ : 1 ≤ w₂) (hv₂ : 1 ≤ v₂)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d)
    (ht : HasMultiTreeEdgeAt (d - 1) (w₂ ::ₘ (w₁ - 1) ::ₘ b_rem) (v₂ ::ₘ c_rem) w₂ v₂) :
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (1 ::ₘ v₂ ::ₘ c_rem) w₁ 1 w₂ v₂ :=
  hasMultiTreeTwoEdges_symm (twoEdges_of_w1_eq_one hw₁ hv₂ hw₂ (by omega) (edgeAt_symm ht))

/-- Singleton-white genus-0 star with two black cycles `{v₁, v₂}`. -/
private lemma edgeAt_star_B {d v₁ v₂ : ℕ} (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) (hs : v₁ + v₂ = d) :
    HasMultiTreeEdgeAt d {d} {v₁, v₂} d v₁ := by
  have hr : HasR1 d 2 {d} {v₁, v₂} :=
    hasR1_star_left 0 (by omega) (by omega) (by simp)
      (fun y hy => by
        simp at hy
        rcases hy with rfl | rfl <;> omega)
      (by simp; omega) (by simp)
  rcases hasR1Edge_of_star_left (v := v₁) (cr := {v₂}) hr with
    ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  refine ⟨x, y, z, u, hxyz, htr, ?_, hfy, hfz, hyu, hzu⟩
  simpa using hfx

/-- Exact `f = 3` base (`b_rem = 0, c_rem = 0`, `w₁ + w₂ = v₁ + v₂ = d ≥ 3`, `w₁ ≠ v₁`):
    built by strong induction on `d` (peeling `lift_opA` whenever all four parts are `≥ 2`,
    and closing the 1-endpoint base via `twoEdges_of_w1_eq_one` + `edgeAt_star_B`). -/
private lemma twoEdges_f3 :
    ∀ (d : ℕ) {w₁ v₁ w₂ v₂ : ℕ},
    1 ≤ w₁ → 1 ≤ v₁ → 1 ≤ w₂ → 1 ≤ v₂ →
    3 ≤ w₁ + v₁ → 3 ≤ w₂ + v₂ →
    w₁ + w₂ = d → v₁ + v₂ = d → w₁ ≠ v₁ →
    HasMultiTreeTwoEdges d {w₁, w₂} {v₁, v₂} w₁ v₁ w₂ v₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w₁ v₁ w₂ v₂ hw1 hv1 hw2 hv2 hwv1 hwv2 hbs hcs hne
    by_cases hw1_1 : w₁ = 1
    · subst hw1_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₂} {v₂, v₁ - 1} w₂ v₂ := by
        rw [show w₂ = d - 1 by omega]
        exact edgeAt_star_B hv2 (by omega) (by omega)
      exact twoEdges_of_w1_eq_one (by omega) hw2 hv2 (by simp; omega) hsub
    by_cases hv1_1 : v₁ = 1
    · subst hv1_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₂, w₁ - 1} {v₂} w₂ v₂ := by
        rw [show v₂ = d - 1 by omega]
        exact edgeAt_symm (edgeAt_star_B hw2 (by omega) (by omega))
      exact twoEdges_of_v1_eq_one (by omega) hw2 hv2 (by simp; omega) hsub
    by_cases hw2_1 : w₂ = 1
    · subst hw2_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₁} {v₁, v₂ - 1} w₁ v₁ := by
        rw [show w₁ = d - 1 by omega]
        exact edgeAt_star_B hv1 (by omega) (by omega)
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_w1_eq_one (by omega) hw1 hv1 (by simp; omega) hsub)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap v₂ v₁] at hres
    by_cases hv2_1 : v₂ = 1
    · subst hv2_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₁, w₂ - 1} {v₁} w₁ v₁ := by
        rw [show v₁ = d - 1 by omega]
        exact edgeAt_symm (edgeAt_star_B hw1 (by omega) (by omega))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_v1_eq_one (by omega) hw1 hv1 (by simp; omega) hsub)
      rwa [Multiset.cons_swap w₂ w₁, Multiset.cons_swap 1 v₁] at hres
    have hsub := ih (d - 1) (by omega) (w₁ := w₁ - 1) (v₁ := v₁ - 1) (w₂ := w₂) (v₂ := v₂)
      (by omega) (by omega) hw2 hv2 (by omega) hwv2 (by omega) (by omega) (by omega)
    have hlift := twoEdges_lift_opA_first (b_rem := 0) (c_rem := 0) (by simp; omega) hsub
    have hres := hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by omega) hlift
    simpa [show w₁ - 1 + 1 = w₁ by omega, show v₁ - 1 + 1 = v₁ by omega] using hres

/-- Case 2 helper for `universal_multiTree_twoEdges`: `(w₁, v₁, w₂, v₂) = (2, 2, 2, 2)` via
    `subdiv_z2_add_y2` applied to `universal_multiTree_edgeAt (d - 2) (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2`. -/
private lemma twoEdges_2222 {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbs : 2 + 2 + b_rem.sum = d) (hcs : 2 + 2 + c_rem.sum = d)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeTwoEdges d (2 ::ₘ 2 ::ₘ b_rem) (2 ::ₘ 2 ::ₘ c_rem) 2 2 2 2 := by
  have hd_ge5 : 5 ≤ d := by
    rcases h1 with h1b | h1c
    · have := Multiset.le_sum_of_mem h1b; omega
    · have := Multiset.le_sum_of_mem h1c; omega
  have hf_sub : 3 ≤ b_rem.card + c_rem.card + 1 := by
    rcases h1 with h1b | h1c
    · have hc1 : 1 ≤ b_rem.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1b)
      have hc2 : 1 ≤ c_rem.card := by
        by_contra h0
        have hc0 : c_rem = 0 := Multiset.card_eq_zero.mp (by omega)
        subst hc0; simp at hcs
        have := Multiset.le_sum_of_mem h1b; omega
      omega
    · have hc1 : 1 ≤ c_rem.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1c)
      have hc2 : 1 ≤ b_rem.card := by
        by_contra h0
        have hb0 : b_rem = 0 := Multiset.card_eq_zero.mp (by omega)
        subst hb0; simp at hbs
        have := Multiset.le_sum_of_mem h1c; omega
      omega
  have hcard' : (2 ::ₘ 2 ::ₘ b_rem).card + (2 ::ₘ 2 ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  have hrep : (d - 2) + 2 - (b_rem.card + c_rem.card + 3) =
      d - 2 - (b_rem.card + c_rem.card + 1) := by omega
  have hsub : HasMultiTreeEdgeAt (d - 2) (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 :=
    universal_multiTree_edgeAt (d - 2) hf_sub (by omega) (by omega) (by omega)
      hbr_pos hcr_pos (by omega) (by omega) (by omega) h1
  rcases hsub with ⟨x, y, z, a, hxyz, htr, hfx, hfy, hfz, hya, hza⟩
  set b := z a
  have hab : a ≠ b := fun h => by
    have := (oL_eq_one_iff z a).mpr h.symm; omega
  have hzb : z b = a := apply_apply_of_oL_two hza
  have ⟨hxa, hxb⟩ := x_ne_self_of_22_edge hxyz htr (by omega) hya hza
  have hf_old : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hf_old] at hfx
  have hoxa : oL x a = b_rem.card + c_rem.card + 1 := oL_eq_f_of_multiTree hfx hxa
  have hsc_ab : x.SameCycle a b := by
    by_contra hns
    exact hxb (x_fix_of_not_sameCycle_r1 (by omega) hfx hoxa b hns)
  obtain ⟨hxyz', htr', hfy', hfz', hyp0, hzp0, hy_old, _, hfx_same, _⟩ :=
    subdiv_z2_add_y2 hxyz htr hab rfl hzb
  apply hasMultiTreeTwoEdges_cast (show (d - 2) + 2 = d by omega)
  let p0 : Fin ((d - 2) + 2) := 0
  let p1 : Fin ((d - 2) + 2) := (0 : Fin ((d - 2) + 1)).succ
  let a' : Fin ((d - 2) + 2) := a.succ.succ
  let b' : Fin ((d - 2) + 2) := b.succ.succ
  let x' := swap b' p0 * swap a' p1 * ext0 (ext0 x)
  let y' := ext0 (ext0 y) * swap p0 p1
  let z' := (swap b' p0 * ext0 (ext0 z) * swap b' p0) * swap b' p1
  have hp01 : p0 ≠ p1 := (Fin.succ_ne_zero _).symm
  have ha'0 : a' ≠ p0 := Fin.succ_ne_zero _
  have hb'0 : b' ≠ p0 := Fin.succ_ne_zero _
  have ha'1 : a' ≠ p1 := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
  have hb'1 : b' ≠ p1 := fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h)
  have ha'b' : a' ≠ b' := fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hyp0_val : y' p0 = p1 := by
    simp only [y', Perm.mul_apply, swap_apply_left, p1, ext0_succ, ext0_zero]
  have hyp1_val : y' p1 = p0 := by
    simp only [y', Perm.mul_apply, swap_apply_right, p0, ext0_zero]
  have hyp1 : oL y' p1 = 2 := by
    rw [← oL_of_sameCycle ⟨1, by simpa using hyp0_val⟩, hyp0]
  have hya' : oL y' a' = 2 := by rw [hy_old a, hya]
  have hny : ¬ y'.SameCycle p1 a' := by
    intro hsc
    rcases sameCycle_eq_or_apply_of_oL_two hyp1 hsc with h | h
    · exact ha'1 h
    · rw [hyp1_val] at h; exact ha'0 h
  have hz_p0 : z' p0 = a' := by
    simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right]
    have : ext0 (ext0 z) b' = a' := by simp only [b', a', ext0_succ, hzb]
    rw [this, swap_apply_of_ne_of_ne ha'b' ha'0]
  have hz_p1 : z' p1 = b' := by
    simp only [z', Perm.mul_apply, swap_apply_right, swap_apply_left]
    have : ext0 (ext0 z) p0 = p0 := by simp only [p0, ext0_zero]
    rw [this, swap_apply_right]
  have hz_b' : z' b' = p1 := by
    simp only [z', Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
    have : ext0 (ext0 z) p1 = p1 := by simp only [p1, ext0_succ, ext0_zero]
    rw [this, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
  have hza' : oL z' a' = 2 := by
    rw [← oL_of_sameCycle ⟨1, by simpa using hz_p0⟩, hzp0]
  have hzp1 : oL z' p1 = 2 :=
    oL_eq_two_of_involution (by rw [hz_p1]; exact hb'1) (by rw [hz_p1, hz_b'])
  have hnz : ¬ z'.SameCycle p1 a' := by
    intro hsc
    rcases sameCycle_eq_or_apply_of_oL_two hzp1 hsc with h | h
    · exact ha'1 h
    · rw [hz_p1] at h; exact ha'b' h
  refine ⟨x', y', z', p1, a', hxyz', htr', ?_, ?_, ?_, hyp1, hzp1, hya', hza', hny, hnz⟩
  · rw [hcard', hrep]
    have hfx_s := hfx_same hsc_ab
    rw [hoxa, hfx] at hfx_s
    have hc : fullCycleType x' + {b_rem.card + c_rem.card + 1} =
        ((b_rem.card + c_rem.card + 3) ::ₘ
          Multiset.replicate (d - 2 - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card + 1} := by
      rw [hfx_s]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfy', hfy]
  · rw [hfz', hfz]

/-- Boundary helper for `universal_multiTree_twoEdges`: `w₁ = 1`. -/
private lemma twoEdges_step_w1_one {d v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv₁ : 2 ≤ v₁) (hw₂ : 1 ≤ w₂) (hv₂ : 1 ≤ v₂) (hwv2 : 3 ≤ w₂ + v₂)
    (hbrp : ∀ x ∈ b_rem, 0 < x) (hcrp : ∀ y ∈ c_rem, 0 < y)
    (hbs : 1 + w₂ + b_rem.sum = d) (hcs : v₁ + v₂ + c_rem.sum = d)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeTwoEdges d (1 ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) 1 v₁ w₂ v₂ := by
  have hcard_pos : 1 ≤ b_rem.card + c_rem.card := by
    rcases h1 with h1b | h1c
    · have := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1b); omega
    · have := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1c); omega
  have hsub : HasMultiTreeEdgeAt (d - 1) (w₂ ::ₘ b_rem) (v₂ ::ₘ (v₁ - 1) ::ₘ c_rem) w₂ v₂ :=
    universal_multiTree_edgeAt (d - 1) (by simp; omega) hw₂ hv₂ hwv2
      hbrp (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (hcrp y))
      (by omega) (by simp; omega) (by simp; omega)
      (h1.elim Or.inl (fun h => Or.inr (Multiset.mem_cons_of_mem h)))
  exact twoEdges_of_w1_eq_one hv₁ hw₂ hv₂ hfd hsub

/-- Subcase 3b helper for `universal_multiTree_twoEdges`: `d = f`, all four endpoints `≥ 2`,
    and not all four equal to `2`. -/
private lemma twoEdges_step_df {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw1_2 : 2 ≤ w₁) (hv1_2 : 2 ≤ v₁) (hw2_2 : 2 ≤ w₂) (hv2_2 : 2 ≤ v₂)
    (hnot2222 : ¬ (w₁ = 2 ∧ v₁ = 2 ∧ w₂ = 2 ∧ v₂ = 2))
    (hbrp : ∀ x ∈ b_rem, 0 < x) (hcrp : ∀ y ∈ c_rem, 0 < y)
    (hbs : w₁ + w₂ + b_rem.sum = d) (hcs : v₁ + v₂ + c_rem.sum = d)
    (hdf : d = b_rem.card + c_rem.card + 3) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (ih : ∀ {w₁' v₁' w₂' v₂' : ℕ} {b' c' : Multiset ℕ},
      1 ≤ w₁' → 1 ≤ v₁' → 1 ≤ w₂' → 1 ≤ v₂' →
      3 ≤ w₁' + v₁' → 3 ≤ w₂' + v₂' →
      (∀ x ∈ b', 0 < x) → (∀ y ∈ c', 0 < y) →
      w₁' + w₂' + b'.sum = d - 1 → v₁' + v₂' + c'.sum = d - 1 →
      b'.card + c'.card + 3 ≤ d - 1 → (1 ∈ b' ∨ 1 ∈ c') →
      HasMultiTreeTwoEdges (d - 1) (w₁' ::ₘ w₂' ::ₘ b') (v₁' ::ₘ v₂' ::ₘ c') w₁' v₁' w₂' v₂') :
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂ := by
  have h9 : 9 ≤ w₁ + v₁ + w₂ + v₂ := by
    by_contra hlt
    exact hnot2222 ⟨by omega, by omega, by omega, by omega⟩
  have hcnt1_ge : 2 ≤ b_rem.count 1 + c_rem.count 1 := by
    have hb_ge := multiset_sum_add_count1_ge_two_card b_rem hbrp
    have hc_ge := multiset_sum_add_count1_ge_two_card c_rem hcrp
    omega
  by_cases hc1 : 1 ∈ c_rem
  · let c_rem' := c_rem.erase 1
    have hc_eq : 1 ::ₘ c_rem' = c_rem := Multiset.cons_erase hc1
    have hc_card : c_rem'.card + 1 = c_rem.card := by
      have := congrArg Multiset.card hc_eq; simp at this; omega
    have hc_sum : c_rem'.sum + 1 = c_rem.sum := by
      have := congrArg Multiset.sum hc_eq; simp at this; omega
    have hc_pos' : ∀ y ∈ c_rem', 0 < y := fun y hy => hcrp y (Multiset.mem_of_mem_erase hy)
    have h1' : 1 ∈ b_rem ∨ 1 ∈ c_rem' := by
      have hcnt : c_rem'.count 1 = c_rem.count 1 - 1 := by simp [c_rem']
      by_cases hcb : 0 < b_rem.count 1
      · exact Or.inl (Multiset.count_pos.mp hcb)
      · exact Or.inr (Multiset.count_pos.mp (by omega))
    have hsub := ih (w₁' := w₁ - 1) (v₁' := v₁) (w₂' := w₂) (v₂' := v₂)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hbrp hc_pos'
      (by omega) (by omega) (by omega) h1'
    have hlift := twoEdges_lift_opW_first hw1_2 (by omega) hsub
    rwa [hc_eq] at hlift
  · have hb1 : 1 ∈ b_rem := h1.resolve_right hc1
    have hcc0 : c_rem.count 1 = 0 := Multiset.count_eq_zero.mpr hc1
    let b_rem' := b_rem.erase 1
    have hb_eq : 1 ::ₘ b_rem' = b_rem := Multiset.cons_erase hb1
    have hb_card : b_rem'.card + 1 = b_rem.card := by
      have := congrArg Multiset.card hb_eq; simp at this; omega
    have hb_sum : b_rem'.sum + 1 = b_rem.sum := by
      have := congrArg Multiset.sum hb_eq; simp at this; omega
    have hb_pos' : ∀ x ∈ b_rem', 0 < x := fun x hx => hbrp x (Multiset.mem_of_mem_erase hx)
    have h1' : 1 ∈ c_rem ∨ 1 ∈ b_rem' := by
      have hcnt : b_rem'.count 1 = b_rem.count 1 - 1 := by simp [b_rem']
      exact Or.inr (Multiset.count_pos.mp (by omega))
    have hsub := ih (w₁' := v₁ - 1) (v₁' := w₁) (w₂' := v₂) (v₂' := w₂)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcrp hb_pos'
      (by omega) (by omega) (by omega) h1'
    have hlift := twoEdges_lift_opW_first hv1_2 (by omega) hsub
    rw [hb_eq] at hlift
    exact hasMultiTreeTwoEdges_symm hlift

/-- Universal Multi-Tree Two-Edges Theorem: every genus-0 multi-tree profile
    `(w₁ :: w₂ :: b_rem, v₁ :: v₂ :: c_rem)` with `w₁, v₁, w₂, v₂ ≥ 1`, `w₁ + v₁ ≥ 3`,
    `w₂ + v₂ ≥ 3`, `f = |b_rem| + |c_rem| + 3 ≤ d`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization with TWO disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
private lemma universal_multiTree_twoEdges :
    ∀ (d : ℕ) {w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ},
    1 ≤ w₁ → 1 ≤ v₁ → 1 ≤ w₂ → 1 ≤ v₂ →
    3 ≤ w₁ + v₁ → 3 ≤ w₂ + v₂ →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w₁ + w₂ + b_rem.sum = d → v₁ + v₂ + c_rem.sum = d →
    b_rem.card + c_rem.card + 3 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w₁ v₁ w₂ v₂ b_rem c_rem hw1 hv1 hw2 hv2 hwv1 hwv2 hbrp hcrp hbs hcs hfd h1
    by_cases hw1_1 : w₁ = 1
    · subst hw1_1
      exact twoEdges_step_w1_one (by omega) hw2 hv2 hwv2 hbrp hcrp hbs hcs hfd h1
    by_cases hv1_1 : v₁ = 1
    · subst hv1_1
      exact hasMultiTreeTwoEdges_symm (twoEdges_step_w1_one (v₁ := w₁) (by omega) hv2 hw2 (by omega)
        hcrp hbrp hcs hbs (by omega) h1.symm)
    by_cases hw2_1 : w₂ = 1
    · subst hw2_1
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_step_w1_one (v₁ := v₂) (by omega) hw1 hv1 hwv1 hbrp hcrp (by omega) (by omega)
          hfd h1)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap v₂ v₁] at hres
    by_cases hv2_1 : v₂ = 1
    · subst hv2_1
      have hres := hasMultiTreeTwoEdges_swap_edges (hasMultiTreeTwoEdges_symm
        (twoEdges_step_w1_one (d := d) (v₁ := w₂) (by omega) hv1 hw1 (by omega) hcrp hbrp
          (by omega) (by omega) (by omega) h1.symm))
      rwa [Multiset.cons_swap w₂ w₁, Multiset.cons_swap 1 v₁] at hres
    by_cases h2222 : w₁ = 2 ∧ v₁ = 2 ∧ w₂ = 2 ∧ v₂ = 2
    · rcases h2222 with ⟨rfl, rfl, rfl, rfl⟩
      exact twoEdges_2222 hbrp hcrp hbs hcs hfd h1
    by_cases hgt : b_rem.card + c_rem.card + 3 < d
    · by_cases hsum1 : 5 ≤ w₁ + v₁
      · have hsub := ih (d - 1) (by omega) (w₁ := w₁ - 1) (v₁ := v₁ - 1) (w₂ := w₂) (v₂ := v₂)
          (by omega) (by omega) hw2 hv2 (by omega) hwv2 hbrp hcrp
          (by omega) (by omega) (by omega) h1
        have hlift := twoEdges_lift_opA_first (by omega) hsub
        have hres := hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by omega) hlift
        simpa [show w₁ - 1 + 1 = w₁ by omega, show v₁ - 1 + 1 = v₁ by omega] using hres
      · have hsub := ih (d - 1) (by omega) (w₁ := w₂ - 1) (v₁ := v₂ - 1) (w₂ := w₁) (v₂ := v₁)
          (by omega) (by omega) hw1 hv1 (by omega) hwv1 hbrp hcrp
          (by omega) (by omega) (by omega) h1
        have hlift := twoEdges_lift_opA_first (by omega) hsub
        have hres := hasMultiTreeTwoEdges_swap_edges
          (hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by omega) hlift)
        rw [Multiset.cons_swap (w₂ - 1 + 1) w₁, Multiset.cons_swap (v₂ - 1 + 1) v₁] at hres
        simpa [show w₂ - 1 + 1 = w₂ by omega, show v₂ - 1 + 1 = v₂ by omega] using hres
    · exact twoEdges_step_df (by omega) (by omega) (by omega) (by omega) h2222
        hbrp hcrp hbs hcs (by omega) h1 (ih (d - 1) (by omega))

-- ============================================================================
-- Composable 2-Edge & 3-Edge Gluing (Chain2Hub, Triangle3Tree, 2Cycle+Tail)
-- ============================================================================

/-- Glue a `HasEdgeAt` map `M₁` onto the FIRST edge of a `HasTwoEdges` map `M₂`,
    preserving `M₂`'s SECOND disjoint edge as the new `HasEdgeAt` marked edge. -/
private lemma glue_edgeAt_twoEdges_at {d₁ d₂ w₁ w₂ v₁ v₂ w₃ v₃ : ℕ}
    {a₁ a₂ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasTwoEdges d₂ a₂ (w₂ ::ₘ w₃ ::ₘ b₂') (v₂ ::ₘ v₃ ::ₘ c₂') w₂ v₂ w₃ v₃) :
    HasEdgeAt (d₁ + d₂) (a₁ + a₂)
      (w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂')) (v₃ ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂')) w₃ v₃ := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, u₃, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂, hyu₃, hzu₃, hny₂, hnz₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let e₃ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₃ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' = a₁ + a₂ := by
    rw [show x' = permSum x₁ x₂ from rfl, permSum_fullCycleType, hfx₁, hfx₂]
  have hny : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hnz : ¬ (permSum z₁ z₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  have hfy' : fullCycleType y' = w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hmerge
    have hcancel : fullCycleType y' + {w₁, w₂} =
        (w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂')) + {w₁, w₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = v₃ ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) hnz
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁, hzu₂] at hmerge
    have hcancel : fullCycleType z' + {v₁, v₂} =
        (v₃ ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂')) + {v₁, v₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hy_e3 : oL y' e₃ = w₃ := by
    have hne1 : ¬ (permSum y₁ y₂).SameCycle e₁ e₃ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₃
    have hne2 : ¬ (permSum y₁ y₂).SameCycle e₂ e₃ :=
      fun h => hny₂ ((permSum_sameCycle_inr y₁ y₂ u₂ u₃).mp h)
    rw [show y' = permSum y₁ y₂ * swap e₁ e₂ from rfl,
      oL_mul_swap_other (permSum y₁ y₂) hne1 hne2, permSum_oL_inr, hyu₃]
  have hz_e3 : oL z' e₃ = v₃ := by
    have hne1 : ¬ (permSum z₁ z₂).SameCycle e₁ e₃ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₃
    have hne2 : ¬ (permSum z₁ z₂).SameCycle e₂ e₃ :=
      fun h => hnz₂ ((permSum_sameCycle_inr z₁ z₂ u₂ u₃).mp h)
    rw [show z' = swap e₁ e₂ * permSum z₁ z₂ from rfl,
      oL_swap_mul_other (permSum z₁ z₂) hne1 hne2, permSum_oL_inr, hzu₃]
  exact ⟨x', y', z', e₃, hxyz', htr', hfx', hfy', hfz', hy_e3, hz_e3⟩

/-- Glue two `HasTwoEdges` maps by merging the SECOND marked edge `(w₁', v₁')` of `M₁`
    with the FIRST marked edge `(w₂, v₂)` of `M₂`, preserving `M₁`'s first edge `(w₁, v₁)`
    and `M₂`'s second edge `(w₂', v₂')` as disjoint marked edges. -/
private lemma glue_twoEdges_twoEdges_at {d₁ d₂ w₁ v₁ w₁' v₁' w₂ v₂ w₂' v₂' : ℕ}
    {a₁ a₂ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasTwoEdges d₁ a₁ (w₁ ::ₘ w₁' ::ₘ b₁') (v₁ ::ₘ v₁' ::ₘ c₁') w₁ v₁ w₁' v₁')
    (ht₂ : HasTwoEdges d₂ a₂ (w₂ ::ₘ w₂' ::ₘ b₂') (v₂ ::ₘ v₂' ::ₘ c₂') w₂ v₂ w₂' v₂') :
    HasTwoEdges (d₁ + d₂) (a₁ + a₂)
      (w₁ ::ₘ w₂' ::ₘ (w₁' + w₂) ::ₘ (b₁' + b₂'))
      (v₁ ::ₘ v₂' ::ₘ (v₁' + v₂) ::ₘ (c₁' + c₂'))
      w₁ v₁ w₂' v₂' := by
  rcases ht₁ with
    ⟨x₁, y₁, z₁, u₁, u₁', hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁, hyu₁', hzu₁', hny₁, hnz₁⟩
  rcases ht₂ with
    ⟨x₂, y₂, z₂, u₂, u₂', hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂, hyu₂', hzu₂', hny₂, hnz₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₁' : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁' : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let e₂' : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂' : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁' e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁' u₂
  have hfx' : fullCycleType x' = a₁ + a₂ := by
    rw [show x' = permSum x₁ x₂ from rfl, permSum_fullCycleType, hfx₁, hfx₂]
  have hny : ¬ (permSum y₁ y₂).SameCycle e₁' e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁' u₂
  have hnz : ¬ (permSum z₁ z₂).SameCycle e₁' e₂ := permSum_not_sameCycle_lr z₁ z₂ u₁' u₂
  have hfy' : fullCycleType y' = w₁ ::ₘ w₂' ::ₘ (w₁' + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁', hyu₂] at hmerge
    have hcancel : fullCycleType y' + {w₁', w₂} =
        (w₁ ::ₘ w₂' ::ₘ (w₁' + w₂) ::ₘ (b₁' + b₂')) + {w₁', w₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = v₁ ::ₘ v₂' ::ₘ (v₁' + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) hnz
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁', hzu₂] at hmerge
    have hcancel : fullCycleType z' + {v₁', v₂} =
        (v₁ ::ₘ v₂' ::ₘ (v₁' + v₂) ::ₘ (c₁' + c₂')) + {v₁', v₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hye1'1 : ¬ (permSum y₁ y₂).SameCycle e₁' e₁ :=
    fun h => hny₁ ((permSum_sameCycle_inl y₁ y₂ u₁' u₁).mp h).symm
  have hye21 : ¬ (permSum y₁ y₂).SameCycle e₂ e₁ :=
    fun h => permSum_not_sameCycle_lr y₁ y₂ u₁ u₂ h.symm
  have hye1'2' : ¬ (permSum y₁ y₂).SameCycle e₁' e₂' := permSum_not_sameCycle_lr y₁ y₂ u₁' u₂'
  have hye22' : ¬ (permSum y₁ y₂).SameCycle e₂ e₂' :=
    fun h => hny₂ ((permSum_sameCycle_inr y₁ y₂ u₂ u₂').mp h)
  have hze1'1 : ¬ (permSum z₁ z₂).SameCycle e₁' e₁ :=
    fun h => hnz₁ ((permSum_sameCycle_inl z₁ z₂ u₁' u₁).mp h).symm
  have hze21 : ¬ (permSum z₁ z₂).SameCycle e₂ e₁ :=
    fun h => permSum_not_sameCycle_lr z₁ z₂ u₁ u₂ h.symm
  have hze1'2' : ¬ (permSum z₁ z₂).SameCycle e₁' e₂' := permSum_not_sameCycle_lr z₁ z₂ u₁' u₂'
  have hze22' : ¬ (permSum z₁ z₂).SameCycle e₂ e₂' :=
    fun h => hnz₂ ((permSum_sameCycle_inr z₁ z₂ u₂ u₂').mp h)
  refine ⟨x', y', z', e₁, e₂', hxyz', htr', hfx', hfy', hfz', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show y' = permSum y₁ y₂ * swap e₁' e₂ from rfl,
      oL_mul_swap_other (permSum y₁ y₂) hye1'1 hye21, permSum_oL_inl, hyu₁]
  · rw [show z' = swap e₁' e₂ * permSum z₁ z₂ from rfl,
      oL_swap_mul_other (permSum z₁ z₂) hze1'1 hze21, permSum_oL_inl, hzu₁]
  · rw [show y' = permSum y₁ y₂ * swap e₁' e₂ from rfl,
      oL_mul_swap_other (permSum y₁ y₂) hye1'2' hye22', permSum_oL_inr, hyu₂']
  · rw [show z' = swap e₁' e₂ * permSum z₁ z₂ from rfl,
      oL_swap_mul_other (permSum z₁ z₂) hze1'2' hze22', permSum_oL_inr, hzu₂']
  · intro hsc
    have := (sameCycle_mul_swap_other (permSum y₁ y₂) hye1'1 hye21).mp hsc
    exact permSum_not_sameCycle_lr y₁ y₂ u₁ u₂' this
  · intro hsc
    have := (sameCycle_swap_mul_other (permSum z₁ z₂) hze1'1 hze21).mp hsc
    exact permSum_not_sameCycle_lr z₁ z₂ u₁ u₂' this

/-- Close a `HasTwoEdges` map into a genus-(h+1) realizable triple by merging its TWO
    disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)` with a single swap via `raise_genus_merge_yz`. -/
private lemma close_twoEdges_self_loop {d w₁ v₁ w₂ v₂ : ℕ} {a b' c' : Multiset ℕ}
    (ht : HasTwoEdges d a (w₁ ::ₘ w₂ ::ₘ b') (v₁ ::ₘ v₂ ::ₘ c') w₁ v₁ w₂ v₂) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧
      fullCycleType y = (w₁ + w₂) ::ₘ b' ∧
      fullCycleType z = (v₁ + v₂) ::ₘ c' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  obtain ⟨hxyz', htr', hfy', hfz'⟩ := raise_genus_merge_yz hxyz htr hny hnz
  rw [hfy, hy1, hy2] at hfy'
  rw [hfz, hz1, hz2] at hfz'
  have hfy'' : fullCycleType (y * swap u₁ u₂) = (w₁ + w₂) ::ₘ b' := by
    have hc : fullCycleType (y * swap u₁ u₂) + {w₁, w₂} = ((w₁ + w₂) ::ₘ b') + {w₁, w₂} := by
      rw [hfy', multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz'' : fullCycleType (swap u₁ u₂ * z) = (v₁ + v₂) ::ₘ c' := by
    have hc : fullCycleType (swap u₁ u₂ * z) + {v₁, v₂} = ((v₁ + v₂) ::ₘ c') + {v₁, v₂} := by
      rw [hfz', multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  exact ⟨x, y * swap u₁ u₂, swap u₁ u₂ * z, hfx, hfy'', hfz'', hxyz', htr'⟩

-- ============================================================================
-- HasYEqZ Direct-Sum Monoid (Pure Multiset Addition of Genus-1 Maps!)
-- ============================================================================

/-- `Chain2Hub` gluing: glues `HasR1Edge` + `HasMultiTreeTwoEdges` + `HasMultiTreeEdgeAt`
    in a 2-hub chain into a realizable triple on `Fin (d₀ + d₁ + d₂)`. -/
private lemma chain2hub_glue {d₀ d₁ d₂ f₀ f₁ f₂ s w₀ v₀ w₁ v₁ w₁' v₁' w₂ v₂ : ℕ}
    {B₀' B₁' B₂' C₀' C₁' C₂' : Multiset ℕ}
    (hf₁ : B₁'.card + C₁'.card + 3 = f₁)
    (hf₂ : B₂'.card + C₂'.card + 1 = f₂)
    (hs : (d₀ - f₀) + (d₁ - f₁) + (d₂ - f₂) = s)
    (ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ B₀') (v₀ ::ₘ C₀') w₀ v₀)
    (ht₁ : HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₁' ::ₘ B₁') (v₁ ::ₘ v₁' ::ₘ C₁') w₁ v₁ w₁' v₁')
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₀ + d₁ + d₂)),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (w₀ + w₁) ::ₘ (w₁' + w₂) ::ₘ (B₀' + B₁' + B₂') ∧
      fullCycleType z = (v₀ + v₁) ::ₘ (v₁' + v₂) ::ₘ (C₀' + C₁' + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard₁ : (w₁ ::ₘ w₁' ::ₘ B₁').card + (v₁ ::ₘ v₁' ::ₘ C₁').card - 1 = f₁ := by
    simp only [Multiset.card_cons]; omega
  have h1 := hasTwoEdges_of_multiTreeTwoEdges ht₁
  rw [hcard₁] at h1
  have h01 := glue_edgeAt_twoEdges_at (hasEdgeAt_of_r1Edge ht₀) h1
  rcases glue_2edge_gen h01 ht₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hf₂]
    calc (f₀ ::ₘ Multiset.replicate (d₀ - f₀) 1) + (f₁ ::ₘ Multiset.replicate (d₁ - f₁) 1) +
          (f₂ ::ₘ Multiset.replicate (d₂ - f₂) 1)
        = f₀ ::ₘ f₁ ::ₘ f₂ ::ₘ (Multiset.replicate (d₀ - f₀) 1 +
            Multiset.replicate (d₁ - f₁) 1 + Multiset.replicate (d₂ - f₂) 1) := by
          simp only [← Multiset.singleton_add]; abel
      _ = f₀ ::ₘ f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add, hs]
  · rw [hfy]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz]; simp only [← Multiset.singleton_add]; abel

/-- `Triangle3Tree` gluing: glues THREE `HasMultiTreeTwoEdges` trees in a 3-cycle of hubs
    into a genus-1 realizable triple on `Fin (d₁ + d₂ + d₃)`. -/
private lemma triangle3tree_glue
    {d₁ d₂ d₃ f₁ f₂ f₃ s w₁₂ v₁₂ w₁₃ v₁₃ w₂₁ v₂₁ w₂₃ v₂₃ w₃₂ v₃₂ w₃₁ v₃₁ : ℕ}
    {B₁' B₂' B₃' C₁' C₂' C₃' : Multiset ℕ}
    (hf₁ : B₁'.card + C₁'.card + 3 = f₁)
    (hf₂ : B₂'.card + C₂'.card + 3 = f₂)
    (hf₃ : B₃'.card + C₃'.card + 3 = f₃)
    (hs : (d₁ - f₁) + (d₂ - f₂) + (d₃ - f₃) = s)
    (ht₁ : HasMultiTreeTwoEdges d₁ (w₁₂ ::ₘ w₁₃ ::ₘ B₁') (v₁₂ ::ₘ v₁₃ ::ₘ C₁') w₁₂ v₁₂ w₁₃ v₁₃)
    (ht₂ : HasMultiTreeTwoEdges d₂ (w₂₁ ::ₘ w₂₃ ::ₘ B₂') (v₂₁ ::ₘ v₂₃ ::ₘ C₂') w₂₁ v₂₁ w₂₃ v₂₃)
    (ht₃ : HasMultiTreeTwoEdges d₃ (w₃₂ ::ₘ w₃₁ ::ₘ B₃') (v₃₂ ::ₘ v₃₁ ::ₘ C₃') w₃₂ v₃₂ w₃₁ v₃₁) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + d₃)),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y =
        (w₁₂ + w₂₁) ::ₘ (w₂₃ + w₃₂) ::ₘ (w₃₁ + w₁₃) ::ₘ (B₁' + B₂' + B₃') ∧
      fullCycleType z =
        (v₁₂ + v₂₁) ::ₘ (v₂₃ + v₃₂) ::ₘ (v₃₁ + v₁₃) ::ₘ (C₁' + C₂' + C₃') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 := hasTwoEdges_of_multiTreeTwoEdges (hasMultiTreeTwoEdges_swap_edges ht₁)
  rw [show (w₁₂ ::ₘ w₁₃ ::ₘ B₁').card + (v₁₂ ::ₘ v₁₃ ::ₘ C₁').card - 1 = f₁ by
    simp only [Multiset.card_cons]; omega,
    Multiset.cons_swap w₁₂ w₁₃, Multiset.cons_swap v₁₂ v₁₃] at h1
  have h2 := hasTwoEdges_of_multiTreeTwoEdges ht₂
  rw [show (w₂₁ ::ₘ w₂₃ ::ₘ B₂').card + (v₂₁ ::ₘ v₂₃ ::ₘ C₂').card - 1 = f₂ by
    simp only [Multiset.card_cons]; omega] at h2
  have h3 := hasTwoEdges_of_multiTreeTwoEdges ht₃
  rw [show (w₃₂ ::ₘ w₃₁ ::ₘ B₃').card + (v₃₂ ::ₘ v₃₁ ::ₘ C₃').card - 1 = f₃ by
    simp only [Multiset.card_cons]; omega] at h3
  have h12 := glue_twoEdges_twoEdges_at h1 h2
  have h123 := glue_twoEdges_twoEdges_at h12 h3
  rcases close_twoEdges_self_loop h123 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    calc (f₁ ::ₘ Multiset.replicate (d₁ - f₁) 1) + (f₂ ::ₘ Multiset.replicate (d₂ - f₂) 1) +
          (f₃ ::ₘ Multiset.replicate (d₃ - f₃) 1)
        = f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ (Multiset.replicate (d₁ - f₁) 1 +
            Multiset.replicate (d₂ - f₂) 1 + Multiset.replicate (d₃ - f₃) 1) := by
          simp only [← Multiset.singleton_add]; abel
      _ = f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ Multiset.replicate s 1 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add, hs]
  · rw [hfy, add_comm w₁₃ w₃₁]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, add_comm v₁₃ v₃₁]; simp only [← Multiset.singleton_add]; abel

-- Write your proof section here (keep 'end <namespace>' at the bottom).

-- ============================================================================
-- Section 1: Decomposition, List/GC Utilities, M2 Star/EdgeAt Builders, and h4_gc_master_f3
-- ============================================================================

private lemma h4_exists_sorted_list (M : Multiset ℕ) :
    ∃ L : List ℕ, (L : Multiset ℕ) = M ∧ L.Pairwise (· ≤ ·) :=
  ⟨M.sort (· ≤ ·), Multiset.sort_eq M (· ≤ ·), Multiset.pairwise_sort M (· ≤ ·)⟩

private lemma h4_extract_top2_ge3 {d : ℕ} {B : Multiset ℕ}
    (hB : Branch d B) (hBr3 : 2 ≤ (B.filter (3 ≤ ·)).card) :
    ∃ (W₁ W₂ sB : ℕ) (Lb2 : List ℕ),
      3 ≤ W₂ ∧ W₂ ≤ W₁ ∧
      B = W₁ ::ₘ W₂ ::ₘ ((Lb2 : Multiset ℕ) + Multiset.replicate sB 1) ∧
      Lb2.Pairwise (· ≤ ·) ∧
      (∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ W₂) ∧
      B.count 1 = sB := by
  set B2 := B.filter (2 ≤ ·)
  set sB := B.count 1
  have hB_sp : B = B2 + Multiset.replicate sB 1 := by
    rw [Multiset.ext]; intro k
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : 0 ∉ B := fun h => by have := hB.1 0 h; omega
      simp [Multiset.count_eq_zero.mpr h0]
    · by_cases hk1 : k = 1
      · subst hk1; simp [sB]
      · have hk2 : 2 ≤ k := by omega
        simp [hk2, Ne.symm hk1]
  rcases h4_exists_sorted_list B2 with ⟨L, hL_coe, hL_sort⟩
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := fun x hx =>
    (Multiset.mem_filter.mp (hL_coe ▸ Multiset.mem_coe.mpr hx)).2
  have hL_len2 : 2 ≤ L.length := by
    have hle : (B.filter (3 ≤ ·)).card ≤ B2.card :=
      Multiset.card_le_card (Multiset.le_iff_count.mpr fun k => by
        simp only [B2, Multiset.count_filter]; split_ifs <;> omega)
    have hcl : L.length = B2.card := by rw [← hL_coe]; simp
    omega
  have hL_ne : L ≠ [] := by intro h; simp [h] at hL_len2
  set W₁ := L.getLast hL_ne
  set L' := L.dropLast
  have hL_eq1 : L = L' ++ [W₁] := (List.dropLast_append_getLast hL_ne).symm
  have hL'_ne : L' ≠ [] := by
    intro h; rw [h] at hL_eq1; have := congrArg List.length hL_eq1; simp at this; omega
  set W₂ := L'.getLast hL'_ne
  set Lb2 := L'.dropLast
  have hL'_eq : L' = Lb2 ++ [W₂] := (List.dropLast_append_getLast hL'_ne).symm
  have hL_eq : L = Lb2 ++ [W₂, W₁] := by rw [hL_eq1, hL'_eq]; simp
  have hpw := hL_sort
  rw [hL_eq, List.pairwise_append] at hpw
  have hW21 : W₂ ≤ W₁ := by
    have := hpw.2.1; simp at this; exact this
  have hLb2_sort : Lb2.Pairwise (· ≤ ·) := hpw.1
  have hLb2_p : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ W₂ := fun x hx =>
    ⟨hL_ge2 x (by rw [hL_eq]; exact List.mem_append_left _ hx),
     hpw.2.2 x hx W₂ (by simp)⟩
  have hB_eq : B = W₁ ::ₘ W₂ ::ₘ ((Lb2 : Multiset ℕ) + Multiset.replicate sB 1) := by
    rw [hB_sp, ← hL_coe, hL_eq, ← Multiset.coe_add]
    change ((Lb2 : Multiset ℕ) + (W₂ ::ₘ W₁ ::ₘ 0)) + Multiset.replicate sB 1 = _
    simp only [← Multiset.singleton_add]; abel
  have hW2_ge3 : 3 ≤ W₂ := by
    by_contra hlt
    have hW2_le2 : W₂ ≤ 2 := by omega
    have hLb2_le2 : ∀ x ∈ Lb2, x ≤ 2 := fun x hx => le_trans (hLb2_p x hx).2 hW2_le2
    have hfilt : (B.filter (3 ≤ ·)).card ≤ 1 := by
      rw [hB_eq]
      have h1 : (((Lb2 : Multiset ℕ) + Multiset.replicate sB 1).filter (3 ≤ ·)) = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro x hx
        rcases Multiset.mem_filter.mp hx with ⟨hx', h3x⟩
        rcases Multiset.mem_add.mp hx' with h | h
        · have := hLb2_le2 x (Multiset.mem_coe.mp h); omega
        · rw [Multiset.eq_of_mem_replicate h] at h3x; omega
      rw [Multiset.filter_cons, Multiset.filter_cons_of_neg _ (by omega), h1]
      split_ifs <;> simp
    omega
  exact ⟨W₁, W₂, sB, Lb2, hW2_ge3, hW21, hB_eq, hLb2_sort, hLb2_p, rfl⟩

private lemma h4_decomp_a {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (hr2 : (a.filter (2 ≤ ·)).card = 3)
    (h2not : 2 ∉ a) (h3in : 3 ∈ a) (hc3 : a.count 3 = 1) (hnot6 : ¬ (∀ x ∈ a, x ≤ 6)) :
    ∃ p q sA : ℕ, 4 ≤ q ∧ q ≤ p ∧ 7 ≤ p ∧
      a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      p + q + 3 + sA = d ∧ a.count 1 = sA := by
  set sA := a.count 1
  set A2 := a.filter (2 ≤ ·)
  have ha_sp : a = A2 + Multiset.replicate sA 1 := by
    rw [Multiset.ext]; intro k
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : 0 ∉ a := fun h => by have := ha.1 0 h; omega
      simp [Multiset.count_eq_zero.mpr h0]
    · by_cases hk1 : k = 1
      · subst hk1; simp [sA]
      · simp [show 2 ≤ k by omega, Ne.symm hk1]
  have h3_A2 : 3 ∈ A2 := Multiset.mem_filter.mpr ⟨h3in, by decide⟩
  set R := A2.erase 3
  have hA2_eq : A2 = 3 ::ₘ R := (Multiset.cons_erase h3_A2).symm
  have hR_card : R.card = 2 := by
    have := congrArg Multiset.card hA2_eq; simp at this; omega
  rcases Multiset.card_eq_two.mp hR_card with ⟨u, v, hR_uv⟩
  have hR_ge4 : ∀ x ∈ R, 4 ≤ x := fun x hx => by
    have hxA2 : x ∈ A2 := by rw [hA2_eq]; exact Multiset.mem_cons_of_mem hx
    have hxa : x ∈ a := (Multiset.mem_filter.mp hxA2).1
    have hx2 : 2 ≤ x := (Multiset.mem_filter.mp hxA2).2
    have hxne2 : x ≠ 2 := fun h => h2not (h ▸ hxa)
    have hxne3 : x ≠ 3 := by
      intro h3; subst h3
      have hcnt : 2 ≤ A2.count 3 := by
        rw [hA2_eq, Multiset.count_cons_self]
        have := Multiset.count_pos.mpr hx; omega
      have hle : A2.count 3 ≤ a.count 3 := by rw [Multiset.count_filter, if_pos (by decide)]
      omega
    omega
  have hu4 : 4 ≤ u := hR_ge4 u (by rw [hR_uv]; simp)
  have hv4 : 4 ≤ v := hR_ge4 v (by rw [hR_uv]; simp)
  set p := max u v
  set q := min u v
  have hR_pq : R = p ::ₘ q ::ₘ 0 := by
    rw [hR_uv]; dsimp only [p, q]
    rcases le_total u v with h | h
    · rw [max_eq_right h, min_eq_left h, Multiset.pair_comm]; simp
    · rw [max_eq_left h, min_eq_right h]; simp
  have ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 := by
    rw [ha_sp, hA2_eq, hR_pq]
    simp only [← Multiset.singleton_add]; abel
  have hqp : q ≤ p := min_le_max
  have hq4 : 4 ≤ q := le_min hu4 hv4
  have hp7 : 7 ≤ p := by
    push Not at hnot6
    rcases hnot6 with ⟨x, hxa, hx6⟩
    rw [ha_eq] at hxa
    rcases Multiset.mem_cons.mp hxa with rfl | h1
    · omega
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · omega
      · rcases Multiset.mem_cons.mp h2 with rfl | h3
        · omega
        · rw [Multiset.eq_of_mem_replicate h3] at hx6; omega
  have hsum : p + q + 3 + sA = d := by
    have := ha.2.1; rw [ha_eq] at this; simp at this; omega
  exact ⟨p, q, sA, hq4, hqp, hp7, ha_eq, hsum, rfl⟩

private lemma edgeAt_of_w_eq_one_no1 {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hb_ne : b_rem ≠ 0)
    (hbp : ∀ x ∈ b_rem, 0 < x) (hcp : ∀ y ∈ c_rem, 0 < y)
    (hbs : 1 + b_rem.sum = d) (hcs : v + c_rem.sum = d)
    (hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd * (b_rem.card + c_rem.card) ≤ d - 1) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hb_sum_pos : 1 ≤ b_rem.sum := by
    rcases Multiset.exists_mem_of_ne_zero hb_ne with ⟨a, ha⟩
    exact le_trans (hbp a ha) (Multiset.le_sum_of_mem ha)
  have hd_eq : d - 1 + 1 = d := by clear * - hbs hb_sum_pos; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) :=
    universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) (d := d - 1) rfl
      hb_ne Multiset.cons_ne_zero hbp
      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hv2; omega) (hcp y))
      (by clear * - hbs; omega) (by rw [Multiset.sum_cons]; clear * - hcs hv2; omega)
      (by rw [Multiset.card_cons]; simpa using hgcd)
  rcases hmt with ⟨x, y, z, g, hxyz, htr, hgx, hfx, hfy, hfz, _, hzg⟩
  have hv_mem : v - 1 ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv_mem with ⟨u₀, hu₀⟩
  rcases hzg u₀ with ⟨w, hzw, hxgw⟩
  have hzw_oL : oL z w = v - 1 := by rw [← oL_of_sameCycle hzw, hu₀]
  have hxw_oL : oL x (y w) = b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 := by
    rw [← oL_of_sameCycle hxgw, hgx]
  have hcard_f : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    rw [Multiset.card_cons]; clear * -; omega
  rcases lift_opB hxyz htr w with ⟨hxyz', htr', hfx', hfy', hfz', hy0, hz0, _, _, _, _⟩
  let t := swap w.succ (0 : Fin (d - 1 + 1))
  let ty := swap (y w).succ (0 : Fin (d - 1 + 1))
  let x' := ext0 x * ty
  let y' := ext0 y
  let z' := t * ext0 z
  have hfx_eq : fullCycleType x' = (b_rem.card + c_rem.card + 1) ::ₘ
      Multiset.replicate (d - 1 + 1 - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x' + {oL x (y w)} = fullCycleType x + {oL x (y w) + 1} at hfx'
    rw [hxw_oL, hcard_f, hfx, hcard_f] at hfx'
    have hsub : d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - 1 - (b_rem.card + c_rem.card) := by clear * -; omega
    rw [hsub]
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  have hfy_eq : fullCycleType y' = 1 ::ₘ b_rem := by
    change fullCycleType y' = fullCycleType y + {1} at hfy'
    rw [hfy', hfy, add_comm, Multiset.singleton_add]
  have hfz_eq : fullCycleType z' = v ::ₘ c_rem := by
    change fullCycleType z' + {oL z w} = fullCycleType z + {oL z w + 1} at hfz'
    rw [hzw_oL, hfz, show v - 1 + 1 = v by clear * - hv2; omega] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  have hz0' : oL z' 0 = v := by change oL z' 0 = oL z w + 1 at hz0; rw [hz0, hzw_oL]; clear * - hv2; omega
  have hcard_out : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; clear * -; omega
  exact edgeAt_cast hd_eq ⟨x', y', z', 0, hxyz', htr', by rw [hcard_out]; exact hfx_eq, hfy_eq, hfz_eq, hy0, hz0'⟩

private lemma edgeAt_star3_B {v₂ y₁ y₂ : ℕ} (hv₂ : 1 ≤ v₂) (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂) :
    HasMultiTreeEdgeAt (v₂ + y₁ + y₂) {v₂ + y₁ + y₂} (v₂ ::ₘ ({y₁, y₂} : Multiset ℕ)) (v₂ + y₁ + y₂) v₂ := by
  have hbase : HasMultiTreeEdgeAt (1 + y₁ + y₂) {1 + y₁ + y₂} (1 ::ₘ ({y₁, y₂} : Multiset ℕ)) (1 + y₁ + y₂) 1 := by
    have hsym : HasMultiTreeEdgeAt (1 + y₁ + y₂) (1 ::ₘ ({y₁, y₂} : Multiset ℕ)) ((1 + y₁ + y₂) ::ₘ 0) 1 (1 + y₁ + y₂) := by
      apply edgeAt_of_w_eq_one_no1 (d := 1 + y₁ + y₂) (v := 1 + y₁ + y₂) (b_rem := {y₁, y₂}) (c_rem := 0)
      · omega
      · simp
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega
      · intro y hy; exact absurd hy (Multiset.notMem_zero y)
      · simp; omega
      · simp
      · have hd1 : ({y₁, y₂} + ((1 + y₁ + y₂ - 1) ::ₘ (0 : Multiset ℕ))).gcd ∣ y₁ :=
          Multiset.gcd_dvd (by simp)
        have hd2 : ({y₁, y₂} + ((1 + y₁ + y₂ - 1) ::ₘ (0 : Multiset ℕ))).gcd ∣ y₂ :=
          Multiset.gcd_dvd (by simp)
        have hle1 : ({y₁, y₂} + ((1 + y₁ + y₂ - 1) ::ₘ (0 : Multiset ℕ))).gcd ≤ y₁ :=
          Nat.le_of_dvd (by omega) hd1
        have hle2 : ({y₁, y₂} + ((1 + y₁ + y₂ - 1) ::ₘ (0 : Multiset ℕ))).gcd ≤ y₂ :=
          Nat.le_of_dvd (by omega) hd2
        simp only [Multiset.card_pair, Multiset.card_zero]; omega
    have hres := edgeAt_symm hsym
    simpa [Multiset.cons_zero] using hres
  have hit := hasMultiTreeEdgeAt_iter_opA (v₂ - 1) (d₀ := 1 + y₁ + y₂) (w₀ := 1 + y₁ + y₂) (v₀ := 1)
    (B' := 0) (C' := {y₁, y₂}) (by omega) le_rfl (by simp; omega) (by simpa [Multiset.cons_zero] using hbase)
  have hd_eq : 1 + y₁ + y₂ + (v₂ - 1) = v₂ + y₁ + y₂ := by omega
  have hv_eq : 1 + (v₂ - 1) = v₂ := by omega
  rw [hd_eq, hv_eq] at hit
  simpa [Multiset.cons_zero] using hit

private lemma edgeAt_star3_C {w₂ x₁ x₂ : ℕ} (hw₂ : 1 ≤ w₂) (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) :
    HasMultiTreeEdgeAt (w₂ + x₁ + x₂) (w₂ ::ₘ ({x₁, x₂} : Multiset ℕ)) {w₂ + x₁ + x₂} w₂ (w₂ + x₁ + x₂) :=
  edgeAt_symm (edgeAt_star3_B hw₂ hx₁ hx₂)

private lemma h4_build_M1_twoEdges {d₁ w₁ v₁ w₁' v₁' : ℕ} {B₁' C₁' : Multiset ℕ}
    (hw₁ : 1 ≤ w₁) (hv₁ : 1 ≤ v₁) (hw₁' : 1 ≤ w₁') (hv₁' : 1 ≤ v₁')
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₁' : 3 ≤ w₁' + v₁')
    (hBp : ∀ x ∈ B₁', 0 < x) (hCp : ∀ y ∈ C₁', 0 < y)
    (hbs : w₁ + w₁' + B₁'.sum = d₁) (hcs : v₁ + v₁' + C₁'.sum = d₁)
    (hfd : B₁'.card + C₁'.card + 3 ≤ d₁)
    (hok : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨ (w₁' = 1 ∧ v₁' = 2) ∨ (v₁' = 1 ∧ w₁' = 2)) :
    HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₁' ::ₘ B₁') (v₁ ::ₘ v₁' ::ₘ C₁') w₁ v₁ w₁' v₁' := by
  rcases hok with h1in | ⟨hw1p, hv1p⟩ | ⟨hv1p, hw1p⟩
  · exact universal_multiTree_twoEdges d₁ hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hBp hCp hbs hcs hfd h1in
  · subst hw1p; subst hv1p
    by_cases h0 : B₁'.card + C₁'.card = 0
    · have hB0 : B₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      have hC0 : C₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hB0; subst hC0
      simp only [Multiset.sum_zero, add_zero] at hbs hcs
      simpa [Multiset.insert_eq_cons] using
        twoEdges_f3 d₁ hw₁ hv₁ le_rfl (by omega) hwv₁ (by omega) hbs hcs (by omega)
    · have hsub : HasMultiTreeEdgeAt (d₁ - 1) (w₁ ::ₘ B₁') (v₁ ::ₘ 1 ::ₘ C₁') w₁ v₁ :=
        universal_multiTree_edgeAt (d₁ - 1) (by simp only [Multiset.card_cons]; omega)
          hw₁ hv₁ hwv₁ hBp
          (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (hCp y))
          (by omega) (by simp only [Multiset.sum_cons]; omega)
          (by simp only [Multiset.card_cons]; omega) (Or.inr (Multiset.mem_cons_self 1 C₁'))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_w1_eq_one (d := d₁) (v₁ := 2) (w₂ := w₁) (v₂ := v₁)
          le_rfl hw₁ hv₁ (by omega) hsub)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap 2 v₁] at hres
  · subst hv1p; subst hw1p
    by_cases h0 : B₁'.card + C₁'.card = 0
    · have hB0 : B₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      have hC0 : C₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hB0; subst hC0
      simp only [Multiset.sum_zero, add_zero] at hbs hcs
      simpa [Multiset.insert_eq_cons] using
        twoEdges_f3 d₁ hw₁ hv₁ (by omega) le_rfl hwv₁ (by omega) hbs hcs (by omega)
    · have hsub : HasMultiTreeEdgeAt (d₁ - 1) (w₁ ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ C₁') w₁ v₁ :=
        universal_multiTree_edgeAt (d₁ - 1) (by simp only [Multiset.card_cons]; omega)
          hw₁ hv₁ hwv₁
          (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (hBp x)) hCp
          (by simp only [Multiset.sum_cons]; omega) (by omega)
          (by simp only [Multiset.card_cons]; omega) (Or.inl (Multiset.mem_cons_self 1 B₁'))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_v1_eq_one (d := d₁) (w₁ := 2) (w₂ := w₁) (v₂ := v₁)
          le_rfl hw₁ hv₁ (by omega) hsub)
      rwa [Multiset.cons_swap 2 w₁, Multiset.cons_swap 1 v₁] at hres

/-- Universal `f₂ = 3` Golden Crossing + `Chain2Hub` Master (`h4_gc_master_f3`):
    accepts ANY 2-leaf genus-0 `M₂` tree `ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂`. -/
private lemma h4_edgeAt_xy_ne {d x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hne : x ≠ y)
    (hd_lo : max x y + 1 ≤ d) :
    HasMultiTreeEdgeAt d ((d - x) ::ₘ ({x} : Multiset ℕ)) ((d - y) ::ₘ ({y} : Multiset ℕ)) (d - x) (d - y) := by
  have hbase_lt : ∀ {a b : ℕ}, 1 ≤ b → b < a →
      HasMultiTreeEdgeAt (a + 1) (1 ::ₘ ({a} : Multiset ℕ)) ((a + 1 - b) ::ₘ ({b} : Multiset ℕ)) 1 (a + 1 - b) := by
    intro a b hb hlt
    apply edgeAt_of_w_eq_one_no1 (d := a + 1) (v := a + 1 - b) (b_rem := {a}) (c_rem := {b})
      (by omega) (by simp) (fun t ht => by simp at ht; omega) (fun t ht => by simp at ht; omega)
      (by simp; omega) (by simp; omega)
    have hdb : ({a} + ((a + 1 - b - 1) ::ₘ ({b} : Multiset ℕ))).gcd ∣ b := Multiset.gcd_dvd (by simp)
    have hdd : ({a} + ((a + 1 - b - 1) ::ₘ ({b} : Multiset ℕ))).gcd ∣ (a + 1 - b - 1) := Multiset.gcd_dvd (by simp)
    have hle1 := Nat.le_of_dvd (by omega) hdb
    have hle2 := Nat.le_of_dvd (by omega) hdd
    simp only [Multiset.card_singleton]; omega
  have hbase : HasMultiTreeEdgeAt (max x y + 1) ((max x y + 1 - x) ::ₘ ({x} : Multiset ℕ))
      ((max x y + 1 - y) ::ₘ ({y} : Multiset ℕ)) (max x y + 1 - x) (max x y + 1 - y) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : max x y = y := Nat.max_eq_right (le_of_lt hlt)
      rw [hm, show y + 1 - y = 1 by omega]
      exact edgeAt_symm (hbase_lt hx hlt)
    · have hm : max x y = x := Nat.max_eq_left (le_of_lt hgt)
      rw [hm, show x + 1 - x = 1 by omega]
      exact hbase_lt hy hgt
  have hstep := hasMultiTreeEdgeAt_iter_opA (d - (max x y + 1)) (d₀ := max x y + 1)
    (w₀ := max x y + 1 - x) (v₀ := max x y + 1 - y) (B' := {x}) (C' := {y})
    (by omega) (by omega) (by simp; omega) hbase
  simpa [show max x y + 1 + (d - (max x y + 1)) = d by omega,
    show max x y + 1 - x + (d - (max x y + 1)) = d - x by omega,
    show max x y + 1 - y + (d - (max x y + 1)) = d - y by omega] using hstep

private lemma h4_list_sum_ge_mul (L : List ℕ) {M : ℕ} (hM : ∀ x ∈ L, M ≤ x) :
    M * L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons]
    have ha := hM a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    have : M * (t.length + 1) = M * t.length + M := by ring
    omega

private lemma h4_M1_f3 {d f₀ f₂ sA W₁ W₂ V₁ V₂ lo₀ hi₀ lo₂ hi₂ : ℕ} {B₀ B₂ C₀ C₂ : Multiset ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hB₀p : ∀ x ∈ B₀, 1 ≤ x) (hB₂p : ∀ x ∈ B₂, 1 ≤ x)
    (hC₀p : ∀ y ∈ C₀, 1 ≤ y) (hC₂p : ∀ y ∈ C₂, 1 ≤ y)
    (h1BC : 1 ∈ B₂ ∨ 1 ∈ C₂)
    (hc0 : B₀.card + C₀.card + 3 = f₀) (hc2 : B₂.card + C₂.card + 1 = f₂)
    (hB_sum : W₁ + W₂ + B₀.sum + B₂.sum = d) (hC_sum : V₁ + V₂ + C₀.sum + C₂.sum = d)
    (hne : W₁ + B₀.sum ≠ V₁ + C₀.sum)
    (hlo0 : lo₀ = max (max f₀ (max (B₀.sum + 1) (C₀.sum + 1))) ((B₀.sum + C₀.sum + 4) / 2))
    (hhi0 : hi₀ = min (min (B₀.sum + W₁ - 1) (C₀.sum + V₁ - 1)) ((B₀.sum + C₀.sum + W₁ + V₁ - 3) / 2))
    (hlo2 : lo₂ = max (max f₂ (max (B₂.sum + 1) (C₂.sum + 1))) ((B₂.sum + C₂.sum + 4) / 2))
    (hhi2 : hi₂ = min (min (B₂.sum + W₂ - 1) (C₂.sum + V₂ - 1)) ((B₂.sum + C₂.sum + W₂ + V₂ - 3) / 2))
    (h0_ok : lo₀ ≤ hi₀) (h2_ok : lo₂ ≤ hi₂) (hsum_ok : lo₀ + lo₂ + 3 ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ 3 ::ₘ f₂ ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (B₀ + B₂) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (C₀ + C₂) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₀ := lo₀
  set d₂ := lo₂
  set d₁ := d - d₀ - d₂
  have h0_f : f₀ ≤ d₀ := hlo0 ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have h0_b : B₀.sum + 1 ≤ d₀ := hlo0 ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have h0_c : C₀.sum + 1 ≤ d₀ := hlo0 ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have h0_s : (B₀.sum + C₀.sum + 4) / 2 ≤ d₀ := hlo0 ▸ le_max_right _ _
  have h0_wb : d₀ ≤ B₀.sum + W₁ - 1 := le_trans h0_ok (hhi0 ▸ le_trans (min_le_left _ _) (min_le_left _ _))
  have h0_vc : d₀ ≤ C₀.sum + V₁ - 1 := le_trans h0_ok (hhi0 ▸ le_trans (min_le_left _ _) (min_le_right _ _))
  have h0_wv : d₀ ≤ (B₀.sum + C₀.sum + W₁ + V₁ - 3) / 2 := le_trans h0_ok (hhi0 ▸ min_le_right _ _)
  have h2_f : f₂ ≤ d₂ := hlo2 ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have h2_b : B₂.sum + 1 ≤ d₂ := hlo2 ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have h2_c : C₂.sum + 1 ≤ d₂ := hlo2 ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have h2_s : (B₂.sum + C₂.sum + 4) / 2 ≤ d₂ := hlo2 ▸ le_max_right _ _
  have h2_wb : d₂ ≤ B₂.sum + W₂ - 1 := le_trans h2_ok (hhi2 ▸ le_trans (min_le_left _ _) (min_le_left _ _))
  have h2_vc : d₂ ≤ C₂.sum + V₂ - 1 := le_trans h2_ok (hhi2 ▸ le_trans (min_le_left _ _) (min_le_right _ _))
  have h2_wv : d₂ ≤ (B₂.sum + C₂.sum + W₂ + V₂ - 3) / 2 := le_trans h2_ok (hhi2 ▸ min_le_right _ _)
  clear hlo0 hhi0 hlo2 hhi2 h0_ok h2_ok
  have hd_sum : d₀ + d₁ + d₂ = d := by omega
  have ht₀ : HasR1Edge d₀ f₀ ((d₀ - B₀.sum) ::ₘ B₀) ((d₀ - C₀.sum) ::ₘ C₀) (d₀ - B₀.sum) (d₀ - C₀.sum) :=
    hasR1Edge_universal (h := 1) le_rfl (by omega) h0_f (by omega) (by omega) (by omega) hB₀p hC₀p
      (by omega) (by omega) (by simp only [Multiset.card_cons]; omega)
  have ht₁ : HasMultiTreeTwoEdges d₁ ((W₁ - (d₀ - B₀.sum)) ::ₘ (W₂ - (d₂ - B₂.sum)) ::ₘ 0)
      ((V₁ - (d₀ - C₀.sum)) ::ₘ (V₂ - (d₂ - C₂.sum)) ::ₘ 0)
      (W₁ - (d₀ - B₀.sum)) (V₁ - (d₀ - C₀.sum)) (W₂ - (d₂ - B₂.sum)) (V₂ - (d₂ - C₂.sum)) :=
    twoEdges_f3 d₁ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have ht₂ : HasMultiTreeEdgeAt d₂ ((d₂ - B₂.sum) ::ₘ B₂) ((d₂ - C₂.sum) ::ₘ C₂) (d₂ - B₂.sum) (d₂ - C₂.sum) :=
    universal_multiTree_edgeAt d₂ (by omega) (by omega) (by omega) (by omega) hB₂p hC₂p (by omega)
      (by omega) (by omega) h1BC
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := 3) (f₂ := f₂) (s := sA)
    (by simp) hc2 (by omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, add_zero, show d₀ - B₀.sum + (W₁ - (d₀ - B₀.sum)) = W₁ by omega,
      show W₂ - (d₂ - B₂.sum) + (d₂ - B₂.sum) = W₂ by omega]
  · rw [hfz, add_zero, show d₀ - C₀.sum + (V₁ - (d₀ - C₀.sum)) = V₁ by omega,
      show V₂ - (d₂ - C₂.sum) + (d₂ - C₂.sum) = V₂ by omega]

private lemma h4_S1 {d f₁ f₂ sA W₁ V₁ d₁ d₂ d₃ : ℕ} {B₁ B₂ B₃ C₁ C₂ C₃ : Multiset ℕ}
    (hf₁ : 4 ≤ f₁) (hf₂ : 4 ≤ f₂) (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hB₁p : ∀ x ∈ B₁, 1 ≤ x) (hB₂p : ∀ x ∈ B₂, 1 ≤ x)
    (hC₁p : ∀ y ∈ C₁, 1 ≤ y) (hC₂p : ∀ y ∈ C₂, 1 ≤ y) (h1C : 1 ∈ C₂)
    (hc1 : B₁.card + C₁.card + 3 = f₁) (hc2 : B₂.card + C₂.card + 1 = f₂) (hc3 : B₃.card + C₃.card = 2)
    (hB_sum : W₁ + B₁.sum + B₂.sum + B₃.sum = d) (hC_sum : V₁ + C₁.sum + C₂.sum + C₃.sum = d)
    (hd₁_lo : f₁ ≤ d₁) (hd₁_b : B₁.sum + 1 ≤ d₁) (hd₁_c : C₁.sum + 1 ≤ d₁) (hd₁_wv : B₁.sum + C₁.sum + 3 ≤ 2 * d₁)
    (hd₂_lo : f₂ ≤ d₂) (hd₂_b : B₂.sum + 1 ≤ d₂) (hd₂_c : C₂.sum + 1 ≤ d₂) (hd₂_wv : B₂.sum + C₂.sum + 3 ≤ 2 * d₂)
    (hd₃_3 : 3 ≤ d₃) (hd₃_b : B₃.sum + 1 ≤ d₃) (hd₃_c : C₃.sum + 1 ≤ d₃)
    (ht₃ : HasMultiTreeEdgeAt d₃ ((d₃ - B₃.sum) ::ₘ B₃) ((d₃ - C₃.sum) ::ₘ C₃) (d₃ - B₃.sum) (d₃ - C₃.sum))
    (hd_le : d₁ + d₂ + d₃ ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ (B₁ + B₂ + B₃) ∧
      fullCycleType z = V₁ ::ₘ (C₁ + C₂ + C₃) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₁' := d - d₂ - d₃
  have hd_sum : d₁' + d₂ + d₃ = d := by omega
  have ht₁ : HasEdgeAt d₁' (f₁ ::ₘ Multiset.replicate (d₁' - f₁) 1)
      ((d₁' - B₁.sum) ::ₘ B₁) ((d₁' - C₁.sum) ::ₘ C₁) (d₁' - B₁.sum) (d₁' - C₁.sum) :=
    hasEdgeAt_of_hasR1Edge (hasR1Edge_universal (h := 1) le_rfl (by omega) (by omega)
      (by omega) (by omega) (by omega) hB₁p hC₁p (by omega) (by omega) (by simp only [Multiset.card_cons]; omega))
  have ht₂ : HasMultiTreeEdgeAt d₂ ((d₂ - B₂.sum) ::ₘ B₂) ((d₂ - C₂.sum) ::ₘ C₂) (d₂ - B₂.sum) (d₂ - C₂.sum) :=
    universal_multiTree_edgeAt d₂ (by omega) (by omega) (by omega) (by omega) hB₂p hC₂p
      (by omega) (by omega) (by omega) (Or.inr h1C)
  have h12 := glue_2edge_gen_at ht₁ ht₂
  have h123 := glue_2edge_gen h12 ht₃
  rcases realizable_cast hd_sum h123 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hc2, show B₃.card + C₃.card + 1 = 3 by omega]
    have hs_eq : (d₁' - f₁) + (d₂ - f₂) + (d₃ - 3) = sA := by omega
    rw [← hs_eq, Multiset.replicate_add, Multiset.replicate_add]
    exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add]; ac_rfl
  · rw [hfy, show (d₁' - B₁.sum) + (d₂ - B₂.sum) + (d₃ - B₃.sum) = W₁ by omega]
  · rw [hfz, show (d₁' - C₁.sum) + (d₂ - C₂.sum) + (d₃ - C₃.sum) = V₁ by omega]

private lemma h4_tri3_f3 {d f₁ f₂ sA W₁ V₁ W₂ V₂ W₃ V₃ w₁₂ v₁₂ : ℕ}
    {B₁' B₂' C₁' C₂' : Multiset ℕ}
    (hf₁ : 4 ≤ f₁) (hf₂ : 4 ≤ f₂) (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hW₁ : 3 ≤ W₁) (hV₁ : 2 ≤ V₁) (hW₂ : 2 ≤ W₂) (hV₂ : 3 ≤ V₂)
    (hWV₁ : 6 ≤ W₁ + V₁) (hWV₂ : 6 ≤ W₂ + V₂)
    (hw₁₂_lo : 1 ≤ w₁₂) (hw₁₂_hi : w₁₂ < W₃) (hv₁₂_lo : 1 ≤ v₁₂) (hv₁₂_hi : v₁₂ < V₃)
    (hwv₁ : 3 ≤ w₁₂ + v₁₂) (hwv₂ : 3 ≤ (W₃ - w₁₂) + (V₃ - v₁₂))
    (hB₁p : ∀ x ∈ B₁', 0 < x) (hB₂p : ∀ x ∈ B₂', 0 < x)
    (hC₁p : ∀ y ∈ C₁', 0 < y) (hC₂p : ∀ y ∈ C₂', 0 < y)
    (hc₁ : B₁'.card + C₁'.card + 3 = f₁) (hc₂ : B₂'.card + C₂'.card + 3 = f₂)
    (hB_sum : W₁ + W₂ + W₃ + B₁'.sum + B₂'.sum = d)
    (hC_sum : V₁ + V₂ + V₃ + C₁'.sum + C₂'.sum = d)
    (hd₁_eq : (W₁ - 2) + w₁₂ + B₁'.sum = (V₁ - 1) + v₁₂ + C₁'.sum)
    (hd₁_lo : f₁ ≤ (W₁ - 2) + w₁₂ + B₁'.sum)
    (hd₂_lo : f₂ ≤ d - 3 - ((W₁ - 2) + w₁₂ + B₁'.sum))
    (hm1_ok : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨ (W₁ - 2 = 1 ∧ V₁ - 1 = 2) ∨ (V₁ - 1 = 1 ∧ W₁ - 2 = 2) ∨
      (w₁₂ = 1 ∧ v₁₂ = 2) ∨ (v₁₂ = 1 ∧ w₁₂ = 2))
    (hm2_ok : (1 ∈ B₂' ∨ 1 ∈ C₂') ∨ (W₂ - 1 = 1 ∧ V₂ - 2 = 2) ∨ (V₂ - 2 = 1 ∧ W₂ - 1 = 2) ∨
      (W₃ - w₁₂ = 1 ∧ V₃ - v₁₂ = 2) ∨ (V₃ - v₁₂ = 1 ∧ W₃ - w₁₂ = 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₃ ::ₘ W₂ ::ₘ W₁ ::ₘ (B₁' + B₂') ∧
      fullCycleType z = V₃ ::ₘ V₂ ::ₘ V₁ ::ₘ (C₁' + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hf₁
  set d₁ := (W₁ - 2) + w₁₂ + B₁'.sum
  set d₂ := d - 3 - d₁
  have hd_sum : d₁ + d₂ + 3 = d := by clear * - hd₁_lo hd₂_lo hf₁ hf₂ hd_eq; omega
  have hbuild_either : ∀ {dd a1 b1 a2 b2 : ℕ} {Bb Cc : Multiset ℕ},
      1 ≤ a1 → 1 ≤ b1 → 1 ≤ a2 → 1 ≤ b2 → 3 ≤ a1 + b1 → 3 ≤ a2 + b2 →
      (∀ x ∈ Bb, 0 < x) → (∀ y ∈ Cc, 0 < y) →
      a1 + a2 + Bb.sum = dd → b1 + b2 + Cc.sum = dd → Bb.card + Cc.card + 3 ≤ dd →
      ((1 ∈ Bb ∨ 1 ∈ Cc) ∨ (a2 = 1 ∧ b2 = 2) ∨ (b2 = 1 ∧ a2 = 2) ∨
        (a1 = 1 ∧ b1 = 2) ∨ (b1 = 1 ∧ a1 = 2)) →
      HasMultiTreeTwoEdges dd (a1 ::ₘ a2 ::ₘ Bb) (b1 ::ₘ b2 ::ₘ Cc) a1 b1 a2 b2 := by
    intro dd a1 b1 a2 b2 Bb Cc ha1 hb1 ha2 hb2 hab1 hab2 hbp hcp hbs hcs hfd hok
    rcases hok with h1 | h2 | h3 | h4 | h5
    · exact h4_build_M1_twoEdges ha1 hb1 ha2 hb2 hab1 hab2 hbp hcp hbs hcs hfd (Or.inl h1)
    · exact h4_build_M1_twoEdges ha1 hb1 ha2 hb2 hab1 hab2 hbp hcp hbs hcs hfd (Or.inr (Or.inl h2))
    · exact h4_build_M1_twoEdges ha1 hb1 ha2 hb2 hab1 hab2 hbp hcp hbs hcs hfd (Or.inr (Or.inr h3))
    · have hsw := h4_build_M1_twoEdges ha2 hb2 ha1 hb1 hab2 hab1 hbp hcp
        (by clear * - hbs; omega) (by clear * - hcs; omega) hfd (Or.inr (Or.inl h4))
      have hr := hasMultiTreeTwoEdges_swap_edges hsw
      rwa [Multiset.cons_swap a2 a1, Multiset.cons_swap b2 b1] at hr
    · have hsw := h4_build_M1_twoEdges ha2 hb2 ha1 hb1 hab2 hab1 hbp hcp
        (by clear * - hbs; omega) (by clear * - hcs; omega) hfd (Or.inr (Or.inr h5))
      have hr := hasMultiTreeTwoEdges_swap_edges hsw
      rwa [Multiset.cons_swap a2 a1, Multiset.cons_swap b2 b1] at hr
  have ht₁ : HasMultiTreeTwoEdges d₁ (w₁₂ ::ₘ (W₁ - 2) ::ₘ B₁') (v₁₂ ::ₘ (V₁ - 1) ::ₘ C₁')
      w₁₂ v₁₂ (W₁ - 2) (V₁ - 1) :=
    hbuild_either hw₁₂_lo hv₁₂_lo (by omega) (by omega) hwv₁ (by clear * - hW₁ hV₁ hWV₁; omega) hB₁p hC₁p
      (by dsimp only [d₁]; omega) (by dsimp only [d₁]; omega) (by omega)
      (by rcases hm1_ok with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  have ht₂ : HasMultiTreeTwoEdges d₂ ((W₃ - w₁₂) ::ₘ (W₂ - 1) ::ₘ B₂') ((V₃ - v₁₂) ::ₘ (V₂ - 2) ::ₘ C₂')
      (W₃ - w₁₂) (V₃ - v₁₂) (W₂ - 1) (V₂ - 2) :=
    hbuild_either (by omega) (by omega) (by omega) (by omega) hwv₂ (by clear * - hW₂ hV₂ hWV₂; omega) hB₂p hC₂p
      (by dsimp only [d₂, d₁]; clear * - hB_sum hd₁_lo hd₂_lo hw₁₂_hi hW₁ hW₂; omega)
      (by dsimp only [d₂, d₁]; clear * - hC_sum hd₁_eq hd₁_lo hd₂_lo hv₁₂_hi hV₁ hV₂; omega)
      (by omega)
      (by rcases hm2_ok with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  have ht₃ : HasMultiTreeTwoEdges 3 (1 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) (2 ::ₘ 1 ::ₘ (0 : Multiset ℕ)) 1 2 2 1 := by
    simpa [Multiset.insert_eq_cons] using twoEdges_f3 3 le_rfl (by decide) (by decide) le_rfl (by decide) (by decide) rfl rfl (by decide)
  have hgl := triangle3tree_glue (d₁ := d₁) (d₂ := d₂) (d₃ := 3) (f₁ := f₁) (f₂ := f₂) (f₃ := 3) (s := sA)
    hc₁ hc₂ (by simp) (by clear * - hd_sum hd_eq hd₁_lo hd₂_lo; omega) ht₁ ht₂ ht₃
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, add_zero, show w₁₂ + (W₃ - w₁₂) = W₃ by omega,
      show (W₂ - 1) + 1 = W₂ by omega, show 2 + (W₁ - 2) = W₁ by omega]
  · rw [hfz, add_zero, show v₁₂ + (V₃ - v₁₂) = V₃ by omega,
      show (V₂ - 2) + 2 = V₂ by omega, show 1 + (V₁ - 1) = V₁ by omega]

/-- Helper: given `f₀, remS, mB, V₁, Lc` (`oB = 0`, `W₁ = 3`), finds `d₀ ∈ [t_lo, t_hi]` with
    `d₀ % 3 ≠ 0` satisfying `h4_chain2hub_post_const1_f3`, or exhibits a jump at `t* = 3*k + 1`
    when `Lc[0] = V₁ - 2`. -/
private lemma h4_chain2hub_explicit
    {d f₀ f₁ sA d₀ d₂ hW pW hV pV w₀ v₀ w₂ v₂ : ℕ}
    {B₀ B₁ B₂' C₀ C₁ C₂' : Multiset ℕ}
    (hf₀ : 2 ≤ f₀) (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hd₀_lo : f₀ ≤ d₀) (hd₂_lo : 3 ≤ d₂) (hd_sum : d₀ + d₂ + f₁ ≤ d)
    (hw₀1 : 1 ≤ w₀) (hv₀1 : 1 ≤ v₀) (hwv₀_in : 3 ≤ w₀ + v₀)
    (hB₀p : ∀ x ∈ B₀, 1 ≤ x) (hC₀p : ∀ y ∈ C₀, 1 ≤ y)
    (hB₀_s : w₀ + B₀.sum = d₀) (hC₀_s : v₀ + C₀.sum = d₀) (hc₀ : B₀.card + C₀.card + 3 = f₀)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂) (hc₂ : B₂'.card + C₂'.card = 2)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hw₀_lt : w₀ < hW) (hv₀_lt : v₀ < hV) (hwv₀ : 3 ≤ (hW - w₀) + (hV - v₀))
    (hw₂_lt : w₂ < pW) (hv₂_lt : v₂ < pV) (hwv₂ : 3 ≤ (pW - w₂) + (pV - v₂))
    (hB₁p : ∀ x ∈ B₁, 0 < x) (hC₁p : ∀ y ∈ C₁, 0 < y)
    (hc₁ : B₁.card + C₁.card + 3 = f₁)
    (hB_tot : hW + pW + B₀.sum + B₁.sum + B₂'.sum = d)
    (hC_tot : hV + pV + C₀.sum + C₁.sum + C₂'.sum = d)
    (hm1_ok : (1 ∈ B₁ ∨ 1 ∈ C₁) ∨ (pW - w₂ = 1 ∧ pV - v₂ = 2) ∨ (pV - v₂ = 1 ∧ pW - w₂ = 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW ::ₘ pW ::ₘ (B₀ + B₁ + B₂') ∧
      fullCycleType z = hV ::ₘ pV ::ₘ (C₀ + C₁ + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₁ := d - d₀ - d₂
  have ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ B₀) (v₀ ::ₘ C₀) w₀ v₀ :=
    hasR1Edge_universal (h := 1) le_rfl hf₀ hd₀_lo hw₀1 hv₀1 hwv₀_in hB₀p hC₀p hB₀_s hC₀_s
      (by simp; omega)
  have hm1 := h4_build_M1_twoEdges (d₁ := d₁) (w₁ := hW - w₀) (v₁ := hV - v₀)
    (w₁' := pW - w₂) (v₁' := pV - v₂) (B₁' := B₁) (C₁' := C₁)
    (by omega) (by omega) (by omega) (by omega) hwv₀ hwv₂ hB₁p hC₁p
    (by clear * - hB_tot hB₀_s hB₂_s hw₀_lt hw₂_lt hd_sum; omega)
    (by clear * - hC_tot hC₀_s hC₂_s hv₀_lt hv₂_lt hd_sum; omega)
    (by clear * - hc₁ hd_sum; omega) hm1_ok
  have hcast : d₀ + d₁ + d₂ = d := by clear * - hd_sum; omega
  have hg := chain2hub_glue (f₀ := f₀) (f₁ := f₁) (f₂ := 3) (s := sA) hc₁ (by omega)
    (by clear * - hd_eq hd₀_lo hd₂_lo hd_sum; omega) ht₀ hm1 ht₂
  rcases hg with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast hcast ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + (hW - w₀) = hW by omega, show pW - w₂ + w₂ = pW by omega]
  · rw [hfz, show v₀ + (hV - v₀) = hV by omega, show pV - v₂ + v₂ = pV by omega]

/-- `Ortho2Pred d a b c` via `(X, Y, Z) = (a, c, b)` with `s ≤ c.count 1`, `h1 = 1`, `b2 ≤ b`. -/
private lemma h4_sub4_s1_at
    {d f₁ f₂ sA W₁ V₁ d₃ : ℕ} {B₁ B₂ B₃ C₁ C₂ C₃ : Multiset ℕ}
    (hf₁ : 4 ≤ f₁) (hf₂ : 4 ≤ f₂) (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hB₁p : ∀ x ∈ B₁, 1 ≤ x) (hB₂p : ∀ x ∈ B₂, 1 ≤ x)
    (hC₁p : ∀ y ∈ C₁, 1 ≤ y) (hC₂p : ∀ y ∈ C₂, 1 ≤ y) (h1C : 1 ∈ C₂)
    (hc1 : B₁.card + C₁.card + 3 = f₁) (hc2 : B₂.card + C₂.card + 1 = f₂) (hc3 : B₃.card + C₃.card = 2)
    (hB_sum : W₁ + B₁.sum + B₂.sum + B₃.sum = d) (hC_sum : V₁ + C₁.sum + C₂.sum + C₃.sum = d)
    (hd₃_3 : 3 ≤ d₃) (hd₃_b : B₃.sum + 1 ≤ d₃) (hd₃_c : C₃.sum + 1 ≤ d₃)
    (ht₃ : HasMultiTreeEdgeAt d₃ ((d₃ - B₃.sum) ::ₘ B₃) ((d₃ - C₃.sum) ::ₘ C₃) (d₃ - B₃.sum) (d₃ - C₃.sum))
    (hsum : max (max f₁ (max (B₁.sum + 1) (C₁.sum + 1))) ((B₁.sum + C₁.sum + 4) / 2) +
            max (max f₂ (max (B₂.sum + 1) (C₂.sum + 1))) ((B₂.sum + C₂.sum + 4) / 2) + d₃ ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ (B₁ + B₂ + B₃) ∧
      fullCycleType z = V₁ ::ₘ (C₁ + C₂ + C₃) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₁ := max (max f₁ (max (B₁.sum + 1) (C₁.sum + 1))) ((B₁.sum + C₁.sum + 4) / 2)
  set d₂ := max (max f₂ (max (B₂.sum + 1) (C₂.sum + 1))) ((B₂.sum + C₂.sum + 4) / 2)
  exact h4_S1 hf₁ hf₂ hd_eq hB₁p hB₂p hC₁p hC₂p h1C hc1 hc2 hc3 hB_sum hC_sum
    (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    (by have h := le_max_right (max f₁ (max (B₁.sum + 1) (C₁.sum + 1))) ((B₁.sum + C₁.sum + 4) / 2); change _ ≤ d₁ at h; omega)
    (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    (by have h := le_max_right (max f₂ (max (B₂.sum + 1) (C₂.sum + 1))) ((B₂.sum + C₂.sum + 4) / 2); change _ ≤ d₂ at h; omega)
    hd₃_3 hd₃_b hd₃_c ht₃ hsum

/-- `M1` with `1 ∈ C₀` (no `1` in `B₂, C₂`), building `M₂` via `edgeAt_of_w_eq_one_no1`
    at `w₂ = 1` (`d₂ = B₂.sum + 1`) or `v₂ = 1` (`d₂ = C₂.sum + 1`). -/
private lemma h4_sub4_m1_c0
    {d f₀ f₂ sA W₁ W₂ V₁ V₂ d₂ : ℕ} {B₀ B₂ C₀ C₂ : Multiset ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hB₀p : ∀ x ∈ B₀, 1 ≤ x) (hB₂p : ∀ x ∈ B₂, 1 ≤ x)
    (hC₀p : ∀ y ∈ C₀, 1 ≤ y) (hC₂p : ∀ y ∈ C₂, 1 ≤ y)
    (hc0 : B₀.card + C₀.card + 3 = f₀) (hc2 : B₂.card + C₂.card + 1 = f₂)
    (hB_sum : W₁ + W₂ + B₀.sum + B₂.sum = d) (hC_sum : V₁ + V₂ + C₀.sum + C₂.sum = d)
    (hne : W₁ + B₀.sum ≠ V₁ + C₀.sum)
    (h0_ok : max (max f₀ (max (B₀.sum + 1) (C₀.sum + 1))) ((B₀.sum + C₀.sum + 4) / 2) ≤
      min (min (B₀.sum + W₁ - 1) (C₀.sum + V₁ - 1)) ((B₀.sum + C₀.sum + W₁ + V₁ - 3) / 2))
    (hd₂_f : f₂ ≤ d₂) (hd₂_b : B₂.sum + 1 ≤ d₂) (hd₂_c : C₂.sum + 1 ≤ d₂)
    (hd₂_wb : d₂ ≤ B₂.sum + W₂ - 1) (hd₂_vc : d₂ ≤ C₂.sum + V₂ - 1)
    (hd₂_wv : B₂.sum + C₂.sum + 3 ≤ 2 * d₂) (hd₂_wv2 : 2 * d₂ ≤ B₂.sum + C₂.sum + W₂ + V₂ - 3)
    (ht₂ : HasMultiTreeEdgeAt d₂ ((d₂ - B₂.sum) ::ₘ B₂) ((d₂ - C₂.sum) ::ₘ C₂) (d₂ - B₂.sum) (d₂ - C₂.sum))
    (hsum_ok : max (max f₀ (max (B₀.sum + 1) (C₀.sum + 1))) ((B₀.sum + C₀.sum + 4) / 2) + d₂ + 3 ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ 3 ::ₘ f₂ ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (B₀ + B₂) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (C₀ + C₂) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₀ := max (max f₀ (max (B₀.sum + 1) (C₀.sum + 1))) ((B₀.sum + C₀.sum + 4) / 2)
  set d₁ := d - d₀ - d₂
  have h0_f : f₀ ≤ d₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have h0_b : B₀.sum + 1 ≤ d₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have h0_c : C₀.sum + 1 ≤ d₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have h0_s : (B₀.sum + C₀.sum + 4) / 2 ≤ d₀ := le_max_right _ _
  have h0_wb : d₀ ≤ B₀.sum + W₁ - 1 := le_trans h0_ok (le_trans (min_le_left _ _) (min_le_left _ _))
  have h0_vc : d₀ ≤ C₀.sum + V₁ - 1 := le_trans h0_ok (le_trans (min_le_left _ _) (min_le_right _ _))
  have h0_wv : d₀ ≤ (B₀.sum + C₀.sum + W₁ + V₁ - 3) / 2 := le_trans h0_ok (min_le_right _ _)
  have hsum_d0 : d₀ + d₂ + 3 ≤ d := hsum_ok
  have _ : True := by
    have _ := hf₂; have _ := hB₂p; have _ := hC₂p; have _ := hd₂_b; have _ := hd₂_c; have _ := hd₂_wv
    trivial
  clear h0_ok hsum_ok; clear_value d₀
  have hd_sum : d₀ + d₁ + d₂ = d := by omega
  have ht₀ : HasR1Edge d₀ f₀ ((d₀ - B₀.sum) ::ₘ B₀) ((d₀ - C₀.sum) ::ₘ C₀) (d₀ - B₀.sum) (d₀ - C₀.sum) :=
    hasR1Edge_universal (h := 1) le_rfl (by omega) h0_f (by omega) (by omega) (by omega) hB₀p hC₀p
      (by omega) (by omega) (by simp only [Multiset.card_cons]; omega)
  have ht₁ : HasMultiTreeTwoEdges d₁ ((W₁ - (d₀ - B₀.sum)) ::ₘ (W₂ - (d₂ - B₂.sum)) ::ₘ 0)
      ((V₁ - (d₀ - C₀.sum)) ::ₘ (V₂ - (d₂ - C₂.sum)) ::ₘ 0)
      (W₁ - (d₀ - B₀.sum)) (V₁ - (d₀ - C₀.sum)) (W₂ - (d₂ - B₂.sum)) (V₂ - (d₂ - C₂.sum)) :=
    twoEdges_f3 d₁ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := 3) (f₂ := f₂) (s := sA)
    (by simp) hc2 (by omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, add_zero, show d₀ - B₀.sum + (W₁ - (d₀ - B₀.sum)) = W₁ by omega,
      show W₂ - (d₂ - B₂.sum) + (d₂ - B₂.sum) = W₂ by omega]
  · rw [hfz, add_zero, show d₀ - C₀.sum + (V₁ - (d₀ - C₀.sum)) = V₁ by omega,
      show V₂ - (d₂ - C₂.sum) + (d₂ - C₂.sum) = V₂ by omega]

/-- `Sub 4`, Regime `D1_t3` (`x1 = y1 = 3, 9 ≤ W₁ + V₁`):
    100%-closed-form proof (`lc = 2` via `S1({W₂}, {y0})`, `lb = 2` via `S1({x0}, {V₂})`,
    all remaining cases via `h4_sub4_tri3_zerojump_c2_swap`). -/
private lemma h4_sub4_M_eq (a b : ℕ) :
    max (max (a + 1) (b + 1)) ((a + b + 4) / 2) = if a = b then a + 2 else max a b + 1 := by
  split_ifs <;> omega

/-- Pure-ℕ arithmetic check for `h4_sub4_s1_crossing`: at `kb` with `sb1 ≥ sc1`, `sb1 - sc1 ≤ S_C - 2`,
    and `4 ≤ S_B, 4 ≤ S_C`, all `max` combinations in `h4_sub4_s1_at` hold. -/
private lemma h4_sub4_hpM_of_head3
    {p : ℕ} {Lb_ Lc_ : List ℕ}
    (hp7 : 7 ≤ p)
    (hLb2 : ∀ x ∈ Lb_, 2 ≤ x) (hLc2 : ∀ y ∈ Lc_, 2 ≤ y)
    (hLb_hd : ∀ (h : Lb_ ≠ []), 3 ≤ Lb_.head h)
    (hLc_hd : ∀ (h : Lc_ ≠ []), 3 ≤ Lc_.head h) :
    ∀ kb, p - 3 - Lc_.length ≤ kb → kb ≤ min Lb_.length (p - 3) →
      p ≤ if (Lb_.take kb).sum = (Lc_.take (p - 3 - kb)).sum then (Lb_.take kb).sum + 2
          else max (Lb_.take kb).sum (Lc_.take (p - 3 - kb)).sum + 1 := by
  intro kb hlo hhi
  set kc := p - 3 - kb
  have hkb_L : kb ≤ Lb_.length := by clear * - hhi; omega
  have hkb_p : kb ≤ p - 3 := by clear * - hhi; omega
  have hkc_L : kc ≤ Lc_.length := by clear * - hlo; dsimp only [kc]; omega
  have hb_ge := h4_list_sum_ge_mul (Lb_.take kb) (fun x hx => hLb2 x (List.mem_of_mem_take hx))
  have hc_ge := h4_list_sum_ge_mul (Lc_.take kc) (fun y hy => hLc2 y (List.mem_of_mem_take hy))
  rw [List.length_take, Nat.min_eq_left hkb_L] at hb_ge
  rw [List.length_take, Nat.min_eq_left hkc_L] at hc_ge
  by_cases hkb0 : kb = 0
  · have hsb0 : (Lb_.take kb).sum = 0 := by simp [hkb0]
    rw [hsb0]; clear * - hc_ge hkb0 hp7; dsimp only [kc] at *; split_ifs <;> omega
  · by_cases hkc0 : kc = 0
    · have hsc0 : (Lc_.take kc).sum = 0 := by simp [hkc0]
      rw [hsc0]; clear * - hb_ge hkc0 hkb_p hp7; dsimp only [kc] at *; split_ifs <;> omega
    · have hLb_ne : Lb_ ≠ [] := by intro h; simp [h] at hkb_L; omega
      have hLc_ne : Lc_ ≠ [] := by intro h; simp [h] at hkc_L; omega
      rcases List.exists_cons_of_ne_nil hLb_ne with ⟨xb, tb, hLb_eq⟩
      rcases List.exists_cons_of_ne_nil hLc_ne with ⟨yc, tc, hLc_eq⟩
      have hxb3 : 3 ≤ xb := by have := hLb_hd hLb_ne; simpa [hLb_eq] using this
      have hyc3 : 3 ≤ yc := by have := hLc_hd hLc_ne; simpa [hLc_eq] using this
      have htb_ge := h4_list_sum_ge_mul (tb.take (kb - 1))
        (fun x hx => hLb2 x (by rw [hLb_eq]; exact List.mem_cons_of_mem _ (List.mem_of_mem_take hx)))
      have htc_ge := h4_list_sum_ge_mul (tc.take (kc - 1))
        (fun y hy => hLc2 y (by rw [hLc_eq]; exact List.mem_cons_of_mem _ (List.mem_of_mem_take hy)))
      have hkb_L' : kb - 1 ≤ tb.length := by rw [hLb_eq, List.length_cons] at hkb_L; omega
      have hkc_L' : kc - 1 ≤ tc.length := by rw [hLc_eq, List.length_cons] at hkc_L; omega
      rw [List.length_take, Nat.min_eq_left hkb_L'] at htb_ge
      rw [List.length_take, Nat.min_eq_left hkc_L'] at htc_ge
      have hsb_ge : 2 * kb + 1 ≤ (Lb_.take kb).sum := by
        rw [hLb_eq, show kb = (kb - 1) + 1 by omega, List.take_succ_cons, List.sum_cons]
        clear * - hxb3 htb_ge hkb0; omega
      have hsc_ge : 2 * kc + 1 ≤ (Lc_.take kc).sum := by
        rw [hLc_eq, show kc = (kc - 1) + 1 by omega, List.take_succ_cons, List.sum_cons]
        clear * - hyc3 htc_ge hkc0; omega
      clear * - hsb_ge hsc_ge hkb_p hp7; dsimp only [kc] at *; split_ifs <;> omega

/-- Internal list-split runner for `h4_sub4_s1_at` when `M(sb1, sc1)` dominates `p` (from `hp_M`)
    and `M(sb2, sc2)` automatically dominates `q`. -/
private lemma h4_sub4_s1_run_p4
    {d p q sA W₁ V₁ d₃ : ℕ} {B₃ C₃ : Multiset ℕ} {Lb_ Lc_ : List ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hd_eq : p + q + 3 + sA = d)
    (hLb2 : ∀ x ∈ Lb_, 2 ≤ x) (hLc2 : ∀ y ∈ Lc_, 2 ≤ y)
    (hcard : Lb_.length + Lc_.length = p + q - 5) (hc3 : B₃.card + C₃.card = 2)
    (hB_sum : W₁ + Lb_.sum + B₃.sum = d) (hC_sum : V₁ + Lc_.sum + 1 + C₃.sum = d)
    (hd₃_3 : 3 ≤ d₃) (hd₃_b : B₃.sum + 1 ≤ d₃) (hd₃_c : C₃.sum + 1 ≤ d₃)
    (ht₃ : HasMultiTreeEdgeAt d₃ ((d₃ - B₃.sum) ::ₘ B₃) ((d₃ - C₃.sum) ::ₘ C₃) (d₃ - B₃.sum) (d₃ - C₃.sum))
    (kb : ℕ) (hlo : p - 3 - Lc_.length ≤ kb) (hhi : kb ≤ min Lb_.length (p - 3))
    (hp_M : p ≤ if (Lb_.take kb).sum = (Lc_.take (p - 3 - kb)).sum then (Lb_.take kb).sum + 2
                else max (Lb_.take kb).sum (Lc_.take (p - 3 - kb)).sum + 1)
    (hM_sum : (if (Lb_.take kb).sum = (Lc_.take (p - 3 - kb)).sum then (Lb_.take kb).sum + 2
               else max (Lb_.take kb).sum (Lc_.take (p - 3 - kb)).sum + 1) +
              (if Lb_.sum - (Lb_.take kb).sum = Lc_.sum + 1 - (Lc_.take (p - 3 - kb)).sum
               then Lb_.sum - (Lb_.take kb).sum + 2
               else max (Lb_.sum - (Lb_.take kb).sum) (Lc_.sum + 1 - (Lc_.take (p - 3 - kb)).sum) + 1) + d₃ ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ ((Lb_ : Multiset ℕ) + B₃) ∧
      fullCycleType z = V₁ ::ₘ ((Lc_ : Multiset ℕ) + {1} + C₃) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set kc := p - 3 - kb
  have hkb_L : kb ≤ Lb_.length := by clear * - hhi; omega
  have hkb_p : kb ≤ p - 3 := by clear * - hhi; omega
  have hkc_L : kc ≤ Lc_.length := by clear * - hlo; dsimp only [kc]; omega
  have hB_sp : (Lb_.take kb).sum + (Lb_.drop kb).sum = Lb_.sum := by rw [← List.sum_append, List.take_append_drop]
  have hC_sp : (Lc_.take kc).sum + (Lc_.drop kc).sum = Lc_.sum := by rw [← List.sum_append, List.take_append_drop]
  have hb2 := h4_list_sum_ge_mul (Lb_.drop kb) (fun x hx => hLb2 x (List.mem_of_mem_drop hx))
  have hc2 := h4_list_sum_ge_mul (Lc_.drop kc) (fun y hy => hLc2 y (List.mem_of_mem_drop hy))
  rw [List.length_drop] at hb2 hc2
  have hq_M : q ≤ if Lb_.sum - (Lb_.take kb).sum = Lc_.sum + 1 - (Lc_.take kc).sum
      then Lb_.sum - (Lb_.take kb).sum + 2
      else max (Lb_.sum - (Lb_.take kb).sum) (Lc_.sum + 1 - (Lc_.take kc).sum) + 1 := by
    have hsum2 : 2 * q - 3 ≤ (Lb_.sum - (Lb_.take kb).sum) + (Lc_.sum + 1 - (Lc_.take kc).sum) := by
      clear * - hb2 hc2 hB_sp hC_sp hcard hkb_L hkc_L hkb_p hp7 hq4; dsimp only [kc] at *; omega
    clear * - hsum2 hq4; split_ifs <;> omega
  have hres := h4_sub4_s1_at (d := d) (f₁ := p) (f₂ := q) (sA := sA) (W₁ := W₁) (V₁ := V₁)
    (d₃ := d₃) (B₁ := (Lb_.take kb : Multiset ℕ)) (B₂ := (Lb_.drop kb : Multiset ℕ)) (B₃ := B₃)
    (C₁ := (Lc_.take kc : Multiset ℕ)) (C₂ := (Lc_.drop kc : Multiset ℕ) + {1}) (C₃ := C₃)
    (by omega) hq4 hd_eq
    (fun x hx => by have := hLb2 x (List.mem_of_mem_take (Multiset.mem_coe.mp hx)); omega)
    (fun x hx => by have := hLb2 x (List.mem_of_mem_drop (Multiset.mem_coe.mp hx)); omega)
    (fun y hy => by have := hLc2 y (List.mem_of_mem_take (Multiset.mem_coe.mp hy)); omega)
    (fun y hy => (Multiset.mem_add.mp hy).elim
      (fun h => by have := hLc2 y (List.mem_of_mem_drop (Multiset.mem_coe.mp h)); omega)
      (fun h => by rw [Multiset.mem_singleton.mp h]))
    (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1)))
    (by simp [hkb_L, hkc_L]; clear * - hkb_p hp7; dsimp only [kc]; omega)
    (by simp; clear * - hcard hkb_L hkc_L hkb_p hp7 hq4; dsimp only [kc]; omega)
    hc3 (by simp; clear * - hB_sum hB_sp; omega) (by simp; clear * - hC_sum hC_sp; omega)
    hd₃_3 hd₃_b hd₃_c ht₃
    (by simp only [Multiset.sum_coe, Multiset.sum_add, Multiset.sum_singleton]
        have hB2 : (Lb_.drop kb).sum = Lb_.sum - (Lb_.take kb).sum := by clear * - hB_sp; omega
        have hC2 : (Lc_.drop kc).sum + 1 = Lc_.sum + 1 - (Lc_.take kc).sum := by clear * - hC_sp; omega
        rw [hB2, hC2]
        have h1 := h4_sub4_M_eq (Lb_.take kb).sum (Lc_.take kc).sum
        have h2 := h4_sub4_M_eq (Lb_.sum - (Lb_.take kb).sum) (Lc_.sum + 1 - (Lc_.take kc).sum)
        have hM1 : max (max p (max ((Lb_.take kb).sum + 1) ((Lc_.take kc).sum + 1)))
            (((Lb_.take kb).sum + (Lc_.take kc).sum + 4) / 2) =
            max p (max (max ((Lb_.take kb).sum + 1) ((Lc_.take kc).sum + 1))
              (((Lb_.take kb).sum + (Lc_.take kc).sum + 4) / 2)) := by omega
        have hM2 : max (max q (max (Lb_.sum - (Lb_.take kb).sum + 1) (Lc_.sum + 1 - (Lc_.take kc).sum + 1)))
            ((Lb_.sum - (Lb_.take kb).sum + (Lc_.sum + 1 - (Lc_.take kc).sum) + 4) / 2) =
            max q (max (max (Lb_.sum - (Lb_.take kb).sum + 1) (Lc_.sum + 1 - (Lc_.take kc).sum + 1))
              ((Lb_.sum - (Lb_.take kb).sum + (Lc_.sum + 1 - (Lc_.take kc).sum) + 4) / 2)) := by omega
        rw [hM1, hM2, h1, h2]
        clear * - hp_M hq_M hM_sum; dsimp only [kc] at *; omega)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, Multiset.coe_add, List.take_append_drop]
  · rw [hfz]; congr 1
    have hC12 : (Lc_.take kc : Multiset ℕ) + (Lc_.drop kc : Multiset ℕ) = (Lc_ : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop]
    rw [← hC12]; abel

/-- Helper: sum of a list prefix is at most the sum of the whole list. -/
private lemma h4_sub4_take_sum_le (k : ℕ) (L : List ℕ) : (L.take k).sum ≤ L.sum := by
  have h : (L.take k).sum + (L.drop k).sum = L.sum := by
    rw [← List.sum_append, List.take_append_drop]
  omega

/-- Upgraded symmetric `S1` crossing (`4 ≤ S_B, 4 ≤ S_C, U_B + U_C ≤ S_B + S_C - 3`) under `hp_M`. -/
private lemma h4_sub4_s1_crossing_p4
    {d p q sA W₁ V₁ d₃ U_B U_C : ℕ} {B₃ C₃ : Multiset ℕ} {Lb_ Lc_ : List ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hd_eq : p + q + 3 + sA = d)
    (hLb_p : ∀ x ∈ Lb_, 2 ≤ x ∧ x ≤ U_B) (hLc_p : ∀ y ∈ Lc_, 2 ≤ y ∧ y ≤ U_C)
    (hcard : Lb_.length + Lc_.length = p + q - 5) (hc3 : B₃.card + C₃.card = 2)
    (hB_sum : W₁ + Lb_.sum + B₃.sum = d) (hC_sum : V₁ + Lc_.sum + 1 + C₃.sum = d)
    (hd₃_3 : 3 ≤ d₃) (hd₃_b : B₃.sum + 1 ≤ d₃) (hd₃_c : C₃.sum + 1 ≤ d₃)
    (ht₃ : HasMultiTreeEdgeAt d₃ ((d₃ - B₃.sum) ::ₘ B₃) ((d₃ - C₃.sum) ::ₘ C₃) (d₃ - B₃.sum) (d₃ - C₃.sum))
    (hSB4 : 4 + Lb_.sum + d₃ ≤ d) (hSC4 : 4 + (Lc_.sum + 1) + d₃ ≤ d)
    (hstep : U_B + U_C + Lb_.sum + (Lc_.sum + 1) + 2 * d₃ + 3 ≤ 2 * d)
    (hp_M : ∀ kb, p - 3 - Lc_.length ≤ kb → kb ≤ min Lb_.length (p - 3) →
      p ≤ if (Lb_.take kb).sum = (Lc_.take (p - 3 - kb)).sum then (Lb_.take kb).sum + 2
          else max (Lb_.take kb).sum (Lc_.take (p - 3 - kb)).sum + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ ((Lb_ : Multiset ℕ) + B₃) ∧
      fullCycleType z = V₁ ::ₘ ((Lc_ : Multiset ℕ) + {1} + C₃) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set k₁ := p - 3; set lo := k₁ - Lc_.length; set hi := min Lb_.length k₁
  have hlohi : lo ≤ hi := by clear * - hcard hp7 hq4; dsimp only [lo, hi, k₁]; omega
  let P : ℕ → Prop := fun kb => (Lc_.take (k₁ - kb)).sum ≤ (Lb_.take kb).sum
  by_cases hend : P hi
  · obtain ⟨kb, hlo, hhi, hkbP, hfirst⟩ := exists_first_in_range P hlohi hend
    have hsb : (Lb_.take kb).sum ≤ Lb_.sum := h4_sub4_take_sum_le kb Lb_
    have hsc : (Lc_.take (k₁ - kb)).sum ≤ Lc_.sum := h4_sub4_take_sum_le (k₁ - kb) Lc_
    by_cases hkb_lo : kb = lo
    · subst hkb_lo
      have hlo_pos : 1 ≤ lo := by
        by_contra h0; have hlo0 : lo = 0 := by omega
        have hsb0 : (Lb_.take lo).sum = 0 := by simp [hlo0]
        have hkc_L : k₁ - lo ≤ Lc_.length := by clear * - hlo0; dsimp only [lo] at *; omega
        have hc1 := h4_list_sum_ge_mul (Lc_.take (k₁ - lo)) (fun y hy => (hLc_p y (List.mem_of_mem_take hy)).1)
        rw [List.length_take, Nat.min_eq_left hkc_L] at hc1
        dsimp only [P] at hkbP; clear * - hkbP hsb0 hc1 hlo0 hp7; dsimp only [k₁] at *; omega
      have hsc_full : (Lc_.take (k₁ - lo)).sum = Lc_.sum := by
        rw [show k₁ - lo = Lc_.length by clear * - hlo_pos; dsimp only [lo] at *; omega, List.take_length]
      have hB2_ge4 : 4 ≤ Lb_.sum - (Lb_.take lo).sum := by
        have hB_sp : (Lb_.take lo).sum + (Lb_.drop lo).sum = Lb_.sum := by rw [← List.sum_append, List.take_append_drop]
        have hb2 := h4_list_sum_ge_mul (Lb_.drop lo) (fun x hx => (hLb_p x (List.mem_of_mem_drop hx)).1)
        rw [List.length_drop] at hb2
        clear * - hb2 hB_sp hcard hlo_pos hq4; dsimp only [lo, k₁] at *; omega
      exact h4_sub4_s1_run_p4 hp7 hq4 hd_eq (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1)
        hcard hc3 hB_sum hC_sum hd₃_3 hd₃_b hd₃_c ht₃ lo le_rfl hlohi (hp_M lo le_rfl hlohi) (by
          dsimp only [P] at hkbP; dsimp only [k₁] at hsc_full hkbP
          rw [hsc_full] at hkbP ⊢; clear * - hkbP hsb hB2_ge4 hSB4; split_ifs <;> omega)
    · have hlt : lo < kb := by omega
      have hprev := hfirst hlt; simp only [P, not_le] at hprev
      have hkb_L : kb ≤ Lb_.length := by clear * - hhi; dsimp only [hi] at hhi; omega
      have hkb_k1 : kb ≤ k₁ := by clear * - hhi; dsimp only [hi] at hhi; omega
      have hkc_lt : k₁ - kb < Lc_.length := by clear * - hlt hkb_k1; dsimp only [lo] at *; omega
      have hB_sp : (Lb_.take kb).sum = (Lb_.take (kb - 1)).sum + Lb_[kb - 1]'(by omega) := by
        have := List.take_succ_eq_append_getElem (l := Lb_) (i := kb - 1) (by omega)
        rw [show kb - 1 + 1 = kb by omega] at this; rw [this, List.sum_append, List.sum_singleton]
      have hC_sp : (Lc_.take (k₁ - (kb - 1))).sum = (Lc_.take (k₁ - kb)).sum + Lc_[k₁ - kb]'hkc_lt := by
        rw [show k₁ - (kb - 1) = k₁ - kb + 1 by omega, List.take_succ_eq_append_getElem hkc_lt,
            List.sum_append, List.sum_singleton]
      have hxb := (hLb_p (Lb_[kb - 1]'(by omega)) (List.getElem_mem _)).2
      have hyc := (hLc_p (Lc_[k₁ - kb]'hkc_lt) (List.getElem_mem _)).2
      by_cases h1 : (Lb_.take kb).sum + (Lc_.sum + 1) + d₃ + 2 ≤ (Lc_.take (k₁ - kb)).sum + d
      · exact h4_sub4_s1_run_p4 hp7 hq4 hd_eq (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1)
          hcard hc3 hB_sum hC_sum hd₃_3 hd₃_b hd₃_c ht₃ kb hlo hhi (hp_M kb hlo hhi) (by
            dsimp only [P] at hkbP; dsimp only [k₁] at hkbP h1 hsc
            clear * - hkbP h1 hsb hsc hSB4 hSC4; split_ifs <;> omega)
      · have h2 : (Lc_.take (k₁ - (kb - 1))).sum + Lb_.sum + d₃ + 2 ≤ (Lb_.take (kb - 1)).sum + d := by
          clear * - h1 hB_sp hC_sp hxb hyc hstep; omega
        have hsb' : (Lb_.take (kb - 1)).sum ≤ Lb_.sum := h4_sub4_take_sum_le (kb - 1) Lb_
        have hsc' : (Lc_.take (k₁ - (kb - 1))).sum ≤ Lc_.sum := h4_sub4_take_sum_le (k₁ - (kb - 1)) Lc_
        exact h4_sub4_s1_run_p4 hp7 hq4 hd_eq (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1)
          hcard hc3 hB_sum hC_sum hd₃_3 hd₃_b hd₃_c ht₃ (kb - 1) (by omega) (by omega)
          (hp_M (kb - 1) (by omega) (by omega)) (by
            dsimp only [k₁] at hprev h2 hsc'
            clear * - hprev h2 hsb' hsc' hSB4 hSC4; split_ifs <;> omega)
  · simp only [P, not_le] at hend
    have hhi_full : hi = Lb_.length := by
      by_contra hne
      have hhi_k1 : hi = k₁ := by clear * - hne; dsimp only [hi] at *; omega
      have hsc0 : (Lc_.take (k₁ - hi)).sum = 0 := by simp [hhi_k1]
      omega
    have hsb_full : (Lb_.take hi).sum = Lb_.sum := by rw [hhi_full, List.take_length]
    have hsc : (Lc_.take (k₁ - hi)).sum ≤ Lc_.sum := h4_sub4_take_sum_le (k₁ - hi) Lc_
    exact h4_sub4_s1_run_p4 hp7 hq4 hd_eq (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1)
      hcard hc3 hB_sum hC_sum hd₃_3 hd₃_b hd₃_c ht₃ hi hlohi le_rfl (hp_M hi hlohi le_rfl) (by
        dsimp only [k₁] at hend hsc; rw [hsb_full] at hend ⊢
        clear * - hend hsc hSC4; split_ifs <;> omega)

/-- Upgraded asymmetric `Csmall` crossing (`2 ≤ S_C, 4 ≤ S_B, Lb_.sum ≤ Lc_.sum + 1`) under `hp_M`. -/
private lemma h4_sub4_sw_exec_list_u3
    {d f₀ f₁ sA d₂ hW pW hV pV w₂ v₂ oW oV : ℕ} {B₂' C₂' : Multiset ℕ} {Lb_ Lc_ B₀ B₁ C₀ C₁ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₁ : 4 ≤ f₁) (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂) (hc₂ : B₂'.card + C₂'.card = 2)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hhW3 : 3 ≤ hW) (hhV3 : 3 ≤ hV) (hhWV9 : 9 ≤ hW + hV)
    (hoW : (oW = 3 ∧ 3 ≤ hW) ∨ (oW = 2 ∧ 5 ≤ hW) ∨ (oW = 2 ∧ 4 ≤ hW ∧ ∀ y ∈ C₀, 3 ≤ y))
    (hoV : (oV = 3 ∧ 3 ≤ hV) ∨ (oV = 2 ∧ 5 ≤ hV) ∨ (oV = 2 ∧ 4 ≤ hV ∧ ∀ x ∈ B₀, 3 ≤ x))
    (h3_ok : (4 ≤ hW ∧ 4 ≤ hV) ∨ (∀ x ∈ B₀, 3 ≤ x) ∨ (∀ y ∈ C₀, 3 ≤ y))
    (hw₂_lt : w₂ < pW) (hv₂_lt : v₂ < pV) (hwv₂ : 3 ≤ (pW - w₂) + (pV - v₂))
    (hB₀p : ∀ x ∈ B₀, 2 ≤ x) (hB₁p : ∀ x ∈ B₁, 2 ≤ x)
    (hC₀p : ∀ y ∈ C₀, 2 ≤ y) (hC₁p : ∀ y ∈ C₁, 2 ≤ y)
    (hB_perm : (B₀ : Multiset ℕ) + (B₁ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₁ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 3) (hc1 : B₁.length + C₁.length = f₁ - 4)
    (hB_tot : hW + pW + Lb_.sum + B₂'.sum = d) (hC_tot : hV + pV + Lc_.sum + 1 + C₂'.sum = d)
    (hdiff_W : C₀.sum ≤ B₀.sum + (hW - oW)) (hdiff_V : B₀.sum ≤ C₀.sum + (hV - oV))
    (hB₀_hi : B₀.sum + 2 + d₂ + f₁ ≤ d) (hC₀_hi : C₀.sum + 2 + d₂ + f₁ ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW ::ₘ pW ::ₘ ((Lb_ : Multiset ℕ) + B₂') ∧
      fullCycleType z = hV ::ₘ pV ::ₘ ((Lc_ : Multiset ℕ) + {1} + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB₀_ge := h4_list_sum_ge_mul B₀ hB₀p
  have hC₀_ge := h4_list_sum_ge_mul C₀ hC₀p
  have hsum0 : 2 * f₀ - 6 ≤ B₀.sum + C₀.sum := by clear * - hB₀_ge hC₀_ge hc0 hf₀; omega
  have hsum0_eq : B₀.sum = C₀.sum → 4 ≤ hW ∧ 4 ≤ hV ∨ 2 * f₀ - 5 ≤ B₀.sum + C₀.sum := by
    intro heq
    rcases h3_ok with h44 | hB3 | hC3
    · exact Or.inl h44
    · right
      have hB_ge3 := h4_list_sum_ge_mul B₀ hB3
      by_cases h0 : B₀.length = 0
      · have hB0 : B₀.sum = 0 := by rw [List.length_eq_zero_iff.mp h0]; rfl
        clear * - hB0 heq hsum0 hf₀; omega
      · clear * - hB_ge3 hC₀_ge hc0 h0 hf₀; omega
    · right
      have hC_ge3 := h4_list_sum_ge_mul C₀ hC3
      by_cases h0 : C₀.length = 0
      · have hC0 : C₀.sum = 0 := by rw [List.length_eq_zero_iff.mp h0]; rfl
        clear * - hC0 heq hsum0 hf₀; omega
      · clear * - hB₀_ge hC_ge3 hc0 h0 hf₀; omega
  have hf_W : f₀ ≤ B₀.sum + hW - 1 := by
    rcases hoW with ⟨rfl, _⟩ | ⟨rfl, h5⟩ | ⟨rfl, h4, hC3⟩
    · by_cases heq : B₀.sum = C₀.sum
      · have := hsum0_eq heq; clear * - this heq hsum0 hhW3 hf₀; omega
      · clear * - heq hsum0 hdiff_W hhW3 hf₀; omega
    · clear * - hsum0 hdiff_W h5 hf₀; omega
    · by_cases hC0 : C₀.length = 0
      · have hCs0 : C₀.sum = 0 := by rw [List.length_eq_zero_iff.mp hC0]; rfl
        clear * - hCs0 hsum0 h4 hf₀; omega
      · have hC_ge3 := h4_list_sum_ge_mul C₀ hC3
        have hsum1 : 2 * f₀ - 5 ≤ B₀.sum + C₀.sum := by clear * - hB₀_ge hC_ge3 hc0 hC0 hf₀; omega
        clear * - hsum1 hdiff_W h4 hf₀; omega
  have hf_V : f₀ ≤ C₀.sum + hV - 1 := by
    rcases hoV with ⟨rfl, _⟩ | ⟨rfl, h5⟩ | ⟨rfl, h4, hB3⟩
    · by_cases heq : B₀.sum = C₀.sum
      · have := hsum0_eq heq; clear * - this heq hsum0 hhV3 hf₀; omega
      · clear * - heq hsum0 hdiff_V hhV3 hf₀; omega
    · clear * - hsum0 hdiff_V h5 hf₀; omega
    · by_cases hB0 : B₀.length = 0
      · have hBs0 : B₀.sum = 0 := by rw [List.length_eq_zero_iff.mp hB0]; rfl
        clear * - hBs0 hsum0 h4 hf₀; omega
      · have hB_ge3 := h4_list_sum_ge_mul B₀ hB3
        have hsum1 : 2 * f₀ - 5 ≤ B₀.sum + C₀.sum := by clear * - hB_ge3 hC₀_ge hc0 hB0 hf₀; omega
        clear * - hsum1 hdiff_V h4 hf₀; omega
  have hf_WV : 2 * f₀ ≤ B₀.sum + C₀.sum + hW + hV - 3 := by clear * - hsum0 hhWV9 hf₀; omega
  set d₀ := max f₀ (if B₀.sum = C₀.sum then B₀.sum + 2 else max B₀.sum C₀.sum + 1)
  have hd₀_lo : f₀ ≤ d₀ := le_max_left _ _
  have hd₀_sum : d₀ + d₂ + f₁ ≤ d := by dsimp only [d₀]; clear * - hd_eq hd₂_hi hB₀_hi hC₀_hi; split_ifs <;> omega
  have hw₀1 : 1 ≤ d₀ - B₀.sum := by dsimp only [d₀]; split_ifs <;> omega
  have hv₀1 : 1 ≤ d₀ - C₀.sum := by dsimp only [d₀]; split_ifs <;> omega
  have hwv₀_in : 3 ≤ (d₀ - B₀.sum) + (d₀ - C₀.sum) := by dsimp only [d₀]; split_ifs <;> omega
  have hoW2 : 2 ≤ oW ∧ (oW = 2 → 4 ≤ hW) := by rcases hoW with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;> omega
  have hoV2 : 2 ≤ oV ∧ (oV = 2 → 4 ≤ hV) := by rcases hoV with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;> omega
  have hw₀_lt : d₀ - B₀.sum < hW := by dsimp only [d₀]; clear * - hf_W hdiff_W hhW3 hoW2; split_ifs <;> omega
  have hv₀_lt : d₀ - C₀.sum < hV := by dsimp only [d₀]; clear * - hf_V hdiff_V hhV3 hoV2; split_ifs <;> omega
  have hwv₀ : 3 ≤ (hW - (d₀ - B₀.sum)) + (hV - (d₀ - C₀.sum)) := by
    dsimp only [d₀]; clear * - hf_WV hdiff_W hdiff_V hhW3 hhV3 hhWV9 hoW2 hoV2; split_ifs <;> omega
  have hB_sum_sp : B₀.sum + B₁.sum = Lb_.sum := by have := congrArg Multiset.sum hB_perm; simpa using this
  have hC_sum_sp : C₀.sum + C₁.sum = Lc_.sum := by have := congrArg Multiset.sum hC_perm; simpa using this
  have hres := h4_chain2hub_explicit (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA)
    (d₀ := d₀) (d₂ := d₂) (hW := hW) (pW := pW) (hV := hV) (pV := pV)
    (w₀ := d₀ - B₀.sum) (v₀ := d₀ - C₀.sum) (w₂ := w₂) (v₂ := v₂)
    (B₀ := (B₀ : Multiset ℕ)) (B₁ := (B₁ : Multiset ℕ)) (B₂' := B₂')
    (C₀ := (C₀ : Multiset ℕ)) (C₁ := (C₁ : Multiset ℕ) + {1}) (C₂' := C₂')
    (by omega) hd_eq hd₀_lo hd₂_lo hd₀_sum hw₀1 hv₀1 hwv₀_in
    (fun x hx => by have := hB₀p x (Multiset.mem_coe.mp hx); omega)
    (fun y hy => by have := hC₀p y (Multiset.mem_coe.mp hy); omega)
    (by simp; clear * - hw₀1; omega) (by simp; clear * - hv₀1; omega)
    (by simp; clear * - hc0 hf₀; omega)
    hB₂_s hC₂_s hc₂ ht₂ hw₀_lt hv₀_lt hwv₀ hw₂_lt hv₂_lt hwv₂
    (fun x hx => by have := hB₁p x (Multiset.mem_coe.mp hx); omega)
    (fun y hy => (Multiset.mem_add.mp hy).elim
      (fun h => by have := hC₁p y (Multiset.mem_coe.mp h); omega)
      (fun h => by rw [Multiset.mem_singleton.mp h]; exact Nat.zero_lt_one))
    (by simp; clear * - hc1 hf₁; omega)
    (by simp; clear * - hB_tot hB_sum_sp; omega)
    (by simp; clear * - hC_tot hC_sum_sp; omega)
    (Or.inl (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1)))))
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, hB_perm]
  · rw [hfz]; simp only [Multiset.cons_inj_right]; rw [← hC_perm]; abel

/-- Upgraded zero-step-bound `sw_dual_B` with explicit `oW, oV ∈ {2, 3}` and `+(p-4)/(q-4)` all-`≥3` slack. -/
private lemma h4_sub4_sw_dual_B_u3
    {d p q sA d₂ hW pW hV pV w₂ v₂ U_B U_C oW oV sp sq : ℕ} {B₂' C₂' : Multiset ℕ} {Lb_ Lc_ : List ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hd_eq : p + q + 3 + sA = d)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂) (hc₂ : B₂'.card + C₂'.card = 2)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hhW3 : 3 ≤ hW) (hhV3 : 3 ≤ hV) (hhWV9 : 9 ≤ hW + hV)
    (hoW : (oW = 3 ∧ 3 ≤ hW) ∨ (oW = 2 ∧ 5 ≤ hW) ∨ (oW = 2 ∧ 4 ≤ hW ∧ ∀ y ∈ Lc_, 3 ≤ y))
    (hoV : (oV = 3 ∧ 3 ≤ hV) ∨ (oV = 2 ∧ 5 ≤ hV) ∨ (oV = 2 ∧ 4 ≤ hV ∧ ∀ x ∈ Lb_, 3 ≤ x))
    (hsp : sp = 0 ∨ (sp = p - 4 ∧ (∀ x ∈ Lb_, 3 ≤ x) ∧ (∀ y ∈ Lc_, 3 ≤ y)))
    (hsq : sq = 0 ∨ (sq = q - 4 ∧ (∀ x ∈ Lb_, 3 ≤ x) ∧ (∀ y ∈ Lc_, 3 ≤ y)))
    (h3_ok : (4 ≤ hW ∧ 4 ≤ hV) ∨ (∀ x ∈ Lb_, 3 ≤ x) ∨ (∀ y ∈ Lc_, 3 ≤ y))
    (hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < pW) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < pV)
    (hwv₂ : 3 ≤ (pW - w₂) + (pV - v₂))
    (hLb_p : ∀ x ∈ Lb_, 2 ≤ x ∧ x ≤ U_B) (hLc_p : ∀ y ∈ Lc_, 2 ≤ y ∧ y ≤ U_C)
    (hcard : Lb_.length + Lc_.length = p + q - 7)
    (hB_tot : hW + pW + Lb_.sum + B₂'.sum = d) (hC_tot : hV + pV + Lc_.sum + 1 + C₂'.sum = d)
    (hcomp_hi : U_B + pV + w₂ + 2 * oV ≤ hW + pW + hV + v₂)
    (hcomp_lo : pW + U_C + v₂ + 2 * oW ≤ hW + hV + pV + w₂ + 2)
    (hcomp_B : 2 * w₂ + U_B + oV + 11 ≤ 2 * hW + 2 * pW + hV + sq)
    (hcomp_C : 2 * v₂ + U_C + oW + 9 ≤ 2 * hV + 2 * pV + hW + sq)
    (hdir_B : w₂ + v₂ + 11 ≤ hW + oV + pW + pV + sp)
    (hdir_C : w₂ + v₂ + 11 ≤ hV + oW + pW + pV + sp)
    (hstart : (Lb_.take (q - 3 - Lc_.length)).sum ≤ (Lc_.take (q - 3 - (q - 3 - Lc_.length))).sum + (hV - oV))
    (hend : (Lc_.take (q - 3 - min Lb_.length (q - 3))).sum ≤ (Lb_.take (min Lb_.length (q - 3))).sum + (hW - oW)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW ::ₘ pW ::ₘ ((Lb_ : Multiset ℕ) + B₂') ∧
      fullCycleType z = hV ::ₘ pV ::ₘ ((Lc_ : Multiset ℕ) + {1} + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hoW_b : oW ≤ hW := by rcases hoW with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;> omega
  have hoV_b : oV ≤ hV := by rcases hoV with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;> omega
  let _ := And.intro hw₂1 hv₂1
  set k₀ := q - 3; set lo := k₀ - Lc_.length; set hi := min Lb_.length k₀
  have hlohi : lo ≤ hi := by clear * - hcard hp7 hq4; dsimp only [lo, hi, k₀]; omega
  let P : ℕ → Prop := fun kb => (Lc_.take (k₀ - kb)).sum ≤ (Lb_.take kb).sum + (hW - oW)
  obtain ⟨kb, hlo, hhi, hkbP, hfirst⟩ := exists_first_in_range P hlohi hend
  set kc := k₀ - kb
  have hkb_L : kb ≤ Lb_.length := by clear * - hhi; dsimp only [hi] at hhi; omega
  have hkb_k0 : kb ≤ k₀ := by clear * - hhi; dsimp only [hi] at hhi; omega
  have hkc_L : kc ≤ Lc_.length := by clear * - hlo; dsimp only [lo, kc] at *; omega
  have hkbP' : (Lc_.take kc).sum ≤ (Lb_.take kb).sum + (hW - oW) := hkbP
  have hB_sp : (Lb_.take kb).sum + (Lb_.drop kb).sum = Lb_.sum := by rw [← List.sum_append, List.take_append_drop]
  have hC_sp : (Lc_.take kc).sum + (Lc_.drop kc).sum = Lc_.sum := by rw [← List.sum_append, List.take_append_drop]
  have hB_perm : ((Lb_.take kb : Multiset ℕ) + (Lb_.drop kb : Multiset ℕ)) = (Lb_ : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]
  have hC_perm : ((Lc_.take kc : Multiset ℕ) + (Lc_.drop kc : Multiset ℕ)) = (Lc_ : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]
  by_cases hle : (Lb_.take kb).sum ≤ (Lc_.take kc).sum + (hV - oV)
  · have hdrop_sum : 2 * (p - 4) + sp ≤ (Lb_.drop kb).sum + (Lc_.drop kc).sum := by
      rcases hsp with rfl | ⟨rfl, hB3, hC3⟩
      · have hB1 := h4_list_sum_ge_mul (Lb_.drop kb) (fun x hx => (hLb_p x (List.mem_of_mem_drop hx)).1)
        have hC1 := h4_list_sum_ge_mul (Lc_.drop kc) (fun y hy => (hLc_p y (List.mem_of_mem_drop hy)).1)
        rw [List.length_drop] at hB1 hC1
        clear * - hB1 hC1 hcard hkb_L hkc_L hkb_k0 hp7 hq4; dsimp only [kc, k₀] at *; omega
      · have hB1 := h4_list_sum_ge_mul (Lb_.drop kb) (fun x hx => hB3 x (List.mem_of_mem_drop hx))
        have hC1 := h4_list_sum_ge_mul (Lc_.drop kc) (fun y hy => hC3 y (List.mem_of_mem_drop hy))
        rw [List.length_drop] at hB1 hC1
        clear * - hB1 hC1 hcard hkb_L hkc_L hkb_k0 hp7 hq4; dsimp only [kc, k₀] at *; omega
    have hres := h4_sub4_sw_exec_list_u3 (d := d) (f₀ := q) (f₁ := p) (sA := sA) (d₂ := d₂)
      (hW := hW) (pW := pW) (hV := hV) (pV := pV) (w₂ := w₂) (v₂ := v₂) (oW := oW) (oV := oV)
      (B₂' := B₂') (C₂' := C₂') (Lb_ := Lb_) (Lc_ := Lc_)
      (B₀ := Lb_.take kb) (B₁ := Lb_.drop kb) (C₀ := Lc_.take kc) (C₁ := Lc_.drop kc)
      hq4 (by omega) (by omega) hd₂_lo hd₂_hi hB₂_s hC₂_s hc₂ ht₂ hhW3 hhV3 hhWV9
      (hoW.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, h2, fun y hy => h3 y (List.mem_of_mem_take hy)⟩))))
      (hoV.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, h2, fun x hx => h3 x (List.mem_of_mem_take hx)⟩))))
      (h3_ok.elim Or.inl (fun h => Or.inr (h.elim
        (fun hb => Or.inl (fun x hx => hb x (List.mem_of_mem_take hx)))
        (fun hc => Or.inr (fun y hy => hc y (List.mem_of_mem_take hy))))))
      hw₂_lt hv₂_lt hwv₂
      (fun x hx => (hLb_p x (List.mem_of_mem_take hx)).1)
      (fun x hx => (hLb_p x (List.mem_of_mem_drop hx)).1)
      (fun y hy => (hLc_p y (List.mem_of_mem_take hy)).1)
      (fun y hy => (hLc_p y (List.mem_of_mem_drop hy)).1)
      hB_perm hC_perm
      (by rw [List.length_take, List.length_take, Nat.min_eq_left hkb_L, Nat.min_eq_left hkc_L]
          clear * - hkb_k0 hq4; dsimp only [kc, k₀] at *; omega)
      (by rw [List.length_drop, List.length_drop]
          clear * - hcard hkb_L hkc_L hkb_k0 hp7 hq4; dsimp only [kc, k₀] at *; omega)
      hB_tot hC_tot hkbP' hle
      (by clear * - hB_sp hC_sp hdrop_sum hB_tot hC_tot hB₂_s hC₂_s hle hdir_B hoV_b hp7; omega)
      (by clear * - hB_sp hC_sp hdrop_sum hB_tot hC_tot hB₂_s hC₂_s hkbP' hdir_C hoW_b hp7; omega)
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  · have hlt_lo : lo < kb := by
      by_contra h0; have heq : kb = lo := Nat.le_antisymm (not_lt.mp h0) hlo; subst heq; exact hle hstart
    have hprev := hfirst hlt_lo; simp only [P, not_le] at hprev
    have hkc_lt : kc < Lc_.length := by clear * - hlt_lo hkb_k0; dsimp only [lo, kc] at *; omega
    have hB_step : (Lb_.take kb).sum = (Lb_.take (kb - 1)).sum + Lb_[kb - 1]'(by omega) := by
      have := List.take_succ_eq_append_getElem (l := Lb_) (i := kb - 1) (by omega)
      rw [show kb - 1 + 1 = kb by omega] at this; rw [this, List.sum_append, List.sum_singleton]
    have hC_step : (Lc_.take (k₀ - (kb - 1))).sum = (Lc_.take kc).sum + Lc_[kc]'hkc_lt := by
      rw [show k₀ - (kb - 1) = kc + 1 by omega, List.take_succ_eq_append_getElem hkc_lt,
          List.sum_append, List.sum_singleton]
    have hxb := (hLb_p (Lb_[kb - 1]'(by omega)) (List.getElem_mem _)).2
    have hyc := (hLc_p (Lc_[kc]'hkc_lt) (List.getElem_mem _)).2
    have hB_sp' : (Lb_.take (kb - 1)).sum + (Lb_.drop (kb - 1)).sum = Lb_.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have htake_sum : 2 * (q - 4) + sq ≤ (Lb_.take (kb - 1)).sum + (Lc_.take kc).sum := by
      rcases hsq with rfl | ⟨rfl, hB3, hC3⟩
      · have hB1 := h4_list_sum_ge_mul (Lb_.take (kb - 1)) (fun x hx => (hLb_p x (List.mem_of_mem_take hx)).1)
        have hC1 := h4_list_sum_ge_mul (Lc_.take kc) (fun y hy => (hLc_p y (List.mem_of_mem_take hy)).1)
        rw [List.length_take, Nat.min_eq_left (by omega : kb - 1 ≤ Lb_.length)] at hB1
        rw [List.length_take, Nat.min_eq_left hkc_L] at hC1
        clear * - hB1 hC1 hlt_lo hkb_k0 hq4; dsimp only [kc, k₀] at *; omega
      · have hB1 := h4_list_sum_ge_mul (Lb_.take (kb - 1)) (fun x hx => hB3 x (List.mem_of_mem_take hx))
        have hC1 := h4_list_sum_ge_mul (Lc_.take kc) (fun y hy => hC3 y (List.mem_of_mem_take hy))
        rw [List.length_take, Nat.min_eq_left (by omega : kb - 1 ≤ Lb_.length)] at hB1
        rw [List.length_take, Nat.min_eq_left hkc_L] at hC1
        clear * - hB1 hC1 hlt_lo hkb_k0 hq4; dsimp only [kc, k₀] at *; omega
    have hB_perm' : ((Lb_.drop (kb - 1) : Multiset ℕ) + (Lb_.take (kb - 1) : Multiset ℕ)) = (Lb_ : Multiset ℕ) := by
      rw [add_comm, Multiset.coe_add, List.take_append_drop]
    have hC_perm' : ((Lc_.drop kc : Multiset ℕ) + (Lc_.take kc : Multiset ℕ)) = (Lc_ : Multiset ℕ) := by
      rw [add_comm, Multiset.coe_add, List.take_append_drop]
    exact h4_sub4_sw_exec_list_u3 (d := d) (f₀ := p) (f₁ := q) (sA := sA) (d₂ := d₂)
      (hW := hW) (pW := pW) (hV := hV) (pV := pV) (w₂ := w₂) (v₂ := v₂) (oW := oW) (oV := oV)
      (B₂' := B₂') (C₂' := C₂') (Lb_ := Lb_) (Lc_ := Lc_)
      (B₀ := Lb_.drop (kb - 1)) (B₁ := Lb_.take (kb - 1)) (C₀ := Lc_.drop kc) (C₁ := Lc_.take kc)
      (by omega) hq4 hd_eq hd₂_lo hd₂_hi hB₂_s hC₂_s hc₂ ht₂ hhW3 hhV3 hhWV9
      (hoW.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, h2, fun y hy => h3 y (List.mem_of_mem_drop hy)⟩))))
      (hoV.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, h2, fun x hx => h3 x (List.mem_of_mem_drop hx)⟩))))
      (h3_ok.elim Or.inl (fun h => Or.inr (h.elim
        (fun hb => Or.inl (fun x hx => hb x (List.mem_of_mem_drop hx)))
        (fun hc => Or.inr (fun y hy => hc y (List.mem_of_mem_drop hy))))))
      hw₂_lt hv₂_lt hwv₂
      (fun x hx => (hLb_p x (List.mem_of_mem_drop hx)).1)
      (fun x hx => (hLb_p x (List.mem_of_mem_take hx)).1)
      (fun y hy => (hLc_p y (List.mem_of_mem_drop hy)).1)
      (fun y hy => (hLc_p y (List.mem_of_mem_take hy)).1)
      hB_perm' hC_perm'
      (by rw [List.length_drop, List.length_drop]
          clear * - hcard hkb_L hkc_L hlt_lo hkb_k0 hp7 hq4; dsimp only [kc, k₀] at *; omega)
      (by rw [List.length_take, List.length_take, Nat.min_eq_left (by omega : kb - 1 ≤ Lb_.length),
              Nat.min_eq_left hkc_L]
          clear * - hlt_lo hkb_k0 hq4; dsimp only [kc, k₀] at *; omega)
      hB_tot hC_tot
      (by clear * - hB_sp' hC_sp hB_tot hC_tot hB₂_s hC₂_s hprev hC_step hyc hcomp_lo hoW_b; omega)
      (by clear * - hB_sp' hC_sp hB_tot hC_tot hB₂_s hC₂_s hle hB_step hxb hcomp_hi hoV_b; omega)
      (by clear * - hB_sp' hB_tot hB₂_s htake_sum hle hB_step hxb hcomp_B hoV_b hq4; omega)
      (by clear * - hC_sp hC_tot hC₂_s htake_sum hprev hC_step hyc hcomp_C hoW_b hq4; omega)

/-- Upgraded zero-step-bound `sw_dual_C` with explicit `oW, oV ∈ {2, 3}` and `+(p-4)/(q-4)` all-`≥3` slack. -/
private lemma h4_sub4_sw_dual_C_u3
    {d p q sA d₂ hW pW hV pV w₂ v₂ U_B U_C oW oV sp sq : ℕ} {B₂' C₂' : Multiset ℕ} {Lb_ Lc_ : List ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hd_eq : p + q + 3 + sA = d)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂) (hc₂ : B₂'.card + C₂'.card = 2)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hhW3 : 3 ≤ hW) (hhV3 : 3 ≤ hV) (hhWV9 : 9 ≤ hW + hV)
    (hoW : (oW = 3 ∧ 3 ≤ hW) ∨ (oW = 2 ∧ 5 ≤ hW) ∨ (oW = 2 ∧ 4 ≤ hW ∧ ∀ y ∈ Lc_, 3 ≤ y))
    (hoV : (oV = 3 ∧ 3 ≤ hV) ∨ (oV = 2 ∧ 5 ≤ hV) ∨ (oV = 2 ∧ 4 ≤ hV ∧ ∀ x ∈ Lb_, 3 ≤ x))
    (hsp : sp = 0 ∨ (sp = p - 4 ∧ (∀ x ∈ Lb_, 3 ≤ x) ∧ (∀ y ∈ Lc_, 3 ≤ y)))
    (hsq : sq = 0 ∨ (sq = q - 4 ∧ (∀ x ∈ Lb_, 3 ≤ x) ∧ (∀ y ∈ Lc_, 3 ≤ y)))
    (h3_ok : (4 ≤ hW ∧ 4 ≤ hV) ∨ (∀ x ∈ Lb_, 3 ≤ x) ∨ (∀ y ∈ Lc_, 3 ≤ y))
    (hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < pW) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < pV)
    (hwv₂ : 3 ≤ (pW - w₂) + (pV - v₂))
    (hLb_p : ∀ x ∈ Lb_, 2 ≤ x ∧ x ≤ U_B) (hLc_p : ∀ y ∈ Lc_, 2 ≤ y ∧ y ≤ U_C)
    (hcard : Lb_.length + Lc_.length = p + q - 7)
    (hB_tot : hW + pW + Lb_.sum + B₂'.sum = d) (hC_tot : hV + pV + Lc_.sum + 1 + C₂'.sum = d)
    (hcomp_hi : pW + U_C + v₂ + 2 * oW ≤ hW + hV + pV + w₂ + 2)
    (hcomp_lo : pV + U_B + w₂ + 2 * oV ≤ hW + hV + pW + v₂)
    (hcomp_B : 2 * w₂ + U_B + oV + 11 ≤ 2 * hW + 2 * pW + hV + sq)
    (hcomp_C : 2 * v₂ + U_C + oW + 9 ≤ 2 * hV + 2 * pV + hW + sq)
    (hdir_B : w₂ + v₂ + 11 ≤ hW + oV + pW + pV + sp)
    (hdir_C : w₂ + v₂ + 11 ≤ hV + oW + pW + pV + sp)
    (hstart : (Lc_.take (q - 3 - Lb_.length)).sum ≤ (Lb_.take (q - 3 - (q - 3 - Lb_.length))).sum + (hW - oW))
    (hend : (Lb_.take (q - 3 - min Lc_.length (q - 3))).sum ≤ (Lc_.take (min Lc_.length (q - 3))).sum + (hV - oV)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW ::ₘ pW ::ₘ ((Lb_ : Multiset ℕ) + B₂') ∧
      fullCycleType z = hV ::ₘ pV ::ₘ ((Lc_ : Multiset ℕ) + {1} + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hoW_b : oW ≤ hW := by rcases hoW with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;> omega
  have hoV_b : oV ≤ hV := by rcases hoV with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;> omega
  let _ := And.intro hw₂1 hv₂1
  set k₀ := q - 3; set lo := k₀ - Lb_.length; set hi := min Lc_.length k₀
  have hlohi : lo ≤ hi := by clear * - hcard hp7 hq4; dsimp only [lo, hi, k₀]; omega
  let P : ℕ → Prop := fun kc => (Lb_.take (k₀ - kc)).sum ≤ (Lc_.take kc).sum + (hV - oV)
  obtain ⟨kc, hlo, hhi, hkcP, hfirst⟩ := exists_first_in_range P hlohi hend
  set kb := k₀ - kc
  have hkc_L : kc ≤ Lc_.length := by clear * - hhi; dsimp only [hi] at hhi; omega
  have hkc_k0 : kc ≤ k₀ := by clear * - hhi; dsimp only [hi] at hhi; omega
  have hkb_L : kb ≤ Lb_.length := by clear * - hlo; dsimp only [lo, kb] at *; omega
  have hkcP' : (Lb_.take kb).sum ≤ (Lc_.take kc).sum + (hV - oV) := hkcP
  have hB_sp : (Lb_.take kb).sum + (Lb_.drop kb).sum = Lb_.sum := by rw [← List.sum_append, List.take_append_drop]
  have hC_sp : (Lc_.take kc).sum + (Lc_.drop kc).sum = Lc_.sum := by rw [← List.sum_append, List.take_append_drop]
  have hB_perm : ((Lb_.take kb : Multiset ℕ) + (Lb_.drop kb : Multiset ℕ)) = (Lb_ : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]
  have hC_perm : ((Lc_.take kc : Multiset ℕ) + (Lc_.drop kc : Multiset ℕ)) = (Lc_ : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]
  by_cases hle : (Lc_.take kc).sum ≤ (Lb_.take kb).sum + (hW - oW)
  · have hdrop_sum : 2 * (p - 4) + sp ≤ (Lb_.drop kb).sum + (Lc_.drop kc).sum := by
      rcases hsp with rfl | ⟨rfl, hB3, hC3⟩
      · have hB1 := h4_list_sum_ge_mul (Lb_.drop kb) (fun x hx => (hLb_p x (List.mem_of_mem_drop hx)).1)
        have hC1 := h4_list_sum_ge_mul (Lc_.drop kc) (fun y hy => (hLc_p y (List.mem_of_mem_drop hy)).1)
        rw [List.length_drop] at hB1 hC1
        clear * - hB1 hC1 hcard hkb_L hkc_L hkc_k0 hp7 hq4; dsimp only [kb, k₀] at *; omega
      · have hB1 := h4_list_sum_ge_mul (Lb_.drop kb) (fun x hx => hB3 x (List.mem_of_mem_drop hx))
        have hC1 := h4_list_sum_ge_mul (Lc_.drop kc) (fun y hy => hC3 y (List.mem_of_mem_drop hy))
        rw [List.length_drop] at hB1 hC1
        clear * - hB1 hC1 hcard hkb_L hkc_L hkc_k0 hp7 hq4; dsimp only [kb, k₀] at *; omega
    have hres := h4_sub4_sw_exec_list_u3 (d := d) (f₀ := q) (f₁ := p) (sA := sA) (d₂ := d₂)
      (hW := hW) (pW := pW) (hV := hV) (pV := pV) (w₂ := w₂) (v₂ := v₂) (oW := oW) (oV := oV)
      (B₂' := B₂') (C₂' := C₂') (Lb_ := Lb_) (Lc_ := Lc_)
      (B₀ := Lb_.take kb) (B₁ := Lb_.drop kb) (C₀ := Lc_.take kc) (C₁ := Lc_.drop kc)
      hq4 (by omega) (by omega) hd₂_lo hd₂_hi hB₂_s hC₂_s hc₂ ht₂ hhW3 hhV3 hhWV9
      (hoW.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, h2, fun y hy => h3 y (List.mem_of_mem_take hy)⟩))))
      (hoV.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, h2, fun x hx => h3 x (List.mem_of_mem_take hx)⟩))))
      (h3_ok.elim Or.inl (fun h => Or.inr (h.elim
        (fun hb => Or.inl (fun x hx => hb x (List.mem_of_mem_take hx)))
        (fun hc => Or.inr (fun y hy => hc y (List.mem_of_mem_take hy))))))
      hw₂_lt hv₂_lt hwv₂
      (fun x hx => (hLb_p x (List.mem_of_mem_take hx)).1)
      (fun x hx => (hLb_p x (List.mem_of_mem_drop hx)).1)
      (fun y hy => (hLc_p y (List.mem_of_mem_take hy)).1)
      (fun y hy => (hLc_p y (List.mem_of_mem_drop hy)).1)
      hB_perm hC_perm
      (by rw [List.length_take, List.length_take, Nat.min_eq_left hkb_L, Nat.min_eq_left hkc_L]
          clear * - hkc_k0 hq4; dsimp only [kb, k₀] at *; omega)
      (by rw [List.length_drop, List.length_drop]
          clear * - hcard hkb_L hkc_L hkc_k0 hp7 hq4; dsimp only [kb, k₀] at *; omega)
      hB_tot hC_tot hle hkcP'
      (by clear * - hB_sp hC_sp hdrop_sum hB_tot hC_tot hB₂_s hC₂_s hkcP' hdir_B hoV_b hp7; omega)
      (by clear * - hB_sp hC_sp hdrop_sum hB_tot hC_tot hB₂_s hC₂_s hle hdir_C hoW_b hp7; omega)
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  · have hlt_lo : lo < kc := by
      by_contra h0; have heq : kc = lo := Nat.le_antisymm (not_lt.mp h0) hlo; subst heq; exact hle hstart
    have hprev := hfirst hlt_lo; simp only [P, not_le] at hprev
    have hkb_lt : kb < Lb_.length := by clear * - hlt_lo hkc_k0; dsimp only [lo, kb] at *; omega
    have hC_step : (Lc_.take kc).sum = (Lc_.take (kc - 1)).sum + Lc_[kc - 1]'(by omega) := by
      have := List.take_succ_eq_append_getElem (l := Lc_) (i := kc - 1) (by omega)
      rw [show kc - 1 + 1 = kc by omega] at this; rw [this, List.sum_append, List.sum_singleton]
    have hB_step : (Lb_.take (k₀ - (kc - 1))).sum = (Lb_.take kb).sum + Lb_[kb]'hkb_lt := by
      rw [show k₀ - (kc - 1) = kb + 1 by omega, List.take_succ_eq_append_getElem hkb_lt,
          List.sum_append, List.sum_singleton]
    have hxb := (hLb_p (Lb_[kb]'hkb_lt) (List.getElem_mem _)).2
    have hyc := (hLc_p (Lc_[kc - 1]'(by omega)) (List.getElem_mem _)).2
    have hC_sp' : (Lc_.take (kc - 1)).sum + (Lc_.drop (kc - 1)).sum = Lc_.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have htake_sum : 2 * (q - 4) + sq ≤ (Lb_.take kb).sum + (Lc_.take (kc - 1)).sum := by
      rcases hsq with rfl | ⟨rfl, hB3, hC3⟩
      · have hB1 := h4_list_sum_ge_mul (Lb_.take kb) (fun x hx => (hLb_p x (List.mem_of_mem_take hx)).1)
        have hC1 := h4_list_sum_ge_mul (Lc_.take (kc - 1)) (fun y hy => (hLc_p y (List.mem_of_mem_take hy)).1)
        rw [List.length_take, Nat.min_eq_left hkb_L] at hB1
        rw [List.length_take, Nat.min_eq_left (by omega : kc - 1 ≤ Lc_.length)] at hC1
        clear * - hB1 hC1 hlt_lo hkc_k0 hq4; dsimp only [kb, k₀] at *; omega
      · have hB1 := h4_list_sum_ge_mul (Lb_.take kb) (fun x hx => hB3 x (List.mem_of_mem_take hx))
        have hC1 := h4_list_sum_ge_mul (Lc_.take (kc - 1)) (fun y hy => hC3 y (List.mem_of_mem_take hy))
        rw [List.length_take, Nat.min_eq_left hkb_L] at hB1
        rw [List.length_take, Nat.min_eq_left (by omega : kc - 1 ≤ Lc_.length)] at hC1
        clear * - hB1 hC1 hlt_lo hkc_k0 hq4; dsimp only [kb, k₀] at *; omega
    have hB_perm' : ((Lb_.drop kb : Multiset ℕ) + (Lb_.take kb : Multiset ℕ)) = (Lb_ : Multiset ℕ) := by
      rw [add_comm, Multiset.coe_add, List.take_append_drop]
    have hC_perm' : ((Lc_.drop (kc - 1) : Multiset ℕ) + (Lc_.take (kc - 1) : Multiset ℕ)) = (Lc_ : Multiset ℕ) := by
      rw [add_comm, Multiset.coe_add, List.take_append_drop]
    exact h4_sub4_sw_exec_list_u3 (d := d) (f₀ := p) (f₁ := q) (sA := sA) (d₂ := d₂)
      (hW := hW) (pW := pW) (hV := hV) (pV := pV) (w₂ := w₂) (v₂ := v₂) (oW := oW) (oV := oV)
      (B₂' := B₂') (C₂' := C₂') (Lb_ := Lb_) (Lc_ := Lc_)
      (B₀ := Lb_.drop kb) (B₁ := Lb_.take kb) (C₀ := Lc_.drop (kc - 1)) (C₁ := Lc_.take (kc - 1))
      (by omega) hq4 hd_eq hd₂_lo hd₂_hi hB₂_s hC₂_s hc₂ ht₂ hhW3 hhV3 hhWV9
      (hoW.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, h2, fun y hy => h3 y (List.mem_of_mem_drop hy)⟩))))
      (hoV.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, h2, fun x hx => h3 x (List.mem_of_mem_drop hx)⟩))))
      (h3_ok.elim Or.inl (fun h => Or.inr (h.elim
        (fun hb => Or.inl (fun x hx => hb x (List.mem_of_mem_drop hx)))
        (fun hc => Or.inr (fun y hy => hc y (List.mem_of_mem_drop hy))))))
      hw₂_lt hv₂_lt hwv₂
      (fun x hx => (hLb_p x (List.mem_of_mem_drop hx)).1)
      (fun x hx => (hLb_p x (List.mem_of_mem_take hx)).1)
      (fun y hy => (hLc_p y (List.mem_of_mem_drop hy)).1)
      (fun y hy => (hLc_p y (List.mem_of_mem_take hy)).1)
      hB_perm' hC_perm'
      (by rw [List.length_drop, List.length_drop]
          clear * - hcard hkb_L hkc_L hlt_lo hkc_k0 hp7 hq4; dsimp only [kb, k₀] at *; omega)
      (by rw [List.length_take, List.length_take, Nat.min_eq_left hkb_L,
              Nat.min_eq_left (by omega : kc - 1 ≤ Lc_.length)]
          clear * - hlt_lo hkc_k0 hq4; dsimp only [kb, k₀] at *; omega)
      hB_tot hC_tot
      (by clear * - hB_sp hC_sp' hB_tot hC_tot hB₂_s hC₂_s hle hC_step hyc hcomp_hi hoW_b; omega)
      (by clear * - hB_sp hC_sp' hB_tot hC_tot hB₂_s hC₂_s hprev hB_step hxb hcomp_lo hoV_b; omega)
      (by clear * - hB_sp hB_tot hB₂_s htake_sum hprev hB_step hxb hcomp_B hoV_b hq4; omega)
      (by clear * - hC_sp' hC_tot hC₂_s htake_sum hle hC_step hyc hcomp_C hoW_b hq4; omega)

/-- Clean list-partition executor for `h4_M1_f3` when `4 ≤ w₁, w₂, v₁, v₂`, `9 ≤ w₁ + v₁`, `9 ≤ w₂ + v₂`. -/
private lemma h4_sub4_M1_exec_list_t2o2
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ o1W o1V : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hsA2 : 2 ≤ sA) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁) (hwv2 : 9 ≤ w₂ + v₂)
    (ho1W : (o1W = 3 ∧ 4 ≤ w₁) ∨ (o1W = 2 ∧ 5 ≤ w₁) ∨ (o1W = 2 ∧ 4 ≤ w₁ ∧ ∀ y ∈ C₀, 3 ≤ y))
    (ho1V : (o1V = 3 ∧ 4 ≤ v₁) ∨ (o1V = 2 ∧ 5 ≤ v₁) ∨ (o1V = 2 ∧ 4 ≤ v₁ ∧ ∀ x ∈ B₀, 3 ≤ x))
    (hB₀p : ∀ x ∈ B₀, 2 ≤ x) (hB₂p : ∀ x ∈ B₂, 2 ≤ x)
    (hC₀p : ∀ y ∈ C₀, 2 ≤ y) (hC₂p : ∀ y ∈ C₂, 2 ≤ y)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 3) (hc2 : B₂.length + C₂.length = f₂ - 2)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hne : w₁ + B₀.sum ≠ v₁ + C₀.sum)
    (hd0_W : C₀.sum ≤ B₀.sum + (w₁ - o1W)) (hd0_V : B₀.sum ≤ C₀.sum + (v₁ - o1V))
    (hd2_W : C₂.sum + 1 ≤ B₂.sum + (w₂ - 2)) (hd2_V : B₂.sum ≤ C₂.sum + 1 + (v₂ - 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB₀_ge := h4_list_sum_ge_mul B₀ hB₀p
  have hC₀_ge := h4_list_sum_ge_mul C₀ hC₀p
  have hB₂_ge := h4_list_sum_ge_mul B₂ hB₂p
  have hC₂_ge := h4_list_sum_ge_mul C₂ hC₂p
  have hsum0 : 2 * f₀ - 6 ≤ B₀.sum + C₀.sum := by clear * - hB₀_ge hC₀_ge hc0 hf₀; omega
  have hsum2 : 2 * f₂ - 3 ≤ B₂.sum + (C₂.sum + 1) := by clear * - hB₂_ge hC₂_ge hc2 hf₂; omega
  have hB_sp : B₀.sum + B₂.sum = Lb_.sum := by have := congrArg Multiset.sum hB_perm; simpa using this
  have hC_sp : C₀.sum + C₂.sum = Lc_.sum := by have := congrArg Multiset.sum hC_perm; simpa using this
  have hf0_W : f₀ ≤ B₀.sum + w₁ - 1 := by
    rcases ho1W with ⟨rfl, _⟩ | ⟨rfl, h5⟩ | ⟨rfl, _, hC3⟩
    · clear * - hsum0 hd0_W hw₁4 hf₀; omega
    · clear * - hsum0 hd0_W h5 hf₀; omega
    · by_cases hC0 : C₀.length = 0
      · have hCs0 : C₀.sum = 0 := by rw [List.length_eq_zero_iff.mp hC0]; rfl
        clear * - hCs0 hsum0 hw₁4 hf₀; omega
      · have hC_ge3 := h4_list_sum_ge_mul C₀ hC3
        clear * - hB₀_ge hC_ge3 hc0 hC0 hd0_W hw₁4 hf₀; omega
  have hf0_V : f₀ ≤ C₀.sum + v₁ - 1 := by
    rcases ho1V with ⟨rfl, _⟩ | ⟨rfl, h5⟩ | ⟨rfl, _, hB3⟩
    · clear * - hsum0 hd0_V hv₁4 hf₀; omega
    · clear * - hsum0 hd0_V h5 hf₀; omega
    · by_cases hB0 : B₀.length = 0
      · have hBs0 : B₀.sum = 0 := by rw [List.length_eq_zero_iff.mp hB0]; rfl
        clear * - hBs0 hsum0 hv₁4 hf₀; omega
      · have hB_ge3 := h4_list_sum_ge_mul B₀ hB3
        clear * - hB_ge3 hC₀_ge hc0 hB0 hd0_V hv₁4 hf₀; omega
  have hf2_W : f₂ ≤ B₂.sum + w₂ - 1 := by clear * - hsum2 hd2_W hw₂4 hf₂; omega
  have hf2_V : f₂ ≤ (C₂.sum + 1) + v₂ - 1 := by clear * - hsum2 hd2_V hv₂4 hf₂; omega
  have ho_ge2 : 2 ≤ o1W ∧ 2 ≤ o1V := by
    refine ⟨?_, ?_⟩ <;> [rcases ho1W with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩;
      rcases ho1V with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩] <;> omega
  have hres := h4_M1_f3 (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := w₁) (W₂ := w₂) (V₁ := v₁) (V₂ := v₂)
    (B₀ := (B₀ : Multiset ℕ)) (B₂ := (B₂ : Multiset ℕ))
    (C₀ := (C₀ : Multiset ℕ)) (C₂ := (C₂ : Multiset ℕ) + {1})
    hf₀ hf₂ hd_eq
    (fun x hx => by have := hB₀p x (Multiset.mem_coe.mp hx); omega)
    (fun x hx => by have := hB₂p x (Multiset.mem_coe.mp hx); omega)
    (fun y hy => by have := hC₀p y (Multiset.mem_coe.mp hy); omega)
    (fun y hy => (Multiset.mem_add.mp hy).elim
      (fun h => by have := hC₂p y (Multiset.mem_coe.mp h); omega)
      (fun h => by rw [Multiset.mem_singleton.mp h]))
    (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1))))
    (by simp; clear * - hc0 hf₀; omega)
    (by simp; clear * - hc2 hf₂; omega)
    (by simp; clear * - hB_tot hB_sp; omega)
    (by simp; clear * - hC_tot hC_sp; omega)
    (by simp; exact hne)
    rfl rfl rfl rfl
    (by simp only [Multiset.sum_coe]
        have hM := h4_sub4_M_eq B₀.sum C₀.sum
        clear * - hM hf0_W hf0_V hsum0 hd0_W hd0_V hw₁4 hv₁4 hwv1 ho_ge2; split_ifs at hM <;> omega)
    (by simp only [Multiset.sum_coe, Multiset.sum_add, Multiset.sum_singleton]
        have hM := h4_sub4_M_eq B₂.sum (C₂.sum + 1)
        clear * - hM hf2_W hf2_V hsum2 hd2_W hd2_V hw₂4 hv₂4 hwv2; split_ifs at hM <;> omega)
    (by simp only [Multiset.sum_coe, Multiset.sum_add, Multiset.sum_singleton]
        have hM0 := h4_sub4_M_eq B₀.sum C₀.sum
        have hM2 := h4_sub4_M_eq B₂.sum (C₂.sum + 1)
        have hB2_e : B₀.sum + B₂.sum + w₁ + w₂ = d := by omega
        have hC2_e : C₀.sum + (C₂.sum + 1) + v₁ + v₂ = d := by omega
        clear * - hM0 hM2 hB2_e hC2_e hsum0 hsum2 hd0_W hd0_V hd2_W hd2_V
          hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hwv2 ho_ge2 hsA2 hd_eq hf₀ hf₂
        split_ifs at hM0 hM2 <;> omega)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]; congr 1; exact Multiset.cons_swap _ _ _
  · rw [hfy, hB_perm]
  · rw [hfz]; simp only [Multiset.cons_inj_right]; rw [← add_assoc, hC_perm]

/-- Chain2Hub bridge helper for `h4_sub4_M1_dual` when `w₁ + B₀.sum = v₁ + C₀.sum`. -/
private lemma multiset_sum_ge_mul (s : Multiset ℕ) {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    m * s.card ≤ s.sum := by
  have := Multiset.card_nsmul_le_sum (s := s) (a := m) h
  simpa [smul_eq_mul, mul_comm] using this

private lemma multiset_sum_erase {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) :
    (s.erase x).sum + x = s.sum := by
  conv_rhs => rw [← Multiset.cons_erase hx]
  simp [add_comm]

private lemma multiset_card_erase {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) :
    (s.erase x).card + 1 = s.card := by
  conv_rhs => rw [← Multiset.cons_erase hx]
  simp

private lemma multiset_mem_erase_ge {s : Multiset ℕ} {x a : ℕ} {k : ℕ}
    (hp : ∀ u ∈ s, k ≤ u) (hu : a ∈ s.erase x) : k ≤ a :=
  hp a (Multiset.mem_of_mem_erase hu)

private lemma list_sum_eq_zero_of_len_zero {L : List ℕ} (h : L.length = 0) : L.sum = 0 := by
  rw [List.length_eq_zero_iff.mp h]; rfl

/-- Clean `M1_f3` wrapper with `f₀ ::ₘ f₂ ::ₘ 3` output and `M`-simplified bounds. -/
private lemma h4_sub4_m1_f3_wrap
    {d f₀ f₂ sA W₁ W₂ V₁ V₂ : ℕ} {B₀ B₂ C₀ C₂ : Multiset ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hB₀p : ∀ x ∈ B₀, 1 ≤ x) (hB₂p : ∀ x ∈ B₂, 1 ≤ x)
    (hC₀p : ∀ y ∈ C₀, 1 ≤ y) (hC₂p : ∀ y ∈ C₂, 1 ≤ y)
    (h1C : 1 ∈ C₂)
    (hc0 : B₀.card + C₀.card + 3 = f₀) (hc2 : B₂.card + C₂.card + 1 = f₂)
    (hB_sum : W₁ + W₂ + B₀.sum + B₂.sum = d) (hC_sum : V₁ + V₂ + C₀.sum + C₂.sum = d)
    (hne : W₁ + B₀.sum ≠ V₁ + C₀.sum)
    (h0_ok : max f₀ (if B₀.sum = C₀.sum then B₀.sum + 2 else max B₀.sum C₀.sum + 1) ≤
      min (min (B₀.sum + W₁ - 1) (C₀.sum + V₁ - 1)) ((B₀.sum + C₀.sum + W₁ + V₁ - 3) / 2))
    (h2_ok : max f₂ (if B₂.sum = C₂.sum then B₂.sum + 2 else max B₂.sum C₂.sum + 1) ≤
      min (min (B₂.sum + W₂ - 1) (C₂.sum + V₂ - 1)) ((B₂.sum + C₂.sum + W₂ + V₂ - 3) / 2))
    (hsum_ok : max f₀ (if B₀.sum = C₀.sum then B₀.sum + 2 else max B₀.sum C₀.sum + 1) +
      max f₂ (if B₂.sum = C₂.sum then B₂.sum + 2 else max B₂.sum C₂.sum + 1) + 3 ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (B₀ + B₂) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (C₀ + C₂) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hM0 := h4_sub4_M_eq B₀.sum C₀.sum
  have hM2 := h4_sub4_M_eq B₂.sum C₂.sum
  have hres := h4_M1_f3 (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := W₁) (W₂ := W₂) (V₁ := V₁) (V₂ := V₂)
    (B₀ := B₀) (B₂ := B₂) (C₀ := C₀) (C₂ := C₂)
    hf₀ hf₂ hd_eq hB₀p hB₂p hC₀p hC₂p (Or.inr h1C) hc0 hc2 hB_sum hC_sum hne rfl rfl rfl rfl
    (by clear * - hM0 h0_ok; split_ifs at hM0 h0_ok <;> omega)
    (by clear * - hM2 h2_ok; split_ifs at hM2 h2_ok <;> omega)
    (by clear * - hM0 hM2 hsum_ok; split_ifs at hM0 hM2 hsum_ok <;> omega)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hfx]; congr 1; exact Multiset.cons_swap _ _ _, hfy, hfz, hxyz, htr⟩

/-- Clean `h4_sub4_s1_at` wrapper with `M`-simplified sum bound. -/
private lemma h4_sub4_s1_wrap
    {d f₁ f₂ sA W₁ V₁ d₃ : ℕ} {B₁ B₂ B₃ C₁ C₂ C₃ : Multiset ℕ}
    (hf₁ : 4 ≤ f₁) (hf₂ : 4 ≤ f₂) (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hB₁p : ∀ x ∈ B₁, 1 ≤ x) (hB₂p : ∀ x ∈ B₂, 1 ≤ x)
    (hC₁p : ∀ y ∈ C₁, 1 ≤ y) (hC₂p : ∀ y ∈ C₂, 1 ≤ y) (h1C : 1 ∈ C₂)
    (hc1 : B₁.card + C₁.card + 3 = f₁) (hc2 : B₂.card + C₂.card + 1 = f₂) (hc3 : B₃.card + C₃.card = 2)
    (hB_sum : W₁ + B₁.sum + B₂.sum + B₃.sum = d) (hC_sum : V₁ + C₁.sum + C₂.sum + C₃.sum = d)
    (hd₃_3 : 3 ≤ d₃) (hd₃_b : B₃.sum + 1 ≤ d₃) (hd₃_c : C₃.sum + 1 ≤ d₃)
    (ht₃ : HasMultiTreeEdgeAt d₃ ((d₃ - B₃.sum) ::ₘ B₃) ((d₃ - C₃.sum) ::ₘ C₃) (d₃ - B₃.sum) (d₃ - C₃.sum))
    (hsum : max f₁ (if B₁.sum = C₁.sum then B₁.sum + 2 else max B₁.sum C₁.sum + 1) +
            max f₂ (if B₂.sum = C₂.sum then B₂.sum + 2 else max B₂.sum C₂.sum + 1) + d₃ ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ (B₁ + B₂ + B₃) ∧
      fullCycleType z = V₁ ::ₘ (C₁ + C₂ + C₃) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hM1 := h4_sub4_M_eq B₁.sum C₁.sum
  have hM2 := h4_sub4_M_eq B₂.sum C₂.sum
  exact h4_sub4_s1_at hf₁ hf₂ hd_eq hB₁p hB₂p hC₁p hC₂p h1C hc1 hc2 hc3 hB_sum hC_sum
    hd₃_3 hd₃_b hd₃_c ht₃ (by clear * - hM1 hM2 hsum; split_ifs at hM1 hM2 hsum <;> omega)

/-- Clean `h4_sub4_m1_c0` wrapper using `edgeAt_of_w_eq_one_no1` when `B₂.sum ≠ C₂.sum` and `hgcd`. -/
private lemma h4_sub4_m1_c0_hgcd_wrap
    {d f₀ f₂ sA W₁ W₂ V₁ V₂ : ℕ} {B₀ B₂ C₀ C₂ : Multiset ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hB₀p : ∀ x ∈ B₀, 1 ≤ x) (hB₂p : ∀ x ∈ B₂, 2 ≤ x)
    (hC₀p : ∀ y ∈ C₀, 1 ≤ y) (hC₂p : ∀ y ∈ C₂, 2 ≤ y)
    (hc0 : B₀.card + C₀.card + 3 = f₀) (hc2 : B₂.card + C₂.card + 1 = f₂)
    (hB_sum : W₁ + W₂ + B₀.sum + B₂.sum = d) (hC_sum : V₁ + V₂ + C₀.sum + C₂.sum = d)
    (hne : W₁ + B₀.sum ≠ V₁ + C₀.sum)
    (h0_ok : max f₀ (if B₀.sum = C₀.sum then B₀.sum + 2 else max B₀.sum C₀.sum + 1) ≤
      min (min (B₀.sum + W₁ - 1) (C₀.sum + V₁ - 1)) ((B₀.sum + C₀.sum + W₁ + V₁ - 3) / 2))
    (hB2_ne_C2 : B₂.sum ≠ C₂.sum)
    (hd₂_wb : max B₂.sum C₂.sum + 1 ≤ B₂.sum + W₂ - 1)
    (hd₂_vc : max B₂.sum C₂.sum + 1 ≤ C₂.sum + V₂ - 1)
    (hd₂_wv2 : 2 * (max B₂.sum C₂.sum + 1) ≤ B₂.sum + C₂.sum + W₂ + V₂ - 3)
    (hsum_ok : max f₀ (if B₀.sum = C₀.sum then B₀.sum + 2 else max B₀.sum C₀.sum + 1) +
      (max B₂.sum C₂.sum + 1) + 3 ≤ d)
    (hgcd : if C₂.sum < B₂.sum then (B₂ + ((B₂.sum - C₂.sum) ::ₘ C₂)).gcd * (B₂.card + C₂.card) ≤ B₂.sum
            else (C₂ + ((C₂.sum - B₂.sum) ::ₘ B₂)).gcd * (C₂.card + B₂.card) ≤ C₂.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (B₀ + B₂) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (C₀ + C₂) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB2_ge : 2 * B₂.card ≤ B₂.sum := multiset_sum_ge_mul B₂ hB₂p
  have hC2_ge : 2 * C₂.card ≤ C₂.sum := multiset_sum_ge_mul C₂ hC₂p
  set d₂ := max B₂.sum C₂.sum + 1
  have hd₂_f : f₂ ≤ d₂ := by clear * - hB2_ge hC2_ge hc2 hB2_ne_C2; dsimp only [d₂]; omega
  have ht₂ : HasMultiTreeEdgeAt d₂ ((d₂ - B₂.sum) ::ₘ B₂) ((d₂ - C₂.sum) ::ₘ C₂)
      (d₂ - B₂.sum) (d₂ - C₂.sum) := by
    by_cases hlt : C₂.sum < B₂.sum
    · have h1 : d₂ - B₂.sum = 1 := by dsimp only [d₂]; omega
      have h2 : d₂ - C₂.sum - 1 = B₂.sum - C₂.sum := by dsimp only [d₂]; omega
      have hBne : B₂ ≠ 0 := by intro h0; rw [h0, Multiset.sum_zero] at hlt; omega
      rw [h1]
      exact edgeAt_of_w_eq_one_no1 (by dsimp only [d₂]; omega) hBne
        (fun x hx => by have := hB₂p x hx; omega) (fun y hy => by have := hC₂p y hy; omega)
        (by dsimp only [d₂]; omega) (by dsimp only [d₂]; omega)
        (by rw [h2]; simp only [hlt, ↓reduceIte] at hgcd; dsimp only [d₂]; omega)
    · have hgt : B₂.sum < C₂.sum := by omega
      have h1 : d₂ - C₂.sum = 1 := by dsimp only [d₂]; omega
      have h2 : d₂ - B₂.sum - 1 = C₂.sum - B₂.sum := by dsimp only [d₂]; omega
      have hCne : C₂ ≠ 0 := by intro h0; rw [h0, Multiset.sum_zero] at hgt; omega
      apply edgeAt_symm; rw [h1]
      exact edgeAt_of_w_eq_one_no1 (by dsimp only [d₂]; omega) hCne
        (fun y hy => by have := hC₂p y hy; omega) (fun x hx => by have := hB₂p x hx; omega)
        (by dsimp only [d₂]; omega) (by dsimp only [d₂]; omega)
        (by rw [h2]; simp only [hlt, ↓reduceIte] at hgcd; dsimp only [d₂]; omega)
  have hM0 := h4_sub4_M_eq B₀.sum C₀.sum
  have hres := h4_sub4_m1_c0 hf₀ hf₂ hd_eq hB₀p (fun x hx => by have := hB₂p x hx; omega)
    hC₀p (fun y hy => by have := hC₂p y hy; omega) hc0 hc2 hB_sum hC_sum hne
    (by clear * - hM0 h0_ok; split_ifs at hM0 h0_ok <;> omega)
    hd₂_f (by dsimp only [d₂]; omega) (by dsimp only [d₂]; omega)
    hd₂_wb hd₂_vc (by dsimp only [d₂]; clear * - hB2_ne_C2; omega) hd₂_wv2 ht₂
    (by clear * - hM0 hsum_ok; dsimp only [d₂]; split_ifs at hM0 hsum_ok <;> omega)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hfx]; congr 1; exact Multiset.cons_swap _ _ _, hfy, hfz, hxyz, htr⟩

/-- Helper for `h4_sub4_M1_exec_c0_eq`: Case 1 (`∃ x ∈ B₂, y ∈ C₂, 6 ≤ x + y`). -/
private lemma h4_sub4_eq_tri3
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ xb yc : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁) (hwv2 : 9 ≤ w₂ + v₂)
    (hB₀p : ∀ x ∈ B₀, 3 ≤ x) (hB₂p : ∀ x ∈ B₂, 2 ≤ x)
    (hC₀p : ∀ y ∈ C₀, 3 ≤ y) (hC₂p : ∀ y ∈ C₂, 2 ≤ y)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1) (hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1)
    (heq : B₂.sum = C₂.sum) (hxb : xb ∈ B₂) (hyc : yc ∈ C₂) (hxy6 : 6 ≤ xb + yc) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsum_eq : w₁ + w₂ + B₀.sum = v₁ + v₂ + C₀.sum + 1 := by omega
  have hxb2 : 2 ≤ xb := hB₂p xb hxb
  have hyc2 : 2 ≤ yc := hC₂p yc hyc
  have hxb_m : xb ∈ (B₂ : Multiset ℕ) := Multiset.mem_coe.mpr hxb
  have hyc_m : yc ∈ (C₂ : Multiset ℕ) := Multiset.mem_coe.mpr hyc
  have hsB : ((B₂ : Multiset ℕ).erase xb).sum + xb = B₂.sum := by
    have := multiset_sum_erase hxb_m; simp only [Multiset.sum_coe] at this; exact this
  have hsC : ((C₂ : Multiset ℕ).erase yc).sum + yc = C₂.sum := by
    have := multiset_sum_erase hyc_m; simp only [Multiset.sum_coe] at this; exact this
  have hcB : ((B₂ : Multiset ℕ).erase xb).card + 1 = B₂.length := by
    have := multiset_card_erase hxb_m; simp only [Multiset.coe_card] at this; exact this
  have hcC : ((C₂ : Multiset ℕ).erase yc).card + 1 = C₂.length := by
    have := multiset_card_erase hyc_m; simp only [Multiset.coe_card] at this; exact this
  have hB2_ge_f2 : f₂ ≤ B₂.sum := by
    have h1 := multiset_sum_ge_mul ((B₂ : Multiset ℕ).erase xb)
      (fun u hu => multiset_mem_erase_ge (fun t ht => hB₂p t (Multiset.mem_coe.mp ht)) hu)
    have h2 := multiset_sum_ge_mul ((C₂ : Multiset ℕ).erase yc)
      (fun u hu => multiset_mem_erase_ge (fun t ht => hC₂p t (Multiset.mem_coe.mp ht)) hu)
    clear * - h1 h2 hsB hsC hcB hcC hc2 hxy6 heq; omega
  have hB_re : xb ::ₘ ((B₀ : Multiset ℕ) + (B₂ : Multiset ℕ).erase xb) = (Lb_ : Multiset ℕ) := by
    rw [← Multiset.add_cons, Multiset.cons_erase hxb_m, hB_perm]
  have hC_re : yc ::ₘ (((C₀ : Multiset ℕ) + {1}) + (C₂ : Multiset ℕ).erase yc) = (Lc_ : Multiset ℕ) + {1} := by
    rw [show ((C₀ : Multiset ℕ) + {1}) + (C₂ : Multiset ℕ).erase yc =
        ((C₀ : Multiset ℕ) + (C₂ : Multiset ℕ).erase yc) + {1} by abel]
    rw [← Multiset.cons_add, ← Multiset.add_cons, Multiset.cons_erase hyc_m, hC_perm]
  by_cases hy3 : 3 ≤ yc
  · have hres := h4_tri3_f3 (d := d) (f₁ := f₀) (f₂ := f₂) (sA := sA)
      (W₁ := w₁) (V₁ := v₁) (W₂ := xb) (V₂ := yc) (W₃ := w₂) (V₃ := v₂)
      (w₁₂ := w₂ - 1) (v₁₂ := v₂ - 2)
      (B₁' := (B₀ : Multiset ℕ)) (B₂' := (B₂ : Multiset ℕ).erase xb)
      (C₁' := (C₀ : Multiset ℕ) + {1}) (C₂' := (C₂ : Multiset ℕ).erase yc)
      hf₀ hf₂ hd_eq (by omega) (by omega) hxb2 hy3 (by omega) hxy6
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun x hx => by have := hB₀p x (Multiset.mem_coe.mp hx); omega)
      (fun x hx => by have := multiset_mem_erase_ge (fun u hu => hB₂p u (Multiset.mem_coe.mp hu)) hx; omega)
      (fun y hy => (Multiset.mem_add.mp hy).elim
        (fun h => by have := hC₀p y (Multiset.mem_coe.mp h); omega)
        (fun h => by rw [Multiset.mem_singleton.mp h]; omega))
      (fun y hy => by have := multiset_mem_erase_ge (fun u hu => hC₂p u (Multiset.mem_coe.mp hu)) hy; omega)
      (by simp; clear * - hc0 hf₀; omega) (by clear * - hcB hcC hc2 hf₂; omega)
      (by simp only [Multiset.sum_coe]; clear * - hB_tot hB_sp hsB; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_singleton]; clear * - hC_tot hC_sp hsC; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_singleton]; clear * - hsum_eq hw₁4 hw₂4 hv₁4 hv₂4; omega)
      (by simp only [Multiset.sum_coe]; clear * - hf0_W hw₁4 hw₂4; omega)
      (by simp only [Multiset.sum_coe]; clear * - hB_tot hB_sp hB2_ge_f2 hw₁4 hw₂4; omega)
      (Or.inl (Or.inr (by simp))) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, hfx, by rw [hfy, Multiset.cons_swap xb w₁, hB_re, Multiset.cons_swap w₂ w₁],
      by rw [hfz, Multiset.cons_swap yc v₁, hC_re, Multiset.cons_swap v₂ v₁], hxyz, htr⟩
  · have hres := realizable_swap_bc (h4_tri3_f3 (d := d) (f₁ := f₀) (f₂ := f₂) (sA := sA)
      (W₁ := v₁) (V₁ := w₁) (W₂ := yc) (V₂ := xb) (W₃ := v₂) (V₃ := w₂)
      (w₁₂ := v₂ - 1) (v₁₂ := w₂ - 2)
      (B₁' := (C₀ : Multiset ℕ) + {1}) (B₂' := (C₂ : Multiset ℕ).erase yc)
      (C₁' := (B₀ : Multiset ℕ)) (C₂' := (B₂ : Multiset ℕ).erase xb)
      hf₀ hf₂ hd_eq (by omega) (by omega) hyc2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun y hy => (Multiset.mem_add.mp hy).elim
        (fun h => by have := hC₀p y (Multiset.mem_coe.mp h); omega)
        (fun h => by rw [Multiset.mem_singleton.mp h]; omega))
      (fun y hy => by have := multiset_mem_erase_ge (fun u hu => hC₂p u (Multiset.mem_coe.mp hu)) hy; omega)
      (fun x hx => by have := hB₀p x (Multiset.mem_coe.mp hx); omega)
      (fun x hx => by have := multiset_mem_erase_ge (fun u hu => hB₂p u (Multiset.mem_coe.mp hu)) hx; omega)
      (by simp; clear * - hc0 hf₀; omega) (by clear * - hcB hcC hc2 hf₂; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_singleton]; clear * - hC_tot hC_sp hsC; omega)
      (by simp only [Multiset.sum_coe]; clear * - hB_tot hB_sp hsB; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_singleton]; clear * - hsum_eq hw₁4 hw₂4 hv₁4 hv₂4; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_singleton]; clear * - hf0_V hv₁4 hv₂4; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_singleton]; clear * - hC_tot hC_sp hB2_ge_f2 heq hv₁4 hv₂4; omega)
      (Or.inl (Or.inl (by simp))) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, hfx, by rw [hfy, Multiset.cons_swap xb w₁, hB_re, Multiset.cons_swap w₂ w₁],
      by rw [hfz, Multiset.cons_swap yc v₁, hC_re, Multiset.cons_swap v₂ v₁], hxyz, htr⟩

/-- Part 1 of `h4_sub4_M1_exec_c0_ge2`: `B₂.sum = C₂.sum` (and `f₀ ≤ (C₀.sum + 1) + v₁ - 1`). -/
private lemma h4_sub4_M1_exec_c0_eq
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ t : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁) (hwv2 : 9 ≤ w₂ + v₂)
    (hq4_w1 : f₀ = 4 → 5 ≤ w₁)
    (ht4 : 4 ≤ t) (hB₂t : ∀ x ∈ B₂, t ≤ x) (hC₂t : ∀ y ∈ C₂, y = t)
    (hB₀p : ∀ x ∈ B₀, 3 ≤ x) (hB₂p : ∀ x ∈ B₂, 2 ≤ x)
    (hC₀p : ∀ y ∈ C₀, 3 ≤ y) (hC₂p : ∀ y ∈ C₂, 2 ≤ y)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hd0_W : C₀.sum + 1 ≤ B₀.sum + (w₁ - 2))
    (hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1)
    (heq : B₂.sum = C₂.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB₀_ge := h4_list_sum_ge_mul B₀ hB₀p
  have hC₀_ge := h4_list_sum_ge_mul C₀ hC₀p
  have hB₂_ge := h4_list_sum_ge_mul B₂ hB₂p
  have hC₂_ge := h4_list_sum_ge_mul C₂ hC₂p
  have hB_sp : B₀.sum + B₂.sum = Lb_.sum := by have := congrArg Multiset.sum hB_perm; simpa using this
  have hC_sp : C₀.sum + C₂.sum = Lc_.sum := by have := congrArg Multiset.sum hC_perm; simpa using this
  have hB2_ne : B₂ ≠ [] := by
    intro h0; rw [h0] at heq hc2
    simp only [List.sum_nil, List.length_nil, zero_add] at heq hc2
    clear * - heq hc2 hC₂_ge hf₂; omega
  have hC2_ne : C₂ ≠ [] := by
    intro h0; rw [h0] at heq hc2
    simp only [List.sum_nil, List.length_nil, add_zero] at heq hc2
    clear * - heq hc2 hB₂_ge hf₂; omega
  have hf0_W : f₀ ≤ B₀.sum + w₁ - 1 := by
    by_cases h4 : f₀ = 4
    · have := hq4_w1 h4; clear * - this h4; omega
    · clear * - hB₀_ge hC₀_ge hc0 hd0_W hf₀ h4 hw₁4; omega
  rcases List.exists_mem_of_ne_nil B₂ hB2_ne with ⟨xb, hxb⟩
  rcases List.exists_mem_of_ne_nil C₂ hC2_ne with ⟨yc, hyc⟩
  have hxy6 : 6 ≤ xb + yc := by
    have hxb_t := hB₂t xb hxb; have hyc_t := hC₂t yc hyc; clear * - hxb_t hyc_t ht4; omega
  exact h4_sub4_eq_tri3 hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hwv2 hB₀p hB₂p hC₀p hC₂p
    hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp hf0_W hf0_V heq hxb hyc hxy6

-- =============================================================================
-- Part 3 core gcd & swap lemmas
-- =============================================================================

/-- If every element of `s` is positive and divisible by `g ≥ 2`, and `s.sum < 2 * g * s.card`,
    then `g ∈ s`. -/
private lemma h4_sub4_mem_of_dvd_sum_lt {s : Multiset ℕ} {g : ℕ}
    (hdvd : ∀ x ∈ s, g ∣ x) (hpos : ∀ x ∈ s, 0 < x) (hlt : s.sum < 2 * g * s.card) :
    g ∈ s := by
  by_contra hnot
  have hge : ∀ x ∈ s, 2 * g ≤ x := fun x hx => by
    rcases hdvd x hx with ⟨k, rfl⟩
    have h1 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · have := hpos 0 hx; omega
      · exact hkp
    have hne1 : k ≠ 1 := by intro hk; rw [hk, mul_one] at hx; exact hnot hx
    have h2 : 2 ≤ k := by omega
    have := Nat.mul_le_mul_left g h2
    linarith
  have hsum := multiset_sum_ge_mul s hge
  omega

/-- If `g' ∣ g`, `g' ∣ u`, `¬ g ∣ u`, and `1 ≤ u`, then either `g = 2 * g' ∧ g' ≤ u` or `3 * g' ≤ g`. -/
private lemma h4_sub4_gcd_div_cases {g g' u : ℕ} (hg2 : 2 ≤ g) (hu : 1 ≤ u)
    (hd1 : g' ∣ g) (hd2 : g' ∣ u) (hnd : ¬ g ∣ u) :
    (g = 2 * g' ∧ g' ≤ u) ∨ 3 * g' ≤ g := by
  rcases hd1 with ⟨k, hk⟩
  have hg'_pos : 0 < g' := by
    rcases Nat.eq_zero_or_pos g' with rfl | hp
    · simp at hk; omega
    · exact hp
  have hk2 : 2 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · simp at hk; omega
    · by_cases hk1 : k = 1
      · rw [hk1, mul_one] at hk; rw [← hk] at hd2; exact absurd hd2 hnd
      · omega
  by_cases hk2_eq : k = 2
  · left
    refine ⟨by rw [hk, hk2_eq, mul_comm], dvd_le_of_pos (by omega) hd2⟩
  · right
    have hk3 : 3 ≤ k := by omega
    have := Nat.mul_le_mul_left g' hk3
    omega

/-- In `¬ hgcd`, any single-element erase from `B₂ + C₂` still contains `g`. -/
private lemma h4_sub4_p3_swW_hgcd
    {g Wb x : ℕ} {B₂ C₂ : List ℕ}
    (hg2 : 2 ≤ g) (hWb4 : 4 ≤ Wb) (hnd : ¬ g ∣ Wb)
    (hN3 : 3 ≤ B₂.length + C₂.length)
    (hx_m : x ∈ (B₂ : Multiset ℕ))
    (hg_in : g ∈ (B₂ : Multiset ℕ).erase x + (C₂ : Multiset ℕ))
    (hbound : g * (B₂.length + C₂.length) ≤ 2 * C₂.sum ∨
      (x = g ∧ g * (B₂.length + C₂.length + 1) ≤ 2 * B₂.sum)) :
    let B₂' : Multiset ℕ := Wb ::ₘ (B₂ : Multiset ℕ).erase x
    let C₂' : Multiset ℕ := (C₂ : Multiset ℕ)
    if C₂'.sum < B₂'.sum then (B₂' + ((B₂'.sum - C₂'.sum) ::ₘ C₂')).gcd * (B₂'.card + C₂'.card) ≤ B₂'.sum
    else (C₂' + ((C₂'.sum - B₂'.sum) ::ₘ B₂')).gcd * (C₂'.card + B₂'.card) ≤ C₂'.sum := by
  intro B₂' C₂'
  have hsB : ((B₂ : Multiset ℕ).erase x).sum + x = B₂.sum := by
    have := multiset_sum_erase hx_m; simp only [Multiset.sum_coe] at this; exact this
  have hcB : ((B₂ : Multiset ℕ).erase x).card + 1 = B₂.length := by
    have := multiset_card_erase hx_m; simp only [Multiset.coe_card] at this; exact this
  have hcard : B₂'.card + C₂'.card = B₂.length + C₂.length := by
    dsimp only [B₂', C₂']; simp only [Multiset.card_cons, Multiset.coe_card]; omega
  have hB's : B₂'.sum + x = Wb + B₂.sum := by
    dsimp only [B₂']; simp only [Multiset.sum_cons]; omega
  have hC's : C₂'.sum = C₂.sum := by dsimp only [C₂']; simp only [Multiset.sum_coe]
  have hmem_Wb : Wb ∈ B₂' := Multiset.mem_cons_self _ _
  have hmem_g : g ∈ B₂' + C₂' := by
    rcases Multiset.mem_add.mp hg_in with h | h
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
    · exact Multiset.mem_add.mpr (Or.inr h)
  have hmain : ∀ g' : ℕ, g' ∣ g → g' ∣ Wb → g' * (B₂.length + C₂.length) ≤ max B₂'.sum C₂'.sum := by
    intro g' hd1 hd2
    rcases h4_sub4_gcd_div_cases hg2 (by omega) hd1 hd2 hnd with ⟨hg_eq, hgle⟩ | hg3
    · rcases hbound with hC | ⟨hxg, hB⟩
      · have h1 : 2 * (g' * (B₂.length + C₂.length)) ≤ 2 * C₂'.sum := by
          rw [hC's]; rw [hg_eq] at hC
          have : 2 * (g' * (B₂.length + C₂.length)) = 2 * g' * (B₂.length + C₂.length) := by ring
          omega
        omega
      · have h1 : 2 * B₂'.sum ≥ 2 * B₂.sum - 2 * g' := by omega
        have h2 : g * (B₂.length + C₂.length + 1) = 2 * g' * (B₂.length + C₂.length) + 2 * g' := by
          rw [hg_eq]; ring
        have h3 : 2 * (g' * (B₂.length + C₂.length)) ≤ 2 * B₂'.sum := by
          have hmul : 2 * (g' * (B₂.length + C₂.length)) = 2 * g' * (B₂.length + C₂.length) := by ring
          clear * - hB h1 h2 hmul; omega
        omega
    · rcases hbound with hC | ⟨hxg, hB⟩
      · have h1 : 3 * (g' * (B₂.length + C₂.length)) ≤ 2 * C₂'.sum := by
          rw [hC's]
          have hmul : 3 * (g' * (B₂.length + C₂.length)) = 3 * g' * (B₂.length + C₂.length) := by ring
          have hle := Nat.mul_le_mul_right (B₂.length + C₂.length) hg3
          clear * - hC hmul hle; omega
        omega
      · have h1 : 2 * B₂'.sum + 2 * g ≥ 2 * B₂.sum := by omega
        have h2 : g * (B₂.length + C₂.length - 1) ≤ 2 * B₂'.sum := by
          have : g * (B₂.length + C₂.length + 1) = g * (B₂.length + C₂.length - 1) + 2 * g := by
            have : B₂.length + C₂.length + 1 = (B₂.length + C₂.length - 1) + 2 := by omega
            rw [this, Nat.mul_add]; ring
          omega
        have h3 : 3 * g' * (B₂.length + C₂.length - 1) ≤ g * (B₂.length + C₂.length - 1) :=
          Nat.mul_le_mul_right _ hg3
        have h4 : 2 * g' * (B₂.length + C₂.length) ≤ 3 * g' * (B₂.length + C₂.length - 1) := by
          have : 2 * (B₂.length + C₂.length) ≤ 3 * (B₂.length + C₂.length - 1) := by omega
          calc 2 * g' * (B₂.length + C₂.length) = g' * (2 * (B₂.length + C₂.length)) := by ring
            _ ≤ g' * (3 * (B₂.length + C₂.length - 1)) := Nat.mul_le_mul_left g' this
            _ = 3 * g' * (B₂.length + C₂.length - 1) := by ring
        have h5 : 2 * (g' * (B₂.length + C₂.length)) ≤ 2 * B₂'.sum := by
          have : 2 * (g' * (B₂.length + C₂.length)) = 2 * g' * (B₂.length + C₂.length) := by ring
          omega
        omega
  split_ifs with hlt
  · set g' := (B₂' + ((B₂'.sum - C₂'.sum) ::ₘ C₂')).gcd
    have hd1 : g' ∣ g := Multiset.gcd_dvd (by
      rcases Multiset.mem_add.mp hmem_g with h | h
      · exact Multiset.mem_add.mpr (Or.inl h)
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
    have hd2 : g' ∣ Wb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hmem_Wb))
    have := hmain g' hd1 hd2
    rw [hcard]; omega
  · set g' := (C₂' + ((C₂'.sum - B₂'.sum) ::ₘ B₂')).gcd
    have hd1 : g' ∣ g := Multiset.gcd_dvd (by
      rcases Multiset.mem_add.mp hmem_g with h | h
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h))
      · exact Multiset.mem_add.mpr (Or.inl h))
    have hd2 : g' ∣ Wb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hmem_Wb)))
    have := hmain g' hd1 hd2
    rw [add_comm C₂'.card B₂'.card, hcard]; omega

/-- Symmetric unconditional `hgcd` proof when swapping `Vb ↔ y` (with `¬ g ∣ Vb`) into `C₂' = Vb ::ₘ C₂.erase y`. -/
private lemma h4_sub4_p3_swV_hgcd
    {g Vb y : ℕ} {B₂ C₂ : List ℕ}
    (hg2 : 2 ≤ g) (hVb4 : 4 ≤ Vb) (hnd : ¬ g ∣ Vb)
    (hN3 : 3 ≤ B₂.length + C₂.length)
    (hy_m : y ∈ (C₂ : Multiset ℕ))
    (hg_in : g ∈ (B₂ : Multiset ℕ) + (C₂ : Multiset ℕ).erase y)
    (hbound : g * (B₂.length + C₂.length) ≤ 2 * B₂.sum ∨
      (y = g ∧ g * (B₂.length + C₂.length + 1) ≤ 2 * C₂.sum)) :
    let B₂' : Multiset ℕ := (B₂ : Multiset ℕ)
    let C₂' : Multiset ℕ := Vb ::ₘ (C₂ : Multiset ℕ).erase y
    if C₂'.sum < B₂'.sum then (B₂' + ((B₂'.sum - C₂'.sum) ::ₘ C₂')).gcd * (B₂'.card + C₂'.card) ≤ B₂'.sum
    else (C₂' + ((C₂'.sum - B₂'.sum) ::ₘ B₂')).gcd * (C₂'.card + B₂'.card) ≤ C₂'.sum := by
  have h := h4_sub4_p3_swW_hgcd (g := g) (Wb := Vb) (x := y) (B₂ := C₂) (C₂ := B₂)
    hg2 hVb4 hnd (by omega) hy_m (by rwa [add_comm]) (by rwa [add_comm C₂.length B₂.length])
  dsimp only at h ⊢
  by_cases hlt : (Vb ::ₘ (C₂ : Multiset ℕ).erase y).sum < (B₂ : Multiset ℕ).sum
  · have hnot : ¬ (B₂ : Multiset ℕ).sum < (Vb ::ₘ (C₂ : Multiset ℕ).erase y).sum := by omega
    simp only [hlt, ↓reduceIte]
    simp only [hnot, ↓reduceIte] at h
    exact h
  · by_cases hlt2 : (B₂ : Multiset ℕ).sum < (Vb ::ₘ (C₂ : Multiset ℕ).erase y).sum
    · simp only [hlt, ↓reduceIte]
      simp only [hlt2, ↓reduceIte] at h
      exact h
    · have heq : (B₂ : Multiset ℕ).sum = (Vb ::ₘ (C₂ : Multiset ℕ).erase y).sum := by omega
      simp only [hlt, ↓reduceIte]
      simp only [hlt2, ↓reduceIte] at h
      have hsub1 : (Vb ::ₘ (C₂ : Multiset ℕ).erase y).sum - (B₂ : Multiset ℕ).sum = 0 := by omega
      have hsub2 : (B₂ : Multiset ℕ).sum - (Vb ::ₘ (C₂ : Multiset ℕ).erase y).sum = 0 := by omega
      rw [hsub1]; rw [hsub2, heq] at h
      have hgcd_eq : ((Vb ::ₘ (C₂ : Multiset ℕ).erase y) + 0 ::ₘ (B₂ : Multiset ℕ)).gcd =
          ((B₂ : Multiset ℕ) + 0 ::ₘ (Vb ::ₘ (C₂ : Multiset ℕ).erase y)).gcd := by
        congr 1; rw [Multiset.add_cons, Multiset.add_cons]; congr 1; exact add_comm _ _
      rw [hgcd_eq, add_comm (Vb ::ₘ (C₂ : Multiset ℕ).erase y).card]; exact h

-- =============================================================================
-- Part 3 move wrappers (all zero-heartbeat, no erase terms exposed to callers)
-- =============================================================================

/-- Part 3 move: `M1_B(x)` moving `x ∈ B₂` to `B₀` and `1` to `C₂`, arbitrary hub swap. -/
private lemma h4_sub4_p3_M1_B
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ Wa Wb Va Vb x : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hx_m : x ∈ (B₂ : Multiset ℕ))
    (hW : ({Wa, Wb} : Multiset ℕ) = {w₁, w₂}) (hV : ({Va, Vb} : Multiset ℕ) = {v₁, v₂})
    (hne' : Wa + (B₀.sum + x) ≠ Va + C₀.sum)
    (h0' : max f₀ (if B₀.sum + x = C₀.sum then B₀.sum + x + 2 else max (B₀.sum + x) C₀.sum + 1) ≤
      min (min (B₀.sum + x + Wa - 1) (C₀.sum + Va - 1)) ((B₀.sum + x + C₀.sum + Wa + Va - 3) / 2))
    (h2' : max f₂ (if B₂.sum - x = C₂.sum + 1 then B₂.sum - x + 2 else max (B₂.sum - x) (C₂.sum + 1) + 1) ≤
      min (min (B₂.sum - x + Wb - 1) (C₂.sum + 1 + Vb - 1)) ((B₂.sum - x + (C₂.sum + 1) + Wb + Vb - 3) / 2))
    (hsum' : max f₀ (if B₀.sum + x = C₀.sum then B₀.sum + x + 2 else max (B₀.sum + x) C₀.sum + 1) +
      max f₂ (if B₂.sum - x = C₂.sum + 1 then B₂.sum - x + 2 else max (B₂.sum - x) (C₂.sum + 1) + 1) + 3 ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hx2 : 2 ≤ x := hB₂p x (Multiset.mem_coe.mp hx_m)
  have hWs : Wa + Wb = w₁ + w₂ := by have := congrArg Multiset.sum hW; simpa using this
  have hVs : Va + Vb = v₁ + v₂ := by have := congrArg Multiset.sum hV; simpa using this
  have hsB : ((B₂ : Multiset ℕ).erase x).sum + x = B₂.sum := by
    have := multiset_sum_erase hx_m; simp only [Multiset.sum_coe] at this; exact this
  have hcB : ((B₂ : Multiset ℕ).erase x).card + 1 = B₂.length := by
    have := multiset_card_erase hx_m; simp only [Multiset.coe_card] at this; exact this
  have hsB0 : (x ::ₘ (B₀ : Multiset ℕ)).sum = B₀.sum + x := by simp only [Multiset.sum_cons, Multiset.sum_coe]; omega
  have hsB2 : ((B₂ : Multiset ℕ).erase x).sum = B₂.sum - x := by omega
  have hsC2 : (1 ::ₘ (C₂ : Multiset ℕ)).sum = C₂.sum + 1 := by simp only [Multiset.sum_cons, Multiset.sum_coe]; omega
  have hres := h4_sub4_m1_f3_wrap (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := Wa) (W₂ := Wb) (V₁ := Va) (V₂ := Vb)
    (B₀ := x ::ₘ (B₀ : Multiset ℕ)) (B₂ := (B₂ : Multiset ℕ).erase x)
    (C₀ := (C₀ : Multiset ℕ)) (C₂ := 1 ::ₘ (C₂ : Multiset ℕ))
    hf₀ hf₂ hd_eq
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega) (fun h => by have := hB₀p u (Multiset.mem_coe.mp h); omega))
    (fun u hu => by have := multiset_mem_erase_ge (fun t ht => hB₂p t (Multiset.mem_coe.mp ht)) hu; omega)
    (fun u hu => by have := hC₀p u (Multiset.mem_coe.mp hu); omega)
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega) (fun h => by have := hC₂p u (Multiset.mem_coe.mp h); omega))
    (Multiset.mem_cons_self 1 _)
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hc0 hf₀; omega)
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hcB hc2; omega)
    (by rw [hsB0, hsB2]; omega)
    (by simp only [Multiset.sum_coe]; rw [hsC2]; omega)
    (by rw [hsB0]; simp only [Multiset.sum_coe]; exact hne')
    (by rw [hsB0]; simp only [Multiset.sum_coe]; exact h0')
    (by rw [hsB2, hsC2]; exact h2')
    (by rw [hsB0, hsB2, hsC2]; simp only [Multiset.sum_coe]; exact hsum')
  rcases hres with ⟨p, q, r, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨p, q, r, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show x ::ₘ (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ).erase x = (Lb_ : Multiset ℕ) by
        rw [Multiset.cons_add, ← Multiset.add_cons, Multiset.cons_erase hx_m, hB_perm]]
    have : Wa ::ₘ Wb ::ₘ (Lb_ : Multiset ℕ) = ({Wa, Wb} : Multiset ℕ) + (Lb_ : Multiset ℕ) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hW, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  · rw [hfz, show (C₀ : Multiset ℕ) + 1 ::ₘ (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ) + {1} by
        rw [Multiset.add_cons, hC_perm, multiset_add_singleton]]
    have : Va ::ₘ Vb ::ₘ ((Lc_ : Multiset ℕ) + {1}) = ({Va, Vb} : Multiset ℕ) + ((Lc_ : Multiset ℕ) + {1}) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hV, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- Part 3 move: `M1_C(y)` moving `y ∈ C₂` to `C₀` and `1` to `C₂`, arbitrary hub swap. -/
private lemma h4_sub4_p3_M1_C
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ Wa Wb Va Vb y : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hy_m : y ∈ (C₂ : Multiset ℕ))
    (hW : ({Wa, Wb} : Multiset ℕ) = {w₁, w₂}) (hV : ({Va, Vb} : Multiset ℕ) = {v₁, v₂})
    (hne' : Wa + B₀.sum ≠ Va + (C₀.sum + y))
    (h0' : max f₀ (if B₀.sum = C₀.sum + y then B₀.sum + 2 else max B₀.sum (C₀.sum + y) + 1) ≤
      min (min (B₀.sum + Wa - 1) (C₀.sum + y + Va - 1)) ((B₀.sum + (C₀.sum + y) + Wa + Va - 3) / 2))
    (h2' : max f₂ (if B₂.sum = C₂.sum - y + 1 then B₂.sum + 2 else max B₂.sum (C₂.sum - y + 1) + 1) ≤
      min (min (B₂.sum + Wb - 1) (C₂.sum - y + 1 + Vb - 1)) ((B₂.sum + (C₂.sum - y + 1) + Wb + Vb - 3) / 2))
    (hsum' : max f₀ (if B₀.sum = C₀.sum + y then B₀.sum + 2 else max B₀.sum (C₀.sum + y) + 1) +
      max f₂ (if B₂.sum = C₂.sum - y + 1 then B₂.sum + 2 else max B₂.sum (C₂.sum - y + 1) + 1) + 3 ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hy2 : 2 ≤ y := hC₂p y (Multiset.mem_coe.mp hy_m)
  have hWs : Wa + Wb = w₁ + w₂ := by have := congrArg Multiset.sum hW; simpa using this
  have hVs : Va + Vb = v₁ + v₂ := by have := congrArg Multiset.sum hV; simpa using this
  have hsC : ((C₂ : Multiset ℕ).erase y).sum + y = C₂.sum := by
    have := multiset_sum_erase hy_m; simp only [Multiset.sum_coe] at this; exact this
  have hcC : ((C₂ : Multiset ℕ).erase y).card + 1 = C₂.length := by
    have := multiset_card_erase hy_m; simp only [Multiset.coe_card] at this; exact this
  have hsC0 : (y ::ₘ (C₀ : Multiset ℕ)).sum = C₀.sum + y := by simp only [Multiset.sum_cons, Multiset.sum_coe]; omega
  have hsC2 : (1 ::ₘ (C₂ : Multiset ℕ).erase y).sum = C₂.sum - y + 1 := by simp only [Multiset.sum_cons]; omega
  have hres := h4_sub4_m1_f3_wrap (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := Wa) (W₂ := Wb) (V₁ := Va) (V₂ := Vb)
    (B₀ := (B₀ : Multiset ℕ)) (B₂ := (B₂ : Multiset ℕ))
    (C₀ := y ::ₘ (C₀ : Multiset ℕ)) (C₂ := 1 ::ₘ (C₂ : Multiset ℕ).erase y)
    hf₀ hf₂ hd_eq
    (fun u hu => by have := hB₀p u (Multiset.mem_coe.mp hu); omega)
    (fun u hu => by have := hB₂p u (Multiset.mem_coe.mp hu); omega)
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega) (fun h => by have := hC₀p u (Multiset.mem_coe.mp h); omega))
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega)
      (fun h => by have := multiset_mem_erase_ge (fun t ht => hC₂p t (Multiset.mem_coe.mp ht)) h; omega))
    (Multiset.mem_cons_self 1 _)
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hc0 hf₀; omega)
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hcC hc2; omega)
    (by simp only [Multiset.sum_coe]; omega)
    (by rw [hsC0, hsC2]; omega)
    (by rw [hsC0]; simp only [Multiset.sum_coe]; exact hne')
    (by rw [hsC0]; simp only [Multiset.sum_coe]; exact h0')
    (by rw [hsC2]; simp only [Multiset.sum_coe]; exact h2')
    (by rw [hsC0, hsC2]; simp only [Multiset.sum_coe]; exact hsum')
  rcases hres with ⟨p, q, r, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨p, q, r, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, hB_perm]
    have : Wa ::ₘ Wb ::ₘ (Lb_ : Multiset ℕ) = ({Wa, Wb} : Multiset ℕ) + (Lb_ : Multiset ℕ) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hW, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  · rw [hfz, show y ::ₘ (C₀ : Multiset ℕ) + 1 ::ₘ (C₂ : Multiset ℕ).erase y = (Lc_ : Multiset ℕ) + {1} by
        rw [show y ::ₘ (C₀ : Multiset ℕ) + 1 ::ₘ (C₂ : Multiset ℕ).erase y =
            1 ::ₘ ((C₀ : Multiset ℕ) + (y ::ₘ (C₂ : Multiset ℕ).erase y)) by
              simp only [Multiset.cons_add, Multiset.add_cons]]
        rw [Multiset.cons_erase hy_m, hC_perm, multiset_add_singleton]]
    have : Va ::ₘ Vb ::ₘ ((Lc_ : Multiset ℕ) + {1}) = ({Va, Vb} : Multiset ℕ) + ((Lc_ : Multiset ℕ) + {1}) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hV, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- Part 3 move: `promC` (`M1_B(x)` with V-hub `Vc` dropped into `C₂` and `y ∈ C₂` promoted). -/
private lemma h4_sub4_p3_swW
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ Wa Wb Va Vb g x : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hg2 : 2 ≤ g) (hWb4 : 4 ≤ Wb) (hnd : ¬ g ∣ Wb)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hx_m : x ∈ (B₂ : Multiset ℕ))
    (hg_in : g ∈ (B₂ : Multiset ℕ).erase x + (C₂ : Multiset ℕ))
    (hbound : g * (B₂.length + C₂.length) ≤ 2 * C₂.sum ∨
      (x = g ∧ g * (B₂.length + C₂.length + 1) ≤ 2 * B₂.sum))
    (hW : ({Wa, Wb} : Multiset ℕ) = {w₁, w₂}) (hV : ({Va, Vb} : Multiset ℕ) = {v₁, v₂})
    (hne' : Wa + B₀.sum ≠ Va + (C₀.sum + 1))
    (h0' : max f₀ (if B₀.sum = C₀.sum + 1 then B₀.sum + 2 else max B₀.sum (C₀.sum + 1) + 1) ≤
      min (min (B₀.sum + Wa - 1) (C₀.sum + 1 + Va - 1)) ((B₀.sum + (C₀.sum + 1) + Wa + Va - 3) / 2))
    (hB2ne : B₂.sum - x + Wb ≠ C₂.sum)
    (hwb : max (B₂.sum - x + Wb) C₂.sum + 1 ≤ B₂.sum - x + Wb + x - 1)
    (hvc : max (B₂.sum - x + Wb) C₂.sum + 1 ≤ C₂.sum + Vb - 1)
    (hwv2 : 2 * (max (B₂.sum - x + Wb) C₂.sum + 1) ≤ B₂.sum - x + Wb + C₂.sum + x + Vb - 3)
    (hsum' : max f₀ (if B₀.sum = C₀.sum + 1 then B₀.sum + 2 else max B₀.sum (C₀.sum + 1) + 1) +
      (max (B₂.sum - x + Wb) C₂.sum + 1) + 3 ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hWs : Wa + Wb = w₁ + w₂ := by have := congrArg Multiset.sum hW; simpa using this
  have hVs : Va + Vb = v₁ + v₂ := by have := congrArg Multiset.sum hV; simpa using this
  have hsB : ((B₂ : Multiset ℕ).erase x).sum + x = B₂.sum := by
    have := multiset_sum_erase hx_m; simp only [Multiset.sum_coe] at this; exact this
  have hcB : ((B₂ : Multiset ℕ).erase x).card + 1 = B₂.length := by
    have := multiset_card_erase hx_m; simp only [Multiset.coe_card] at this; exact this
  have hsB2 : (Wb ::ₘ (B₂ : Multiset ℕ).erase x).sum = B₂.sum - x + Wb := by simp only [Multiset.sum_cons]; omega
  have hsC0 : (1 ::ₘ (C₀ : Multiset ℕ)).sum = C₀.sum + 1 := by simp only [Multiset.sum_cons, Multiset.sum_coe]; omega
  have hgcd := h4_sub4_p3_swW_hgcd hg2 hWb4 hnd (by omega) hx_m hg_in hbound
  have hres := h4_sub4_m1_c0_hgcd_wrap (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := Wa) (W₂ := x) (V₁ := Va) (V₂ := Vb)
    (B₀ := (B₀ : Multiset ℕ)) (B₂ := Wb ::ₘ (B₂ : Multiset ℕ).erase x)
    (C₀ := 1 ::ₘ (C₀ : Multiset ℕ)) (C₂ := (C₂ : Multiset ℕ))
    hf₀ hf₂ hd_eq
    (fun u hu => by have := hB₀p u (Multiset.mem_coe.mp hu); omega)
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega)
      (fun h => multiset_mem_erase_ge (fun t ht => hB₂p t (Multiset.mem_coe.mp ht)) h))
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega) (fun h => by have := hC₀p u (Multiset.mem_coe.mp h); omega))
    (fun u hu => hC₂p u (Multiset.mem_coe.mp hu))
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hc0 hf₀; omega)
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hcB hc2; omega)
    (by rw [hsB2]; simp only [Multiset.sum_coe]; omega)
    (by rw [hsC0]; simp only [Multiset.sum_coe]; omega)
    (by rw [hsC0]; simp only [Multiset.sum_coe]; exact hne')
    (by rw [hsC0]; simp only [Multiset.sum_coe]; exact h0')
    (by rw [hsB2]; simp only [Multiset.sum_coe]; exact hB2ne)
    (by rw [hsB2]; simp only [Multiset.sum_coe]; exact hwb)
    (by rw [hsB2]; simp only [Multiset.sum_coe]; exact hvc)
    (by rw [hsB2]; simp only [Multiset.sum_coe]; exact hwv2)
    (by rw [hsB2, hsC0]; simp only [Multiset.sum_coe]; exact hsum')
    hgcd
  rcases hres with ⟨p, q, r, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨p, q, r, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, Multiset.add_cons, Multiset.cons_swap x Wb, ← Multiset.add_cons, Multiset.cons_erase hx_m, hB_perm]
    have : Wa ::ₘ Wb ::ₘ (Lb_ : Multiset ℕ) = ({Wa, Wb} : Multiset ℕ) + (Lb_ : Multiset ℕ) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hW, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  · rw [hfz, Multiset.cons_add, hC_perm,
        show 1 ::ₘ (Lc_ : Multiset ℕ) = (Lc_ : Multiset ℕ) + {1} from (multiset_add_singleton _ 1).symm]
    have : Va ::ₘ Vb ::ₘ ((Lc_ : Multiset ℕ) + {1}) = ({Va, Vb} : Multiset ℕ) + ((Lc_ : Multiset ℕ) + {1}) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hV, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- Part 3 move: `swV` swapping `Vb ↔ y ∈ C₂` (`¬ g ∣ Vb`), calling `h4_sub4_m1_c0_hgcd_wrap`. -/
private lemma h4_sub4_p3_swV
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ Wa Wb Va Vb g y : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hg2 : 2 ≤ g) (hVb4 : 4 ≤ Vb) (hnd : ¬ g ∣ Vb)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hy_m : y ∈ (C₂ : Multiset ℕ))
    (hg_in : g ∈ (B₂ : Multiset ℕ) + (C₂ : Multiset ℕ).erase y)
    (hbound : g * (B₂.length + C₂.length) ≤ 2 * B₂.sum ∨
      (y = g ∧ g * (B₂.length + C₂.length + 1) ≤ 2 * C₂.sum))
    (hW : ({Wa, Wb} : Multiset ℕ) = {w₁, w₂}) (hV : ({Va, Vb} : Multiset ℕ) = {v₁, v₂})
    (hne' : Wa + B₀.sum ≠ Va + (C₀.sum + 1))
    (h0' : max f₀ (if B₀.sum = C₀.sum + 1 then B₀.sum + 2 else max B₀.sum (C₀.sum + 1) + 1) ≤
      min (min (B₀.sum + Wa - 1) (C₀.sum + 1 + Va - 1)) ((B₀.sum + (C₀.sum + 1) + Wa + Va - 3) / 2))
    (hB2ne : B₂.sum ≠ C₂.sum - y + Vb)
    (hwb : max B₂.sum (C₂.sum - y + Vb) + 1 ≤ B₂.sum + Wb - 1)
    (hvc : max B₂.sum (C₂.sum - y + Vb) + 1 ≤ C₂.sum - y + Vb + y - 1)
    (hwv2 : 2 * (max B₂.sum (C₂.sum - y + Vb) + 1) ≤ B₂.sum + (C₂.sum - y + Vb) + Wb + y - 3)
    (hsum' : max f₀ (if B₀.sum = C₀.sum + 1 then B₀.sum + 2 else max B₀.sum (C₀.sum + 1) + 1) +
      (max B₂.sum (C₂.sum - y + Vb) + 1) + 3 ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hWs : Wa + Wb = w₁ + w₂ := by have := congrArg Multiset.sum hW; simpa using this
  have hVs : Va + Vb = v₁ + v₂ := by have := congrArg Multiset.sum hV; simpa using this
  have hsC : ((C₂ : Multiset ℕ).erase y).sum + y = C₂.sum := by
    have := multiset_sum_erase hy_m; simp only [Multiset.sum_coe] at this; exact this
  have hcC : ((C₂ : Multiset ℕ).erase y).card + 1 = C₂.length := by
    have := multiset_card_erase hy_m; simp only [Multiset.coe_card] at this; exact this
  have hsC2 : (Vb ::ₘ (C₂ : Multiset ℕ).erase y).sum = C₂.sum - y + Vb := by simp only [Multiset.sum_cons]; omega
  have hsC0 : (1 ::ₘ (C₀ : Multiset ℕ)).sum = C₀.sum + 1 := by simp only [Multiset.sum_cons, Multiset.sum_coe]; omega
  have hgcd := h4_sub4_p3_swV_hgcd hg2 hVb4 hnd (by omega) hy_m hg_in hbound
  have hres := h4_sub4_m1_c0_hgcd_wrap (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := Wa) (W₂ := Wb) (V₁ := Va) (V₂ := y)
    (B₀ := (B₀ : Multiset ℕ)) (B₂ := (B₂ : Multiset ℕ))
    (C₀ := 1 ::ₘ (C₀ : Multiset ℕ)) (C₂ := Vb ::ₘ (C₂ : Multiset ℕ).erase y)
    hf₀ hf₂ hd_eq
    (fun u hu => by have := hB₀p u (Multiset.mem_coe.mp hu); omega)
    (fun u hu => hB₂p u (Multiset.mem_coe.mp hu))
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega) (fun h => by have := hC₀p u (Multiset.mem_coe.mp h); omega))
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega)
      (fun h => multiset_mem_erase_ge (fun t ht => hC₂p t (Multiset.mem_coe.mp ht)) h))
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hc0 hf₀; omega)
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hcC hc2; omega)
    (by simp only [Multiset.sum_coe]; omega)
    (by rw [hsC0, hsC2]; omega)
    (by rw [hsC0]; simp only [Multiset.sum_coe]; exact hne')
    (by rw [hsC0]; simp only [Multiset.sum_coe]; exact h0')
    (by rw [hsC2]; simp only [Multiset.sum_coe]; exact hB2ne)
    (by rw [hsC2]; simp only [Multiset.sum_coe]; exact hwb)
    (by rw [hsC2]; simp only [Multiset.sum_coe]; exact hvc)
    (by rw [hsC2]; simp only [Multiset.sum_coe]; exact hwv2)
    (by rw [hsC2, hsC0]; simp only [Multiset.sum_coe]; exact hsum')
    hgcd
  rcases hres with ⟨p, q, r, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨p, q, r, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, hB_perm]
    have : Wa ::ₘ Wb ::ₘ (Lb_ : Multiset ℕ) = ({Wa, Wb} : Multiset ℕ) + (Lb_ : Multiset ℕ) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hW, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  · rw [hfz, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap y 1, Multiset.cons_swap y Vb,
        ← Multiset.add_cons, Multiset.cons_erase hy_m, hC_perm, Multiset.cons_swap 1 Vb,
        show 1 ::ₘ (Lc_ : Multiset ℕ) = (Lc_ : Multiset ℕ) + {1} from (multiset_add_singleton _ 1).symm]
    have : Va ::ₘ Vb ::ₘ ((Lc_ : Multiset ℕ) + {1}) = ({Va, Vb} : Multiset ℕ) + ((Lc_ : Multiset ℕ) + {1}) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hV, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- Part 3 move: `S1_hub_B` (`B₃ = {w₂}, C₃ = {v₂}, x ∈ B₂` moved to `B₁`). -/
private lemma h4_sub4_p3_S1_stC
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ Wa Wb Va Vb g : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d) (hg2 : 2 ≤ g)
    (hWb4 : 4 ≤ Wb) (hVb4 : 4 ≤ Vb)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hg1 : g ∈ (B₂ : Multiset ℕ)) (hg2_m : g ∈ (B₂ : Multiset ℕ).erase g)
    (hW : ({Wa, Wb} : Multiset ℕ) = {w₁, w₂}) (hV : ({Va, Vb} : Multiset ℕ) = {v₁, v₂})
    (hsum' : max f₂ (if B₂.sum - 2 * g = C₂.sum then B₂.sum - 2 * g + 2 else max (B₂.sum - 2 * g) C₂.sum + 1) +
      max f₀ (if B₀.sum + Wb = C₀.sum + Vb + 1 then B₀.sum + Wb + 2 else max (B₀.sum + Wb) (C₀.sum + Vb + 1) + 1) +
      (2 * g + 1) ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hWs : Wa + Wb = w₁ + w₂ := by have := congrArg Multiset.sum hW; simpa using this
  have hVs : Va + Vb = v₁ + v₂ := by have := congrArg Multiset.sum hV; simpa using this
  have hsB1 : ((B₂ : Multiset ℕ).erase g).sum + g = B₂.sum := by
    have := multiset_sum_erase hg1; simp only [Multiset.sum_coe] at this; exact this
  have hcB1 : ((B₂ : Multiset ℕ).erase g).card + 1 = B₂.length := by
    have := multiset_card_erase hg1; simp only [Multiset.coe_card] at this; exact this
  have hsB2 : (((B₂ : Multiset ℕ).erase g).erase g).sum + g = ((B₂ : Multiset ℕ).erase g).sum := multiset_sum_erase hg2_m
  have hcB2 : (((B₂ : Multiset ℕ).erase g).erase g).card + 1 = ((B₂ : Multiset ℕ).erase g).card := multiset_card_erase hg2_m
  have hs1 : (((B₂ : Multiset ℕ).erase g).erase g).sum = B₂.sum - 2 * g := by omega
  have hsB2' : (Wb ::ₘ (B₀ : Multiset ℕ)).sum = B₀.sum + Wb := by simp only [Multiset.sum_cons, Multiset.sum_coe]; omega
  have hsC2' : (1 ::ₘ Vb ::ₘ (C₀ : Multiset ℕ)).sum = C₀.sum + Vb + 1 := by simp only [Multiset.sum_cons, Multiset.sum_coe]; omega
  have hres := h4_sub4_s1_wrap (d := d) (f₁ := f₂) (f₂ := f₀) (sA := sA)
    (W₁ := Wa) (V₁ := Va) (d₃ := 2 * g + 1)
    (B₁ := ((B₂ : Multiset ℕ).erase g).erase g) (B₂ := Wb ::ₘ (B₀ : Multiset ℕ)) (B₃ := {g, g})
    (C₁ := (C₂ : Multiset ℕ)) (C₂ := 1 ::ₘ Vb ::ₘ (C₀ : Multiset ℕ)) (C₃ := 0)
    hf₂ hf₀ (by omega)
    (fun u hu => by have := multiset_mem_erase_ge (fun t ht => hB₂p t (Multiset.mem_coe.mp ht)) (Multiset.mem_of_mem_erase hu); omega)
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega) (fun h => by have := hB₀p u (Multiset.mem_coe.mp h); omega))
    (fun u hu => by have := hC₂p u (Multiset.mem_coe.mp hu); omega)
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega) (fun h1' =>
      (Multiset.mem_cons.mp h1').elim (fun h => by omega) (fun h2' => by have := hC₀p u (Multiset.mem_coe.mp h2'); omega)))
    (Multiset.mem_cons_self 1 _)
    (by simp only [Multiset.coe_card]; clear * - hcB1 hcB2 hc2; omega)
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hc0 hf₀; omega)
    (by simp [Multiset.insert_eq_cons])
    (by rw [hs1, hsB2']; simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega)
    (by rw [hsC2']; simp only [Multiset.sum_coe, Multiset.sum_zero]; omega)
    (by omega) (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega)
    (by simp only [Multiset.sum_zero]; omega)
    (by have ht := edgeAt_star3_C (w₂ := 1) (x₁ := g) (x₂ := g) (by omega) (by omega) (by omega)
        have h1 : 1 + g + g = 2 * g + 1 := by omega
        have h2 : 2 * g + 1 - ({g, g} : Multiset ℕ).sum = 1 := by simp [Multiset.insert_eq_cons]; omega
        have h3 : 2 * g + 1 - (0 : Multiset ℕ).sum = 2 * g + 1 := by simp
        rw [h2, h3, ← h1]; simpa using ht)
    (by rw [hs1, hsB2', hsC2']; simp only [Multiset.sum_coe]; exact hsum')
  rcases hres with ⟨p, q, r, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨p, q, r, by rw [hfx, Multiset.cons_swap], ?_, ?_, hxyz, htr⟩
  · rw [hfy]
    have h1 : Wa ::ₘ (((B₂ : Multiset ℕ).erase g).erase g + Wb ::ₘ (B₀ : Multiset ℕ) + {g, g}) =
        ({Wa, Wb} : Multiset ℕ) + ((B₀ : Multiset ℕ) + (g ::ₘ g ::ₘ ((B₂ : Multiset ℕ).erase g).erase g)) := by
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      simp only [Multiset.add_cons, multiset_add_singleton]
      rw [Multiset.cons_swap g Wb, Multiset.cons_swap g Wb,
          add_comm (((B₂ : Multiset ℕ).erase g).erase g) (B₀ : Multiset ℕ)]
    rw [h1, Multiset.cons_erase hg2_m, Multiset.cons_erase hg1, hB_perm, hW,
        Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  · rw [hfz, add_zero]
    have h1 : Va ::ₘ ((C₂ : Multiset ℕ) + 1 ::ₘ Vb ::ₘ (C₀ : Multiset ℕ)) =
        ({Va, Vb} : Multiset ℕ) + (((C₀ : Multiset ℕ) + (C₂ : Multiset ℕ)) + {1}) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      simp only [Multiset.add_cons, multiset_add_singleton]
      rw [Multiset.cons_swap 1 Vb, add_comm (C₂ : Multiset ℕ) (C₀ : Multiset ℕ)]
    rw [h1, hC_perm, hV, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- Part 3 move: `tri3_E1` (`Wa + B₀.sum + x₁ = Va + C₀.sum`, `w₁₂ = 2, v₁₂ = 1`, `B₁' = x₁ :: B₀`). -/
private lemma h4_sub4_p3_tri3_E1
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ Wa Wb Va Vb x₁ x₂ y₁ : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hWa4 : 4 ≤ Wa) (hWb4 : 4 ≤ Wb) (hVa4 : 4 ≤ Va) (hVb4 : 4 ≤ Vb) (hWV : 9 ≤ Wa + Va)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hW : ({Wa, Wb} : Multiset ℕ) = {w₁, w₂}) (hV : ({Va, Vb} : Multiset ℕ) = {v₁, v₂})
    (hx₁_m : x₁ ∈ (B₂ : Multiset ℕ)) (hx₂_m : x₂ ∈ (B₂ : Multiset ℕ).erase x₁) (hy₁_m : y₁ ∈ (C₂ : Multiset ℕ))
    (hE1 : Wa + B₀.sum + x₁ = Va + C₀.sum)
    (hf0_lo : f₀ ≤ Wa + B₀.sum + x₁)
    (hf2_lo : f₂ + x₁ + 3 ≤ B₂.sum + Wb) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hWs : Wa + Wb = w₁ + w₂ := by have := congrArg Multiset.sum hW; simpa using this
  have hVs : Va + Vb = v₁ + v₂ := by have := congrArg Multiset.sum hV; simpa using this
  have hx₁2 : 2 ≤ x₁ := hB₂p x₁ (Multiset.mem_coe.mp hx₁_m)
  have hx₂2 : 2 ≤ x₂ := multiset_mem_erase_ge (fun t ht => hB₂p t (Multiset.mem_coe.mp ht)) hx₂_m
  have hy₁2 : 2 ≤ y₁ := hC₂p y₁ (Multiset.mem_coe.mp hy₁_m)
  have hsB1 : ((B₂ : Multiset ℕ).erase x₁).sum + x₁ = B₂.sum := by
    have := multiset_sum_erase hx₁_m; simp only [Multiset.sum_coe] at this; exact this
  have hcB1 : ((B₂ : Multiset ℕ).erase x₁).card + 1 = B₂.length := by
    have := multiset_card_erase hx₁_m; simp only [Multiset.coe_card] at this; exact this
  have hsB2 : (((B₂ : Multiset ℕ).erase x₁).erase x₂).sum + x₂ = ((B₂ : Multiset ℕ).erase x₁).sum := multiset_sum_erase hx₂_m
  have hcB2 : (((B₂ : Multiset ℕ).erase x₁).erase x₂).card + 1 = ((B₂ : Multiset ℕ).erase x₁).card := multiset_card_erase hx₂_m
  have hsC : ((C₂ : Multiset ℕ).erase y₁).sum + y₁ = C₂.sum := by
    have := multiset_sum_erase hy₁_m; simp only [Multiset.sum_coe] at this; exact this
  have hcC : ((C₂ : Multiset ℕ).erase y₁).card + 1 = C₂.length := by
    have := multiset_card_erase hy₁_m; simp only [Multiset.coe_card] at this; exact this
  have hres := h4_tri3_f3 (d := d) (f₁ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := Wa) (V₁ := Va) (W₂ := x₂) (V₂ := Vb) (W₃ := Wb) (V₃ := y₁) (w₁₂ := 2) (v₁₂ := 1)
    (B₁' := x₁ ::ₘ (B₀ : Multiset ℕ)) (B₂' := ((B₂ : Multiset ℕ).erase x₁).erase x₂)
    (C₁' := (C₀ : Multiset ℕ)) (C₂' := 1 ::ₘ (C₂ : Multiset ℕ).erase y₁)
    hf₀ hf₂ hd_eq (by omega) (by omega) hx₂2 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega) (fun h => by have := hB₀p u (Multiset.mem_coe.mp h); omega))
    (fun u hu => by have := multiset_mem_erase_ge (fun t ht => hB₂p t (Multiset.mem_coe.mp ht)) (Multiset.mem_of_mem_erase hu); omega)
    (fun u hu => by have := hC₀p u (Multiset.mem_coe.mp hu); omega)
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega)
      (fun h => by have := multiset_mem_erase_ge (fun t ht => hC₂p t (Multiset.mem_coe.mp ht)) h; omega))
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hc0 hf₀; omega)
    (by simp only [Multiset.card_cons]; clear * - hcB1 hcB2 hcC hc2; omega)
    (by simp only [Multiset.sum_cons, Multiset.sum_coe]; clear * - hB_tot hWs hB_sp hsB1 hsB2; omega)
    (by simp only [Multiset.sum_cons, Multiset.sum_coe]; clear * - hC_tot hVs hC_sp hsC; omega)
    (by simp only [Multiset.sum_cons, Multiset.sum_coe]; clear * - hE1 hWa4 hVa4; omega)
    (by simp only [Multiset.sum_cons, Multiset.sum_coe]; clear * - hf0_lo hWa4; omega)
    (by simp only [Multiset.sum_cons, Multiset.sum_coe]; clear * - hf2_lo hB_tot hWs hB_sp hWa4; omega)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    (Or.inl (Or.inr (Multiset.mem_cons_self 1 _)))
  rcases hres with ⟨p, q, r, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨p, q, r, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, Multiset.cons_swap x₂ Wa, Multiset.cons_swap Wb Wa]
    have h1 : x₂ ::ₘ (x₁ ::ₘ (B₀ : Multiset ℕ) + ((B₂ : Multiset ℕ).erase x₁).erase x₂) = (Lb_ : Multiset ℕ) := by
      rw [show x₂ ::ₘ (x₁ ::ₘ (B₀ : Multiset ℕ) + ((B₂ : Multiset ℕ).erase x₁).erase x₂) =
          (B₀ : Multiset ℕ) + (x₁ ::ₘ x₂ ::ₘ ((B₂ : Multiset ℕ).erase x₁).erase x₂) by
            simp only [Multiset.cons_add, Multiset.add_cons]; rw [Multiset.cons_swap x₂ x₁]]
      rw [Multiset.cons_erase hx₂_m, Multiset.cons_erase hx₁_m, hB_perm]
    rw [h1]
    have : Wa ::ₘ Wb ::ₘ (Lb_ : Multiset ℕ) = ({Wa, Wb} : Multiset ℕ) + (Lb_ : Multiset ℕ) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hW, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  · rw [hfz, Multiset.cons_swap Vb Va, Multiset.cons_swap y₁ Va, Multiset.cons_swap y₁ Vb]
    have h1 : y₁ ::ₘ ((C₀ : Multiset ℕ) + 1 ::ₘ (C₂ : Multiset ℕ).erase y₁) = (Lc_ : Multiset ℕ) + {1} := by
      rw [show y₁ ::ₘ ((C₀ : Multiset ℕ) + 1 ::ₘ (C₂ : Multiset ℕ).erase y₁) =
          1 ::ₘ ((C₀ : Multiset ℕ) + (y₁ ::ₘ (C₂ : Multiset ℕ).erase y₁)) by
            simp only [Multiset.add_cons]; exact Multiset.cons_swap y₁ 1 _]
      rw [Multiset.cons_erase hy₁_m, hC_perm, multiset_add_singleton]
    rw [h1]
    have : Va ::ₘ Vb ::ₘ ((Lc_ : Multiset ℕ) + {1}) = ({Va, Vb} : Multiset ℕ) + ((Lc_ : Multiset ℕ) + {1}) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hV, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- Part 3 move: `tri3_E1p` (`Va + C₀.sum + y₁ = Wa + B₀.sum`, `realizable_swap_bc`, `w₁₂ = 2, v₁₂ = 1`). -/
private lemma h4_sub4_p3_tri3_E1p
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ Wa Wb Va Vb x₁ y₁ y₂ : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hWa4 : 4 ≤ Wa) (hWb4 : 4 ≤ Wb) (hVa4 : 4 ≤ Va) (hVb4 : 4 ≤ Vb) (hWV : 9 ≤ Wa + Va)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hW : ({Wa, Wb} : Multiset ℕ) = {w₁, w₂}) (hV : ({Va, Vb} : Multiset ℕ) = {v₁, v₂})
    (hx₁_m : x₁ ∈ (B₂ : Multiset ℕ)) (hy₁_m : y₁ ∈ (C₂ : Multiset ℕ)) (hy₂_m : y₂ ∈ (C₂ : Multiset ℕ).erase y₁)
    (hE1p : Va + C₀.sum + y₁ = Wa + B₀.sum)
    (hf0_lo : f₀ ≤ Va + C₀.sum + y₁)
    (hf2_lo : f₂ + y₁ + 2 ≤ C₂.sum + Vb) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hWs : Wa + Wb = w₁ + w₂ := by have := congrArg Multiset.sum hW; simpa using this
  have hVs : Va + Vb = v₁ + v₂ := by have := congrArg Multiset.sum hV; simpa using this
  have hx₁2 : 2 ≤ x₁ := hB₂p x₁ (Multiset.mem_coe.mp hx₁_m)
  have hy₁2 : 2 ≤ y₁ := hC₂p y₁ (Multiset.mem_coe.mp hy₁_m)
  have hy₂2 : 2 ≤ y₂ := multiset_mem_erase_ge (fun t ht => hC₂p t (Multiset.mem_coe.mp ht)) hy₂_m
  have hsB : ((B₂ : Multiset ℕ).erase x₁).sum + x₁ = B₂.sum := by
    have := multiset_sum_erase hx₁_m; simp only [Multiset.sum_coe] at this; exact this
  have hcB : ((B₂ : Multiset ℕ).erase x₁).card + 1 = B₂.length := by
    have := multiset_card_erase hx₁_m; simp only [Multiset.coe_card] at this; exact this
  have hsC1 : ((C₂ : Multiset ℕ).erase y₁).sum + y₁ = C₂.sum := by
    have := multiset_sum_erase hy₁_m; simp only [Multiset.sum_coe] at this; exact this
  have hcC1 : ((C₂ : Multiset ℕ).erase y₁).card + 1 = C₂.length := by
    have := multiset_card_erase hy₁_m; simp only [Multiset.coe_card] at this; exact this
  have hsC2 : (((C₂ : Multiset ℕ).erase y₁).erase y₂).sum + y₂ = ((C₂ : Multiset ℕ).erase y₁).sum := multiset_sum_erase hy₂_m
  have hcC2 : (((C₂ : Multiset ℕ).erase y₁).erase y₂).card + 1 = ((C₂ : Multiset ℕ).erase y₁).card := multiset_card_erase hy₂_m
  have hres := realizable_swap_bc (h4_tri3_f3 (d := d) (f₁ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := Va) (V₁ := Wa) (W₂ := y₂) (V₂ := Wb) (W₃ := Vb) (V₃ := x₁) (w₁₂ := 2) (v₁₂ := 1)
    (B₁' := y₁ ::ₘ (C₀ : Multiset ℕ)) (B₂' := 1 ::ₘ ((C₂ : Multiset ℕ).erase y₁).erase y₂)
    (C₁' := (B₀ : Multiset ℕ)) (C₂' := (B₂ : Multiset ℕ).erase x₁)
    hf₀ hf₂ hd_eq (by omega) (by omega) hy₂2 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega) (fun h => by have := hC₀p u (Multiset.mem_coe.mp h); omega))
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega)
      (fun h => by have := multiset_mem_erase_ge (fun t ht => hC₂p t (Multiset.mem_coe.mp ht)) (Multiset.mem_of_mem_erase h); omega))
    (fun u hu => by have := hB₀p u (Multiset.mem_coe.mp hu); omega)
    (fun u hu => by have := multiset_mem_erase_ge (fun t ht => hB₂p t (Multiset.mem_coe.mp ht)) hu; omega)
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hc0 hf₀; omega)
    (by simp only [Multiset.card_cons]; clear * - hcB hcC1 hcC2 hc2; omega)
    (by simp only [Multiset.sum_cons, Multiset.sum_coe]; clear * - hC_tot hVs hC_sp hsC1 hsC2; omega)
    (by simp only [Multiset.sum_coe]; clear * - hB_tot hWs hB_sp hsB; omega)
    (by simp only [Multiset.sum_cons, Multiset.sum_coe]; clear * - hE1p hWa4 hVa4; omega)
    (by simp only [Multiset.sum_cons, Multiset.sum_coe]; clear * - hf0_lo hVa4; omega)
    (by simp only [Multiset.sum_cons, Multiset.sum_coe]; clear * - hf2_lo hC_tot hVs hC_sp hVa4; omega)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    (Or.inl (Or.inl (Multiset.mem_cons_self 1 _))))
  rcases hres with ⟨p, q, r, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨p, q, r, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, Multiset.cons_swap Wb Wa, Multiset.cons_swap x₁ Wa, Multiset.cons_swap x₁ Wb]
    have h1 : x₁ ::ₘ ((B₀ : Multiset ℕ) + (B₂ : Multiset ℕ).erase x₁) = (Lb_ : Multiset ℕ) := by
      rw [← Multiset.add_cons, Multiset.cons_erase hx₁_m, hB_perm]
    rw [h1]
    have : Wa ::ₘ Wb ::ₘ (Lb_ : Multiset ℕ) = ({Wa, Wb} : Multiset ℕ) + (Lb_ : Multiset ℕ) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hW, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  · rw [hfz, Multiset.cons_swap y₂ Va, Multiset.cons_swap Vb Va]
    have h1 : y₂ ::ₘ (y₁ ::ₘ (C₀ : Multiset ℕ) + 1 ::ₘ ((C₂ : Multiset ℕ).erase y₁).erase y₂) = (Lc_ : Multiset ℕ) + {1} := by
      rw [show y₂ ::ₘ (y₁ ::ₘ (C₀ : Multiset ℕ) + 1 ::ₘ ((C₂ : Multiset ℕ).erase y₁).erase y₂) =
          1 ::ₘ ((C₀ : Multiset ℕ) + (y₁ ::ₘ y₂ ::ₘ ((C₂ : Multiset ℕ).erase y₁).erase y₂)) by
            simp only [Multiset.cons_add, Multiset.add_cons]
            rw [Multiset.cons_swap y₂ 1, Multiset.cons_swap y₂ y₁]]
      rw [Multiset.cons_erase hy₂_m, Multiset.cons_erase hy₁_m, hC_perm, multiset_add_singleton]
    rw [h1]
    have : Va ::ₘ Vb ::ₘ ((Lc_ : Multiset ℕ) + {1}) = ({Va, Vb} : Multiset ℕ) + ((Lc_ : Multiset ℕ) + {1}) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hV, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- Part 3 move: `S1_xv2` (`B₃ = {x₁}, C₃ = {v₂}, d₃ = max x₁ v₂ + 1`, `x₁ ≠ v₂`, `g ∈ C₂` moved to `C₂'`). -/
private lemma h4_sub4_p3_h0_orig
    {f₀ w₁ v₁ sb0 sc0 : ℕ}
    (hw₁4 : 4 ≤ w₁) (hv₁4 : 4 ≤ v₁) (hwv1 : 9 ≤ w₁ + v₁)
    (hne : w₁ + sb0 ≠ v₁ + (sc0 + 1))
    (hd0_W : sc0 + 1 ≤ sb0 + (w₁ - 2)) (hd0_V : sb0 ≤ sc0 + 1 + (v₁ - 2))
    (hf0_W : f₀ ≤ sb0 + w₁ - 1) (hf0_V : f₀ ≤ (sc0 + 1) + v₁ - 1) :
    max f₀ (if sb0 = sc0 + 1 then sb0 + 2 else max sb0 (sc0 + 1) + 1) ≤
      min (min (sb0 + w₁ - 1) (sc0 + 1 + v₁ - 1)) ((sb0 + (sc0 + 1) + w₁ + v₁ - 3) / 2) := by
  have h2f0 : 2 * f₀ ≤ sb0 + (sc0 + 1) + w₁ + v₁ - 3 := by omega
  apply le_min (le_min _ _) _
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- If `g ∣ a`, `g ∣ b`, and `a < b`, then `a + g ≤ b`. -/
private lemma h4_sub4_p3_dvd_step {g a b : ℕ} (ha : g ∣ a) (hb : g ∣ b) (hlt : a < b) : a + g ≤ b := by
  have hsub : g ∣ b - a := Nat.dvd_sub hb ha
  have hle : g ≤ b - a := Nat.le_of_dvd (by omega) hsub
  omega

/-- Linear consequences of `g * f₂ ≤ 2 * S` for `2 ≤ g`, `4 ≤ f₂`. -/
private lemma h4_sub4_p3_linear_S {g f₂ S : ℕ} (hg2 : 2 ≤ g) (hf₂ : 4 ≤ f₂) (h : g * f₂ ≤ 2 * S) :
    f₂ ≤ S ∧ f₂ + g ≤ S + 2 ∧ (3 ≤ g → f₂ + g ≤ S + 1) := by
  have h1 : 2 * f₂ ≤ 2 * S := le_trans (Nat.mul_le_mul_right f₂ hg2) h
  have h2 : f₂ + g ≤ S + 2 := by
    by_cases hg : g = 2
    · subst hg; omega
    · by_cases hg3 : g = 3
      · subst hg3; omega
      · have hge4 : 4 ≤ g := by omega
        have hm1 : 2 * f₂ + (g - 2) * 4 ≤ g * f₂ := by
          have : 2 * f₂ + (g - 2) * f₂ = g * f₂ := by
            rw [← Nat.add_mul, show 2 + (g - 2) = g by omega]
          have : (g - 2) * 4 ≤ (g - 2) * f₂ := Nat.mul_le_mul_left _ hf₂
          omega
        omega
  have h3 : 3 ≤ g → f₂ + g ≤ S + 1 := by
    intro hg3
    by_cases hg : g = 3
    · subst hg; omega
    · have hm1 : 2 * f₂ + (g - 2) * 4 ≤ g * f₂ := by
        have : 2 * f₂ + (g - 2) * f₂ = g * f₂ := by
          rw [← Nat.add_mul, show 2 + (g - 2) = g by omega]
        have : (g - 2) * 4 ≤ (g - 2) * f₂ := Nat.mul_le_mul_left _ hf₂
        omega
      omega
  exact ⟨by omega, h2, h3⟩

/-- Linear consequences of `g * (f₂ + 1) ≤ 2 * S` for `2 ≤ g`, `4 ≤ f₂`. -/
private lemma h4_sub4_p3_linear_S_ge2g {g f₂ S : ℕ} (hg2 : 2 ≤ g) (hf₂ : 4 ≤ f₂) (h : g * (f₂ + 1) ≤ 2 * S) :
    f₂ + g ≤ S + 1 ∧ (3 ≤ g → f₂ + 2 * g ≤ S + 2) := by
  have h1 : f₂ + g ≤ S + 1 := by
    by_cases hg : g = 2
    · subst hg; omega
    · have h0 := (h4_sub4_p3_linear_S hg2 hf₂ (le_trans (Nat.mul_le_mul_left g (by omega)) h)).2.2 (by omega)
      exact h0
  have h2 : 3 ≤ g → f₂ + 2 * g ≤ S + 2 := by
    intro hg3
    by_cases hg : g = 3
    · subst hg; omega
    · have hm1 : 2 * f₂ + (g - 2) * 4 + g ≤ g * (f₂ + 1) := by
        have : 2 * f₂ + (g - 2) * f₂ + g = g * (f₂ + 1) := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.add_mul, show 2 + (g - 2) = g by omega]
        have : (g - 2) * 4 ≤ (g - 2) * f₂ := Nat.mul_le_mul_left _ hf₂
        omega
      omega
  exact ⟨h1, h2⟩

/-- Divisible-hub shift: if `g ∣ w₂, v₂, SB, SC` and `w₁ + sb0 ≠ v₁ + sc0 + 1`, then their difference is `≥ g`. -/
private lemma h4_sub4_p3_div_hub_shift
    {g w₁ w₂ v₁ v₂ sb0 sc0 SB SC : ℕ}
    (hw2 : g ∣ w₂) (hv2 : g ∣ v₂) (hSB : g ∣ SB) (hSC : g ∣ SC)
    (heq : w₁ + w₂ + sb0 + SB = v₁ + v₂ + sc0 + SC + 1)
    (hne : w₁ + sb0 ≠ v₁ + (sc0 + 1)) :
    v₁ + sc0 + 1 + g ≤ w₁ + sb0 ∨ w₁ + sb0 + g ≤ v₁ + sc0 + 1 := by
  have h1 : g ∣ w₂ + SB := Nat.dvd_add hw2 hSB
  have h2 : g ∣ v₂ + SC := Nat.dvd_add hv2 hSC
  by_cases hlt : v₁ + sc0 + 1 < w₁ + sb0
  · left
    have hdiff : (w₁ + sb0) - (v₁ + sc0 + 1) = (v₂ + SC) - (w₂ + SB) := by omega
    have hdvd : g ∣ (v₂ + SC) - (w₂ + SB) := Nat.dvd_sub h2 h1
    rw [← hdiff] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · right
    have hlt2 : w₁ + sb0 < v₁ + sc0 + 1 := by omega
    have hdiff : (v₁ + sc0 + 1) - (w₁ + sb0) = (w₂ + SB) - (v₂ + SC) := by omega
    have hdvd : g ∣ (w₂ + SB) - (v₂ + SC) := Nat.dvd_sub h1 h2
    rw [← hdiff] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Nonempty list with elements `≥ a` contains an element `m` with `a ≤ m` and `L.length * m ≤ L.sum`. -/
private lemma h4_sub4_p3_list_min :
    ∀ (L : List ℕ), L ≠ [] → ∀ a, (∀ u ∈ L, a ≤ u) →
      ∃ m ∈ (L : Multiset ℕ), a ≤ m ∧ L.length * m ≤ L.sum
  | [], hne, _, _ => absurd rfl hne
  | [x], _, a, hp => ⟨x, Multiset.mem_coe.mpr (by simp), hp x (by simp), by simp⟩
  | x :: y :: t, _, a, hp => by
    obtain ⟨m, hm, ham, hsum⟩ := h4_sub4_p3_list_min (y :: t) (by simp) a
      (fun u hu => hp u (List.mem_cons_of_mem x hu))
    by_cases hxm : x ≤ m
    · refine ⟨x, Multiset.mem_coe.mpr (by simp), hp x (by simp), ?_⟩
      simp only [List.length_cons, List.sum_cons] at hsum ⊢
      have hle : (t.length + 1) * x ≤ (t.length + 1) * m := Nat.mul_le_mul_left _ hxm
      have : (t.length + 1 + 1) * x = x + (t.length + 1) * x := by ring
      omega
    · refine ⟨m, Multiset.mem_coe.mpr (List.mem_cons_of_mem x (Multiset.mem_coe.mp hm)), ham, ?_⟩
      simp only [List.length_cons, List.sum_cons] at hsum ⊢
      have : (t.length + 1 + 1) * m = m + (t.length + 1) * m := by ring
      omega

-- =============================================================================
-- Quadrant 1: 3Ai (`C₂.sum < B₂.sum`, `g ∈ B₂`)
-- =============================================================================

/-- `3Ai` Region 0: 1 call to `M1_B(w₁, w₂, v₁, v₂, g)`. -/
private lemma h4_sub4_p3_3Ai_R0
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ g : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hsA2 : 2 ≤ sA) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁) (hwv2 : 9 ≤ w₂ + v₂)
    (hg2 : 2 ≤ g) (hB₀_ge : 3 * B₀.length ≤ B₀.sum) (hC₀_ge : 3 * C₀.length ≤ C₀.sum)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hd0_W : C₀.sum + 1 ≤ B₀.sum + (w₁ - 2)) (hd2_V : B₂.sum ≤ C₂.sum + (v₂ - 2))
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1) (hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1)
    (hD2_g : C₂.sum + g ≤ B₂.sum) (hD2_split : B₂.sum = C₂.sum + g ∨ C₂.sum + 2 * g ≤ B₂.sum)
    (hSB_f2 : f₂ ≤ B₂.sum) (hSB_f2g : f₂ + g ≤ B₂.sum + 2)
    (hgB : g ∈ (B₂ : Multiset ℕ))
    (hR0_V : B₀.sum + g + 2 ≤ C₀.sum + v₁)
    (hR0_ne : w₁ + B₀.sum + g ≠ v₁ + C₀.sum)
    (hR0_notE3 : ¬ (f₀ = 4 ∧ v₁ = 4 ∧ g = 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hf0_V' : f₀ ≤ C₀.sum + v₁ - 1 := by
    by_cases h4 : f₀ = 4
    · have hb0 : B₀.sum = 0 := by
        have hlen : B₀.length = 0 := by omega
        exact List.sum_eq_zero (fun u hu => absurd (List.length_pos_of_mem hu) (by omega))
      have hc0' : C₀.sum = 0 := by
        have hlen : C₀.length = 0 := by omega
        exact List.sum_eq_zero (fun u hu => absurd (List.length_pos_of_mem hu) (by omega))
      clear * - h4 hb0 hc0' hR0_V hR0_notE3 hv₁4 hg2; omega
    · clear * - h4 hB₀_ge hC₀_ge hc0 hR0_V hv₁4 hg2 hf₀; omega
  have hB2_ne : B₂.sum - g ≠ C₂.sum + 1 := by rcases hD2_split with h | h <;> omega
  refine h4_sub4_p3_M1_B (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (x := g)
    hf₀ hf₂ hd_eq hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
    hgB rfl rfl (by omega) ?_ ?_ ?_
  · apply le_min (le_min _ _) _
    · clear * - hf0_W hd0_W hw₁4 hg2; split_ifs <;> omega
    · clear * - hf0_V' hR0_V hv₁4; split_ifs <;> omega
    · clear * - hf0_W hf0_V' hd0_W hR0_V hw₁4 hv₁4 hwv1 hg2; split_ifs <;> omega
  · rw [if_neg hB2_ne]
    apply le_min (le_min _ _) _
    · clear * - hSB_f2g hD2_split hw₂4 hg2; rcases hD2_split with h | h <;> omega
    · clear * - hSB_f2 hd2_V hD2_split hv₂4 hg2; rcases hD2_split with h | h <;> omega
    · clear * - hSB_f2 hSB_f2g hd2_V hD2_split hw₂4 hv₂4 hwv2 hg2; rcases hD2_split with h | h <;> omega
  · rw [if_neg hB2_ne]
    clear * - hsA2 hd_eq hB_tot hC_tot hB_sp hC_sp hf0_W hf0_V' hd0_W hR0_V hD2_g hD2_split hSB_f2 hSB_f2g
      hw₁4 hw₂4 hv₁4 hv₂4 hg2
    rcases hD2_split with h | h <;> split_ifs <;> omega

/-- `3Ai` E1 (`w₁ + B₀.sum + g = v₁ + C₀.sum`): 1 call to `tri3_E1`. -/
private lemma h4_sub4_p3_3Ai_E1
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ g x₂ y₁ : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂) (hwv1 : 9 ≤ w₁ + v₁)
    (hg2 : 2 ≤ g)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1)
    (hD2_split : B₂.sum = C₂.sum + g ∨ (C₂.sum + 2 * g ≤ B₂.sum ∧ f₂ + g ≤ B₂.sum + 1))
    (hSB_f2g : f₂ + g ≤ B₂.sum + 2)
    (hgB : g ∈ (B₂ : Multiset ℕ)) (hx₂ : x₂ ∈ (B₂ : Multiset ℕ).erase g) (hy₁ : y₁ ∈ (C₂ : Multiset ℕ))
    (hE1 : w₁ + B₀.sum + g = v₁ + C₀.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hf2_lo : f₂ + g + 3 ≤ B₂.sum + w₂ := by
    rcases hD2_split with hEq | ⟨_, h2⟩
    · clear * - hEq hE1 hB_tot hC_tot hB_sp hC_sp hv₂4 hSB_f2g; omega
    · clear * - h2 hw₂4; omega
  exact h4_sub4_p3_tri3_E1 (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (x₁ := g) (x₂ := x₂) (y₁ := y₁)
    hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
    hB_tot hC_tot hB_sp hC_sp rfl rfl hgB hx₂ hy₁ hE1 (by omega) hf2_lo

/-- `3Ai` E2 (`v₁ + C₀.sum ≤ B₀.sum + g + 1`) when `g, g ∈ C₂`: 4-leaf zero-contradiction tree! -/
private lemma h4_sub4_p3_3Ai_E2_2gC
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ g : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁)
    (hg2 : 2 ≤ g) (hgSB : g ∣ B₂.sum) (hgSC : g ∣ C₂.sum)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hne : w₁ + B₀.sum ≠ v₁ + (C₀.sum + 1))
    (hd0_W : C₀.sum + 1 ≤ B₀.sum + (w₁ - 2)) (hd0_V : B₀.sum ≤ C₀.sum + 1 + (v₁ - 2))
    (hd2_V : B₂.sum ≤ C₂.sum + (v₂ - 2))
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1) (hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1)
    (hD2_g : C₂.sum + g ≤ B₂.sum) (hSB_f2 : f₂ ≤ B₂.sum) (hSB_f2g : f₂ + g ≤ B₂.sum + 2)
    (hgB : g ∈ (B₂ : Multiset ℕ)) (hgC1 : g ∈ (C₂ : Multiset ℕ)) (hgC2 : g ∈ (C₂ : Multiset ℕ).erase g)
    (hbound_B : g * (B₂.length + C₂.length + 1) ≤ 2 * B₂.sum)
    (hE2 : v₁ + C₀.sum ≤ B₀.sum + g + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hE1p : v₁ + C₀.sum + g = w₁ + B₀.sum
  · exact h4_sub4_p3_tri3_E1p (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (x₁ := g) (y₁ := g) (y₂ := g)
      hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
      hB_tot hC_tot hB_sp hC_sp rfl rfl hgB hgC1 hgC2 hE1p (by omega)
      (by clear * - hE1p hB_tot hC_tot hB_sp hC_sp hw₂4 hg2 hSB_f2g; omega)
  · by_cases hM1C : B₂.sum + g + 1 ≤ C₂.sum + v₂ ∧ B₂.sum + g + 4 ≤ C₂.sum + w₂ + v₂ ∧
        C₀.sum + g + 2 ≤ B₀.sum + w₁ ∧ C₀.sum + g + 5 ≤ B₀.sum + w₁ + v₁
    · rcases hM1C with ⟨hV1, hV2, hW1, hW2⟩
      have hB2_ne : B₂.sum ≠ C₂.sum - g + 1 := by omega
      refine h4_sub4_p3_M1_C (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (y := g)
        hf₀ hf₂ hd_eq hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
        hgC1 rfl rfl (by omega) ?_ ?_ ?_
      · apply le_min (le_min _ _) _
        · clear * - hf0_W hW1 hw₁4; split_ifs <;> omega
        · clear * - hf0_V hd0_V hv₁4 hg2; split_ifs <;> omega
        · clear * - hf0_W hf0_V hd0_V hW1 hW2 hw₁4 hv₁4 hwv1 hg2; split_ifs <;> omega
      · rw [if_neg hB2_ne]
        apply le_min (le_min _ _) _
        · clear * - hSB_f2 hw₂4 hD2_g hg2; omega
        · clear * - hSB_f2 hV1 hD2_g hg2; omega
        · clear * - hSB_f2 hV1 hV2 hw₂4 hv₂4 hD2_g hg2; omega
      · rw [if_neg hB2_ne]
        clear * - hd_eq hB_tot hC_tot hB_sp hC_sp hf0_W hf0_V hd0_V hW1 hV1 hD2_g hSB_f2 hSB_f2g
          hw₁4 hw₂4 hv₁4 hv₂4 hg2 hE2
        split_ifs <;> omega
    · have hfail : C₂.sum + v₂ ≤ B₂.sum + g ∨ C₂.sum + w₂ + v₂ ≤ B₂.sum + g + 3 ∨
          B₀.sum + w₁ ≤ C₀.sum + g + 1 ∨ B₀.sum + w₁ + v₁ ≤ C₀.sum + g + 4 := by
        clear * - hM1C; omega
      clear hM1C
      have hSC_ge : g ≤ C₂.sum := by
        have := multiset_sum_erase hgC1; simp only [Multiset.sum_coe] at this; omega
      have h0_orig := h4_sub4_p3_h0_orig hw₁4 hv₁4 hwv1 hne hd0_W hd0_V hf0_W hf0_V
      have hg_in_B : g ∈ (B₂ : Multiset ℕ).erase g + (C₂ : Multiset ℕ) :=
        Multiset.mem_add.mpr (Or.inr hgC1)
      have hg_in_C : g ∈ (B₂ : Multiset ℕ) + (C₂ : Multiset ℕ).erase g :=
        Multiset.mem_add.mpr (Or.inl hgB)
      by_cases hndW : ¬ g ∣ w₂
      · have hnot_g2w4 : ¬ (g = 2 ∧ w₁ = 4) := by
          intro ⟨hg_2, hw1_4⟩
          have hw2_ge5 : 5 ≤ w₂ := by
            by_contra hlt; have : w₂ = 4 := by omega
            exact hndW (by rw [hg_2, this]; decide)
          clear * - hfail hg_2 hw1_4 hw2_ge5 hwv1 hE2 hB_tot hC_tot hB_sp hC_sp hd0_V hD2_g; omega
        refine h4_sub4_p3_swW (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (g := g) (x := g)
          hf₀ hf₂ hd_eq hg2 hw₂4 hndW hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
          hB_tot hC_tot hB_sp hC_sp hgB hg_in_B (Or.inr ⟨rfl, hbound_B⟩) rfl rfl hne h0_orig
          (by omega) (by omega)
          (by clear * - hE2 hB_tot hC_tot hB_sp hC_sp hw₁4 hw₂4 hD2_g hg2; omega)
          (by clear * - hE2 hB_tot hC_tot hB_sp hC_sp hw₁4 hw₂4 hD2_g hg2 hnot_g2w4; omega)
          (by clear * - hf0_W hf0_V hd0_W hd0_V hE2 hB_tot hC_tot hB_sp hC_sp hw₁4 hw₂4 hv₁4 hD2_g hg2 hnot_g2w4
              split_ifs <;> omega)
      · push Not at hndW
        have hndV : ¬ g ∣ v₂ := by
          intro hdivV
          have hsh := h4_sub4_p3_div_hub_shift hndW hdivV hgSB hgSC (by omega) hne
          have hv2_ge : B₂.sum + g ≤ C₂.sum + v₂ := by
            have hd1 : g ∣ B₂.sum - C₂.sum := Nat.dvd_sub hgSB hgSC
            have hlt : B₂.sum - C₂.sum < v₂ := by omega
            have := h4_sub4_p3_dvd_step hd1 hdivV hlt; omega
          clear * - hsh hv2_ge hfail hE2 hw₁4 hw₂4 hv₁4 hv₂4 hB_tot hC_tot hB_sp hC_sp hD2_g hg2; omega
        have hne_V : B₂.sum ≠ C₂.sum - g + v₂ := by
          intro heq
          have hd1 : g ∣ B₂.sum - C₂.sum := Nat.dvd_sub hgSB hgSC
          have hvg : v₂ = (B₂.sum - C₂.sum) + g := by omega
          exact hndV (by rw [hvg]; exact Nat.dvd_add hd1 (dvd_refl g))
        have hwg : g ≤ w₂ := Nat.le_of_dvd (by omega) hndW
        refine h4_sub4_p3_swV (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (g := g) (y := g)
          hf₀ hf₂ hd_eq hg2 hv₂4 hndV hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
          hB_tot hC_tot hB_sp hC_sp hgC1 hg_in_C
          (Or.inl (le_trans (Nat.mul_le_mul_left g (by omega)) hbound_B)) rfl rfl hne h0_orig
          hne_V ?_ ?_ ?_ ?_
        · clear * - hfail hne_V hE2 hB_tot hC_tot hB_sp hC_sp hw₁4 hw₂4 hv₁4 hv₂4 hD2_g hg2 hwg hSC_ge; omega
        · clear * - hd2_V hg2 hv₂4 hSC_ge; omega
        · clear * - hfail hne_V hE2 hB_tot hC_tot hB_sp hC_sp hd2_V hw₁4 hw₂4 hv₁4 hv₂4 hD2_g hg2 hwg hSC_ge; omega
        · clear * - hfail hne_V hf0_W hf0_V hd0_W hd0_V hE2 hB_tot hC_tot hB_sp hC_sp hw₁4 hw₂4 hv₁4 hv₂4 hD2_g hg2 hwg hSC_ge
          split_ifs <;> omega

/-- Quadrant 1 top-level dispatcher: `3Ai` (`C₂.sum < B₂.sum`, `g ∈ B₂`). -/
private lemma h4_sub4_p3_3Ai
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ g : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hsA2 : 2 ≤ sA) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁) (hwv2 : 9 ≤ w₂ + v₂)
    (hg2 : 2 ≤ g) (hg4 : 4 ≤ g) (hw2_lo : g + 3 ≤ w₂) (hw21 : w₂ ≤ w₁) (hv1_le : v₁ ≤ g + 1)
    (hgB_all : ∀ u ∈ B₂, g ∣ u) (hgC_all : ∀ u ∈ C₂, g ∣ u)
    (hB₀_ge : 3 * B₀.length ≤ B₀.sum) (hC₀_ge : 3 * C₀.length ≤ C₀.sum)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hne : w₁ + B₀.sum ≠ v₁ + (C₀.sum + 1))
    (hd0_W : C₀.sum + 1 ≤ B₀.sum + (w₁ - 2)) (hd0_V : B₀.sum ≤ C₀.sum + 1 + (v₁ - 2))
    (hd2_V : B₂.sum ≤ C₂.sum + (v₂ - 2))
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1) (hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1)
    (hC2_lt_B2 : C₂.sum < B₂.sum) (hC2_pos : 1 ≤ C₂.length)
    (hB2_g : g * B₂.length ≤ B₂.sum) (hC2_g : g * C₂.length ≤ C₂.sum)
    (hgB : g ∈ (B₂ : Multiset ℕ))
    (h2g : g ∈ (B₂ : Multiset ℕ).erase g ∨ (g ∈ (C₂ : Multiset ℕ) ∧ g ∈ (C₂ : Multiset ℕ).erase g)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgSB : g ∣ B₂.sum := List.dvd_sum hgB_all
  have hgSC : g ∣ C₂.sum := List.dvd_sum hgC_all
  have hD2_g : C₂.sum + g ≤ B₂.sum := h4_sub4_p3_dvd_step hgSC hgSB hC2_lt_B2
  have hbound_B : g * (B₂.length + C₂.length + 1) ≤ 2 * B₂.sum := by
    have : g * (B₂.length + C₂.length + 1) = g * B₂.length + g * C₂.length + g := by ring
    omega
  have hgf2_B : g * f₂ ≤ 2 * B₂.sum := by
    have : B₂.length + C₂.length + 1 = f₂ := by omega
    rwa [← this]
  obtain ⟨hSB_f2, hSB_f2g, _⟩ := h4_sub4_p3_linear_S hg2 hf₂ hgf2_B
  have hD2_split : B₂.sum = C₂.sum + g ∨ C₂.sum + 2 * g ≤ B₂.sum := by
    by_cases h : B₂.sum = C₂.sum + g
    · exact Or.inl h
    · right; have hlt : C₂.sum + g < B₂.sum := by omega
      have hd : g ∣ C₂.sum + g := Nat.dvd_add hgSC (dvd_refl g)
      have := h4_sub4_p3_dvd_step hd hgSB hlt; omega
  have hD2_2g_lin : C₂.sum + 2 * g ≤ B₂.sum → f₂ + g ≤ B₂.sum + 1 ∧ (3 ≤ g → f₂ + 2 * g ≤ B₂.sum + 2) := by
    intro h2g_d
    have hgf : g * (f₂ + 1) ≤ 2 * B₂.sum := by
      have : g * (f₂ + 1) = g * B₂.length + g * C₂.length + 2 * g := by
        have : f₂ + 1 = B₂.length + C₂.length + 2 := by omega
        rw [this]; ring
      omega
    exact h4_sub4_p3_linear_S_ge2g hg2 hf₂ hgf
  have hB2_len2 : 2 ≤ B₂.length := by
    by_contra hlt
    have hSC_pos : g ≤ C₂.sum := le_trans (by have := Nat.mul_le_mul_left g hC2_pos; simpa using this) hC2_g
    have hsB : ((B₂ : Multiset ℕ).erase g).sum + g = B₂.sum := by
      have := multiset_sum_erase hgB; simp only [Multiset.sum_coe] at this; exact this
    have hcB : ((B₂ : Multiset ℕ).erase g).card + 1 = B₂.length := by
      have := multiset_card_erase hgB; simp only [Multiset.coe_card] at this; exact this
    have hzero : ((B₂ : Multiset ℕ).erase g).card = 0 := by omega
    have hemp : (B₂ : Multiset ℕ).erase g = 0 := Multiset.card_eq_zero.mp hzero
    rw [hemp, Multiset.sum_zero] at hsB; omega
  obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ ∈ (B₂ : Multiset ℕ).erase g := by
    have hcB : ((B₂ : Multiset ℕ).erase g).card + 1 = B₂.length := by
      have := multiset_card_erase hgB; simp only [Multiset.coe_card] at this; exact this
    exact Multiset.card_pos_iff_exists_mem.mp (by omega)
  obtain ⟨y₁, hy₁, _, _⟩ := h4_sub4_p3_list_min C₂ (List.ne_nil_of_length_pos (by omega)) g
    (fun u hu => Nat.le_of_dvd (by have := hC₂p u hu; omega) (hgC_all u hu))
  by_cases hR0_V : B₀.sum + g + 2 ≤ C₀.sum + v₁
  · by_cases hE1 : w₁ + B₀.sum + g = v₁ + C₀.sum
    · exact h4_sub4_p3_3Ai_E1 hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hg2 hB₀p hB₂p hC₀p hC₂p
        hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp hf0_W
        (hD2_split.imp id (fun h => ⟨h, (hD2_2g_lin h).1⟩)) hSB_f2g hgB hx₂ hy₁ hE1
    · exact h4_sub4_p3_3Ai_R0 hf₀ hf₂ hsA2 hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hwv2 hg2 hB₀_ge hC₀_ge
        hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp hd0_W hd2_V
        hf0_W hf0_V hD2_g hD2_split hSB_f2 hSB_f2g hgB hR0_V hE1 (by clear * - hg4; omega)
  · have hE2 : v₁ + C₀.sum ≤ B₀.sum + g + 1 := by omega
    rcases h2g with hgB2 | ⟨hgC1, hgC2⟩
    · by_cases hE1_2 : w₁ + B₀.sum + g = v₂ + C₀.sum
      · have hw1v2 : 9 ≤ w₁ + v₂ := by clear * - hE1_2 hd0_W hw₁4 hv₂4 hg2; omega
        have hf2_lo : f₂ + g + 3 ≤ B₂.sum + w₂ := by
          rcases hD2_split with hEq | h2g_d
          · clear * - hEq hE1_2 hB_tot hC_tot hB_sp hC_sp hv₁4 hSB_f2g; omega
          · have := (hD2_2g_lin h2g_d).1; omega
        exact h4_sub4_p3_tri3_E1 (Wa := w₁) (Wb := w₂) (Va := v₂) (Vb := v₁) (x₁ := g) (x₂ := x₂) (y₁ := y₁)
          hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₂4 hv₁4 hw1v2 hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
          hB_tot hC_tot hB_sp hC_sp rfl (Multiset.pair_comm v₂ v₁) hgB hx₂ hy₁ hE1_2 (by omega) hf2_lo
      · by_cases hmC : C₂.sum + g + v₁ ≤ B₂.sum ∨ C₂.sum + g + w₂ + v₁ ≤ B₂.sum + 3
        · have h2g_d : C₂.sum + 2 * g ≤ B₂.sum := by
            rcases hD2_split with hEq | h
            · clear * - hmC hEq hw₂4 hv₁4 hg2; omega
            · exact h
          have hS : max f₂ (if B₂.sum - 2 * g = C₂.sum then B₂.sum - 2 * g + 2 else max (B₂.sum - 2 * g) C₂.sum + 1) +
              max f₀ (if B₀.sum + w₂ = C₀.sum + v₁ + 1 then B₀.sum + w₂ + 2 else max (B₀.sum + w₂) (C₀.sum + v₁ + 1) + 1) +
              (2 * g + 1) ≤ d := by
            by_contra hS
            have hf2_ok : f₂ + 2 * g ≤ B₂.sum + 3 ∧ f₂ + 2 * g + 2 ≤ B₂.sum + w₁ ∧ f₂ + 2 * g + 3 ≤ B₂.sum + w₁ := by
              have := (hD2_2g_lin h2g_d).2 (by clear * - hg4; omega); clear * - this hw2_lo hw21 hg4; omega
            have hS_no_f0 : ¬ (max f₂ (if B₂.sum - 2 * g = C₂.sum then B₂.sum - 2 * g + 2 else B₂.sum - 2 * g + 1) +
                (if B₀.sum + w₂ = C₀.sum + v₁ + 1 then B₀.sum + w₂ + 2 else max (B₀.sum + w₂) (C₀.sum + v₁ + 1) + 1) +
                (2 * g + 1) ≤ d) := by
              intro hle; apply hS; clear * - hle hf0_V hv₁4 h2g_d; split_ifs at hle ⊢ <;> omega
            clear * - hS_no_f0 hf2_ok hB_tot hB_sp h2g_d hE2 hw₁4 hw₂4 hv₁4 hg4 hw2_lo hw21
            split_ifs at hS_no_f0 <;> omega
          exact h4_sub4_p3_S1_stC (Wa := w₁) (Wb := w₂) (Va := v₂) (Vb := v₁) (g := g)
            hf₀ hf₂ hd_eq hg2 hw₂4 hv₁4 hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
            hB_tot hC_tot hB_sp hC_sp hgB hgB2 rfl (Multiset.pair_comm v₂ v₁) hS
        · have hnotC : B₂.sum < C₂.sum + g + v₁ ∧ B₂.sum + 3 < C₂.sum + g + w₂ + v₁ := by clear * - hmC; omega
          have hnotB : B₀.sum + g + 2 ≤ C₀.sum + v₂ ∧ B₀.sum + g + 5 ≤ C₀.sum + w₁ + v₂ := by
            clear * - hD2_g hB_tot hC_tot hB_sp hC_sp hw2_lo hw21 hv1_le hg4; omega
          have hB2_ne : B₂.sum - g ≠ C₂.sum + 1 := by rcases hD2_split with h | h <;> omega
          have h0_ne : B₀.sum + g ≠ C₀.sum := by clear * - hE2 hv₁4; omega
          refine h4_sub4_p3_M1_B (Wa := w₁) (Wb := w₂) (Va := v₂) (Vb := v₁) (x := g)
            hf₀ hf₂ hd_eq hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
            hgB rfl (Multiset.pair_comm v₂ v₁) (by omega) ?_ ?_ ?_
          · rw [if_neg h0_ne]
            clear * - hf0_V hE2 hnotB hw₁4 hv₁4 hv₂4 hg2; omega
          · rw [if_neg hB2_ne]
            rcases hD2_split with hEq | h2g_d
            · clear * - hEq hSB_f2g hnotC hw₂4 hv₁4 hg2; omega
            · have h1 := (hD2_2g_lin h2g_d).1
              clear * - h2g_d h1 hnotC hw₂4 hv₁4 hg2; omega
          · rw [if_neg h0_ne, if_neg hB2_ne]
            rcases hD2_split with hEq | h2g_d
            · clear * - hEq hsA2 hd_eq hB_tot hC_tot hB_sp hC_sp hf0_V hE2 hSB_f2g hw₁4 hw₂4 hv₁4 hv₂4 hg2; omega
            · have h1 := (hD2_2g_lin h2g_d).1
              clear * - h2g_d h1 hsA2 hd_eq hB_tot hC_tot hB_sp hC_sp hf0_V hE2 hw₁4 hw₂4 hv₁4 hv₂4 hg2; omega
    · exact h4_sub4_p3_3Ai_E2_2gC hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hg2 hgSB hgSC
        hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
        hne hd0_W hd0_V hd2_V hf0_W hf0_V hD2_g hSB_f2 hSB_f2g hgB hgC1 hgC2 hbound_B hE2

-- =============================================================================
-- Quadrant 2: 3Bi (`B₂.sum < C₂.sum`, `g ∈ C₂`)
-- =============================================================================

/-- `3Bi` Region 0: 1 call to `M1_C(w₁, w₂, v₁, v₂, g)`. -/
private lemma h4_sub4_p3_3Bi_R0
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ g : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁) (hwv2 : 9 ≤ w₂ + v₂) (hg2 : 2 ≤ g)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hd0_V : B₀.sum ≤ C₀.sum + 1 + (v₁ - 2)) (hd2_W : C₂.sum ≤ B₂.sum + (w₂ - 2))
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1) (hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1)
    (hD2_g : B₂.sum + g ≤ C₂.sum) (hSC_f2 : f₂ ≤ C₂.sum) (hSC_f2g : f₂ + g ≤ C₂.sum + 2)
    (hgC : g ∈ (C₂ : Multiset ℕ))
    (hR0_W : C₀.sum + g + 2 ≤ B₀.sum + w₁) (hR0_ne : v₁ + C₀.sum + g ≠ w₁ + B₀.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB2_ne : B₂.sum ≠ C₂.sum - g + 1 := by omega
  refine h4_sub4_p3_M1_C (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (y := g)
    hf₀ hf₂ hd_eq hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
    hgC rfl rfl (by omega) ?_ ?_ ?_
  · apply le_min (le_min _ _) _
    · clear * - hf0_W hR0_W hw₁4; split_ifs <;> omega
    · clear * - hf0_V hd0_V hv₁4 hg2; split_ifs <;> omega
    · clear * - hf0_W hf0_V hd0_V hR0_W hw₁4 hv₁4 hwv1 hg2; split_ifs <;> omega
  · rw [if_neg hB2_ne]
    apply le_min (le_min _ _) _
    · clear * - hSC_f2 hd2_W hD2_g hw₂4 hg2; omega
    · clear * - hSC_f2g hD2_g hv₂4 hg2; omega
    · clear * - hSC_f2 hSC_f2g hd2_W hD2_g hw₂4 hv₂4 hwv2 hg2; omega
  · rw [if_neg hB2_ne]
    clear * - hd_eq hB_tot hC_tot hB_sp hC_sp hf0_W hf0_V hd0_V hR0_W hD2_g hSC_f2 hSC_f2g
      hw₁4 hw₂4 hv₁4 hv₂4 hg2
    split_ifs <;> omega

/-- `3Bi` E1 (`v₁ + C₀.sum + g = w₁ + B₀.sum`): 1 call to `tri3_E1p`. -/
private lemma h4_sub4_p3_3Bi_E1
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ g x₁ y₂ : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂) (hwv1 : 9 ≤ w₁ + v₁)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1) (hSC_f2g : f₂ + g ≤ C₂.sum + 2)
    (hx₁ : x₁ ∈ (B₂ : Multiset ℕ)) (hgC : g ∈ (C₂ : Multiset ℕ)) (hy₂ : y₂ ∈ (C₂ : Multiset ℕ).erase g)
    (hE1 : v₁ + C₀.sum + g = w₁ + B₀.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z :=
  h4_sub4_p3_tri3_E1p (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (x₁ := x₁) (y₁ := g) (y₂ := y₂)
    hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
    hB_tot hC_tot hB_sp hC_sp rfl rfl hx₁ hgC hy₂ hE1 (by omega) (by clear * - hSC_f2g hv₂4; omega)

/-- Quadrant 2 top-level dispatcher: `3Bi` (`B₂.sum < C₂.sum`, `g ∈ C₂`). -/
private lemma h4_sub4_p3_3Bi
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ g : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁) (hwv2 : 9 ≤ w₂ + v₂)
    (hg2 : 2 ≤ g) (hg4 : 4 ≤ g) (hw2_hi : w₂ ≤ 2 * g + 1) (hw21 : w₂ ≤ w₁)
    (hv_lo : g ≤ v₁ ∧ g ≤ v₂ ∧ 2 * g + 1 ≤ v₁ + v₂)
    (hgB_all : ∀ u ∈ B₂, g ∣ u) (hgC_all : ∀ u ∈ C₂, g ∣ u)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hne : w₁ + B₀.sum ≠ v₁ + (C₀.sum + 1))
    (hd0_W : C₀.sum + 1 ≤ B₀.sum + (w₁ - 2)) (hd0_V : B₀.sum ≤ C₀.sum + 1 + (v₁ - 2))
    (hd2_W : C₂.sum ≤ B₂.sum + (w₂ - 2))
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1) (hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1)
    (hB2_lt_C2 : B₂.sum < C₂.sum) (hB2_pos : 1 ≤ B₂.length)
    (hB2_g : g * B₂.length ≤ B₂.sum) (hC2_g : g * C₂.length ≤ C₂.sum)
    (hgC : g ∈ (C₂ : Multiset ℕ)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgSB : g ∣ B₂.sum := List.dvd_sum hgB_all
  have hgSC : g ∣ C₂.sum := List.dvd_sum hgC_all
  have hD2_g : B₂.sum + g ≤ C₂.sum := h4_sub4_p3_dvd_step hgSB hgSC hB2_lt_C2
  have hbound_C : g * (B₂.length + C₂.length + 1) ≤ 2 * C₂.sum := by
    have : g * (B₂.length + C₂.length + 1) = g * B₂.length + g * C₂.length + g := by ring
    omega
  have hgf2_C : g * f₂ ≤ 2 * C₂.sum := by
    have : B₂.length + C₂.length + 1 = f₂ := by omega
    rwa [← this]
  obtain ⟨hSC_f2, hSC_f2g, _⟩ := h4_sub4_p3_linear_S hg2 hf₂ hgf2_C
  have hD2_eq : C₂.sum = B₂.sum + g := by
    by_contra hne_d
    have hlt : B₂.sum + g < C₂.sum := by clear * - hD2_g hne_d; omega
    have hd : g ∣ B₂.sum + g := Nat.dvd_add hgSB (dvd_refl g)
    have := h4_sub4_p3_dvd_step hd hgSC hlt
    clear * - this hd2_W hw2_hi hg4; omega
  have hC2_len2 : 2 ≤ C₂.length := by
    by_contra hlt
    have hSB_pos : g ≤ B₂.sum := le_trans (by have := Nat.mul_le_mul_left g hB2_pos; simpa using this) hB2_g
    have hsC : ((C₂ : Multiset ℕ).erase g).sum + g = C₂.sum := by
      have := multiset_sum_erase hgC; simp only [Multiset.sum_coe] at this; exact this
    have hcC : ((C₂ : Multiset ℕ).erase g).card + 1 = C₂.length := by
      have := multiset_card_erase hgC; simp only [Multiset.coe_card] at this; exact this
    have hzero : ((C₂ : Multiset ℕ).erase g).card = 0 := by omega
    have hemp : (C₂ : Multiset ℕ).erase g = 0 := Multiset.card_eq_zero.mp hzero
    rw [hemp, Multiset.sum_zero] at hsC; omega
  obtain ⟨y₂, hy₂⟩ : ∃ y₂, y₂ ∈ (C₂ : Multiset ℕ).erase g := by
    have hcC : ((C₂ : Multiset ℕ).erase g).card + 1 = C₂.length := by
      have := multiset_card_erase hgC; simp only [Multiset.coe_card] at this; exact this
    exact Multiset.card_pos_iff_exists_mem.mp (by omega)
  obtain ⟨x₁, hx₁, hx₁_ge, _⟩ := h4_sub4_p3_list_min B₂ (List.ne_nil_of_length_pos (by omega)) g
    (fun u hu => Nat.le_of_dvd (by have := hB₂p u hu; omega) (hgB_all u hu))
  have hx₁_dvd : g ∣ x₁ := hgB_all x₁ (Multiset.mem_coe.mp hx₁)
  by_cases hR0_W : C₀.sum + g + 2 ≤ B₀.sum + w₁
  · by_cases hE1 : v₁ + C₀.sum + g = w₁ + B₀.sum
    · exact h4_sub4_p3_3Bi_E1 hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hB₀p hB₂p hC₀p hC₂p
        hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp hf0_W hSC_f2g hx₁ hgC hy₂ hE1
    · exact h4_sub4_p3_3Bi_R0 hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hwv2 hg2 hB₀p hB₂p hC₀p hC₂p
        hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp hd0_V hd2_W hf0_W hf0_V hD2_g hSC_f2 hSC_f2g
        hgC hR0_W hE1
  · have hE2 : w₁ + B₀.sum ≤ C₀.sum + g + 1 := by omega
    have hpin : w₂ = 2 * g + 1 ∧ w₁ + B₀.sum = C₀.sum + g + 1 ∧ v₁ + v₂ = 2 * g + 1 := by
      clear * - hB_tot hC_tot hB_sp hC_sp hD2_eq hE2 hw2_hi hv_lo; omega
    have hndW : ¬ g ∣ w₂ := by
      intro ⟨k, hk⟩
      have hk3 : k ≤ 2 ∨ 3 ≤ k := by omega
      rcases hk3 with hle | hge
      · have : g * k ≤ g * 2 := Nat.mul_le_mul_left g hle
        clear * - this hk hpin hg4; omega
      · have : g * 3 ≤ g * k := Nat.mul_le_mul_left g hge
        clear * - this hk hpin hg4; omega
    have hx_le : x₁ ≤ B₂.sum := by
      have := multiset_sum_erase hx₁; simp only [Multiset.sum_coe] at this; omega
    have hne_W : B₂.sum - x₁ + w₂ ≠ C₂.sum := by
      intro heq
      have hwg' : w₂ = g + x₁ := by clear * - heq hD2_eq hx_le; omega
      exact hndW (by rw [hwg']; exact Nat.dvd_add (dvd_refl g) hx₁_dvd)
    have h0_orig := h4_sub4_p3_h0_orig hw₁4 hv₁4 hwv1 hne hd0_W hd0_V hf0_W hf0_V
    have hg_in_B : g ∈ (B₂ : Multiset ℕ).erase x₁ + (C₂ : Multiset ℕ) := Multiset.mem_add.mpr (Or.inr hgC)
    refine h4_sub4_p3_swW (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (g := g) (x := x₁)
      hf₀ hf₂ hd_eq hg2 hw₂4 hndW hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
      hB_tot hC_tot hB_sp hC_sp hx₁ hg_in_B
      (Or.inl (le_trans (Nat.mul_le_mul_left g (by omega)) hbound_C)) rfl rfl hne h0_orig
      hne_W
      (by clear * - hD2_eq hpin hx₁_ge hx_le hg4; omega)
      (by clear * - hD2_eq hpin hx₁_ge hx_le hv_lo hg4; omega)
      (by clear * - hD2_eq hpin hx₁_ge hx_le hv_lo hg4; omega)
      (by clear * - hf0_W hpin hw21 hB_tot hB_sp hD2_eq hx₁_ge hx_le hg4; split_ifs <;> omega)

-- =============================================================================
-- Additional black-box Part 3 move wrappers for Quadrants 3 & 4 (`3Aii`, `3Bii`)
-- =============================================================================

/-- Part 3 move: `S1_stB_splitA` (`B₃ = 0, C₃ = {g, g}, d₃ = 2*g + 1`, `B₁ = Wb::B₀, C₁ = C₀`,
    `B₂ = B₂, C₂ = 1::Vb::(C₂-g-g)`). -/
private lemma h4_sub4_p3_S1_stB_splitA
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ Wa Wb Va Vb g : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d) (hg2 : 2 ≤ g)
    (hWb4 : 4 ≤ Wb) (hVb4 : 4 ≤ Vb)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hg1 : g ∈ (C₂ : Multiset ℕ)) (hg2_m : g ∈ (C₂ : Multiset ℕ).erase g)
    (hW : ({Wa, Wb} : Multiset ℕ) = {w₁, w₂}) (hV : ({Va, Vb} : Multiset ℕ) = {v₁, v₂})
    (hsum' : max f₀ (if B₀.sum + Wb = C₀.sum then B₀.sum + Wb + 2 else max (B₀.sum + Wb) C₀.sum + 1) +
      max f₂ (if B₂.sum = C₂.sum - 2 * g + Vb + 1 then B₂.sum + 2
        else max B₂.sum (C₂.sum - 2 * g + Vb + 1) + 1) + (2 * g + 1) ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hWs : Wa + Wb = w₁ + w₂ := by have := congrArg Multiset.sum hW; simpa using this
  have hVs : Va + Vb = v₁ + v₂ := by have := congrArg Multiset.sum hV; simpa using this
  have hsC1 : ((C₂ : Multiset ℕ).erase g).sum + g = C₂.sum := by
    have := multiset_sum_erase hg1; simp only [Multiset.sum_coe] at this; exact this
  have hcC1 : ((C₂ : Multiset ℕ).erase g).card + 1 = C₂.length := by
    have := multiset_card_erase hg1; simp only [Multiset.coe_card] at this; exact this
  have hsC2 : (((C₂ : Multiset ℕ).erase g).erase g).sum + g = ((C₂ : Multiset ℕ).erase g).sum := multiset_sum_erase hg2_m
  have hcC2 : (((C₂ : Multiset ℕ).erase g).erase g).card + 1 = ((C₂ : Multiset ℕ).erase g).card := multiset_card_erase hg2_m
  have hsB1 : (Wb ::ₘ (B₀ : Multiset ℕ)).sum = B₀.sum + Wb := by simp only [Multiset.sum_cons, Multiset.sum_coe]; omega
  have hsC2' : (1 ::ₘ Vb ::ₘ ((C₂ : Multiset ℕ).erase g).erase g).sum = C₂.sum - 2 * g + Vb + 1 := by
    simp only [Multiset.sum_cons]; omega
  have hres := h4_sub4_s1_wrap (d := d) (f₁ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := Wa) (V₁ := Va) (d₃ := 2 * g + 1)
    (B₁ := Wb ::ₘ (B₀ : Multiset ℕ)) (B₂ := (B₂ : Multiset ℕ)) (B₃ := 0)
    (C₁ := (C₀ : Multiset ℕ)) (C₂ := 1 ::ₘ Vb ::ₘ ((C₂ : Multiset ℕ).erase g).erase g) (C₃ := {g, g})
    hf₀ hf₂ hd_eq
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega) (fun h => by have := hB₀p u (Multiset.mem_coe.mp h); omega))
    (fun u hu => by have := hB₂p u (Multiset.mem_coe.mp hu); omega)
    (fun u hu => by have := hC₀p u (Multiset.mem_coe.mp hu); omega)
    (fun u hu => (Multiset.mem_cons.mp hu).elim (fun h => by omega) (fun h1' =>
      (Multiset.mem_cons.mp h1').elim (fun h => by omega)
        (fun h2' => by have := multiset_mem_erase_ge (fun t ht => hC₂p t (Multiset.mem_coe.mp ht)) (Multiset.mem_of_mem_erase h2'); omega)))
    (Multiset.mem_cons_self 1 _)
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hc0 hf₀; omega)
    (by simp only [Multiset.card_cons, Multiset.coe_card]; clear * - hcC1 hcC2 hc2; omega)
    (by simp [Multiset.insert_eq_cons])
    (by rw [hsB1]; simp only [Multiset.sum_coe, Multiset.sum_zero]; omega)
    (by rw [hsC2']; simp only [Multiset.sum_coe, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega)
    (by omega) (by simp only [Multiset.sum_zero]; omega)
    (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega)
    (by have ht := edgeAt_star3_B (v₂ := 1) (y₁ := g) (y₂ := g) (by omega) (by omega) (by omega)
        have h1 : 1 + g + g = 2 * g + 1 := by omega
        have h2 : 2 * g + 1 - ({g, g} : Multiset ℕ).sum = 1 := by simp [Multiset.insert_eq_cons]; omega
        have h3 : 2 * g + 1 - (0 : Multiset ℕ).sum = 2 * g + 1 := by simp
        rw [h2, h3, ← h1]; simpa using ht)
    (by rw [hsB1, hsC2']; simp only [Multiset.sum_coe]; exact hsum')
  rcases hres with ⟨p, q, r, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨p, q, r, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, add_zero, Multiset.cons_add, hB_perm]
    have : Wa ::ₘ Wb ::ₘ (Lb_ : Multiset ℕ) = ({Wa, Wb} : Multiset ℕ) + (Lb_ : Multiset ℕ) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [this, hW, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  · rw [hfz]
    have h1 : Va ::ₘ ((C₀ : Multiset ℕ) + 1 ::ₘ Vb ::ₘ ((C₂ : Multiset ℕ).erase g).erase g + {g, g}) =
        ({Va, Vb} : Multiset ℕ) + (((C₀ : Multiset ℕ) + (g ::ₘ g ::ₘ ((C₂ : Multiset ℕ).erase g).erase g)) + {1}) := by
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      simp only [Multiset.add_cons, multiset_add_singleton]
      rw [Multiset.cons_swap 1 Vb, Multiset.cons_swap g Vb, Multiset.cons_swap g Vb,
          Multiset.cons_swap g 1, Multiset.cons_swap g 1]
    rw [h1, Multiset.cons_erase hg2_m, Multiset.cons_erase hg1, hC_perm, hV,
        Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

-- =============================================================================
-- Quadrant 3: 3Aii (`C₂.sum < B₂.sum`, `g ∉ B₂`)
-- =============================================================================

/-- `3Aii` Mode W (`C₂.sum + v₂ ≥ B₂.sum + g + 1`, `B₀.sum + w₁ ≤ C₀.sum + g + 1`). -/
private lemma h4_sub4_p3_3Aii_mW
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ g x₁ : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁)
    (hg2 : 2 ≤ g) (hg4 : 4 ≤ g) (hw2_lo : g + 3 ≤ w₂) (hw2_hi : w₂ ≤ 2 * g + 1)
    (hw21 : w₂ ≤ w₁) (hv1_le : v₁ ≤ g + 1)
    (hgSB : g ∣ B₂.sum) (hgSC : g ∣ C₂.sum)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hne : w₁ + B₀.sum ≠ v₁ + (C₀.sum + 1))
    (hd0_W : C₀.sum + 1 ≤ B₀.sum + (w₁ - 2)) (hd0_V : B₀.sum ≤ C₀.sum + 1 + (v₁ - 2))
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1) (hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1)
    (hD2_g : C₂.sum + g ≤ B₂.sum) (hC2_ge2g : 2 * g ≤ C₂.sum)
    (hSC_f2 : f₂ ≤ C₂.sum)
    (hbound_C : g * (B₂.length + C₂.length) ≤ 2 * C₂.sum)
    (hx₁ : x₁ ∈ (B₂ : Multiset ℕ)) (hx₁_2g : 2 * g ≤ x₁) (hx₁_dvd : g ∣ x₁) (hx₁_half : 2 * x₁ ≤ B₂.sum)
    (hgC1 : g ∈ (C₂ : Multiset ℕ)) (hgC2 : g ∈ (C₂ : Multiset ℕ).erase g)
    (hmW_v2 : B₂.sum + g + 1 ≤ C₂.sum + v₂) (hmW_w1 : B₀.sum + w₁ ≤ C₀.sum + g + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h0_orig := h4_sub4_p3_h0_orig hw₁4 hv₁4 hwv1 hne hd0_W hd0_V hf0_W hf0_V
  have h0_W : max f₀ (if B₀.sum = C₀.sum + 1 then B₀.sum + 2 else max B₀.sum (C₀.sum + 1) + 1) ≤ B₀.sum + w₁ - 1 :=
    le_trans h0_orig (le_trans (min_le_left _ _) (min_le_left _ _))
  have h0_V : max f₀ (if B₀.sum = C₀.sum + 1 then B₀.sum + 2 else max B₀.sum (C₀.sum + 1) + 1) ≤ C₀.sum + 1 + v₁ - 1 :=
    le_trans h0_orig (le_trans (min_le_left _ _) (min_le_right _ _))
  by_cases hdivV : g ∣ v₂
  · have hD2_2g : B₂.sum + 2 * g ≤ C₂.sum + v₂ := by
      have h1 : g ∣ B₂.sum + g := Nat.dvd_add hgSB (dvd_refl g)
      have h2 : g ∣ C₂.sum + v₂ := Nat.dvd_add hgSC hdivV
      have := h4_sub4_p3_dvd_step h1 h2 (by clear * - hmW_v2; omega)
      clear * - this; omega
    have hmW_w2 : B₀.sum + w₂ ≤ C₀.sum + g + 1 := by clear * - hmW_w1 hw21; omega
    by_cases hdivW : g ∣ w₂
    · have hw2_eq : w₂ = 2 * g := by
        rcases hdivW with ⟨k, hk⟩
        have hk1 : 1 < k := by
          by_contra hk_le
          have hk1' : k ≤ 1 := by clear * - hk_le; omega
          have : w₂ ≤ g := by rw [hk]; exact le_trans (Nat.mul_le_mul_left g hk1') (by omega)
          clear * - this hw2_lo; omega
        have hk3 : k < 3 := by
          by_contra hk_ge
          have hk3' : 3 ≤ k := by clear * - hk_ge; omega
          have h3 : g * 3 ≤ w₂ := by rw [hk]; exact Nat.mul_le_mul_left g hk3'
          clear * - h3 hw2_hi hg4; omega
        have : k = 2 := by omega
        rw [hk, this]; ring
      by_cases hS1 : max f₀ (if B₀.sum + w₂ = C₀.sum then B₀.sum + w₂ + 2 else max (B₀.sum + w₂) C₀.sum + 1) +
          max f₂ (if B₂.sum = C₂.sum - 2 * g + v₁ + 1 then B₂.sum + 2
            else max B₂.sum (C₂.sum - 2 * g + v₁ + 1) + 1) + (2 * g + 1) ≤ d
      · exact h4_sub4_p3_S1_stB_splitA (Wa := w₁) (Wb := w₂) (Va := v₂) (Vb := v₁) (g := g)
          hf₀ hf₂ hd_eq hg2 hw₂4 hv₁4 hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
          hgC1 hgC2 rfl (Multiset.pair_comm v₂ v₁) hS1
      · exfalso
        have h2_lt : C₂.sum - 2 * g + v₁ + 1 < B₂.sum := by clear * - hD2_g hC2_ge2g hv1_le hg4; omega
        have h2e : max f₂ (if B₂.sum = C₂.sum - 2 * g + v₁ + 1 then B₂.sum + 2
            else max B₂.sum (C₂.sum - 2 * g + v₁ + 1) + 1) = B₂.sum + 1 := by
          clear * - h2_lt hD2_g hSC_f2; split_ifs <;> omega
        have hS1' : B₀.sum + w₁ + w₂ < max f₀ (if B₀.sum + w₂ = C₀.sum then B₀.sum + w₂ + 2 else max (B₀.sum + w₂) C₀.sum + 1) + (2 * g + 2) := by
          rw [h2e] at hS1; clear * - hS1 hB_tot hB_sp; omega
        have hv2_ub : C₂.sum + v₂ ≤ B₂.sum + 3 * g - 2 := by
          have h0_le : max f₀ (if B₀.sum + w₂ = C₀.sum then B₀.sum + w₂ + 2 else max (B₀.sum + w₂) C₀.sum + 1) ≤ C₀.sum + g + 2 := by
            clear * - hmW_w1 hmW_w2 hf0_W; split_ifs <;> omega
          clear * - hS1' h0_le hB_tot hC_tot hB_sp hC_sp hv₁4 hg2; omega
        have hv2_eq : C₂.sum + v₂ = B₂.sum + 2 * g := by
          have h1 : g ∣ B₂.sum + 2 * g := Nat.dvd_add hgSB (dvd_mul_left g 2)
          have h2 : g ∣ C₂.sum + v₂ := Nat.dvd_add hgSC hdivV
          by_contra hne_v
          have := h4_sub4_p3_dvd_step h1 h2 (by clear * - hD2_2g hne_v; omega)
          clear * - this hv2_ub hg2; omega
        clear * - hw2_eq hv2_eq hB_tot hC_tot hB_sp hC_sp hne; omega
    · have hw2_le : w₂ ≤ 2 * g + 2 := by clear * - hw2_hi; omega
      have hB2ne : B₂.sum - x₁ + w₂ ≠ C₂.sum := by
        intro heq
        have h1 : g ∣ B₂.sum - x₁ := Nat.dvd_sub hgSB hx₁_dvd
        have h2 : w₂ = C₂.sum - (B₂.sum - x₁) := by clear * - heq hx₁_half; omega
        exact hdivW (h2 ▸ Nat.dvd_sub hgSC h1)
      have hhg : g ∈ (B₂ : Multiset ℕ).erase x₁ + (C₂ : Multiset ℕ) :=
        Multiset.mem_add.mpr (Or.inr hgC1)
      refine h4_sub4_p3_swW (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (g := g) (x := x₁)
        hf₀ hf₂ hd_eq hg2 hw₂4 hdivW hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
        hB_tot hC_tot hB_sp hC_sp hx₁ hhg (Or.inl hbound_C) rfl rfl hne h0_orig hB2ne ?_ ?_ ?_ ?_
      · clear * - hx₁_2g hx₁_half hw2_le hD2_g hw₂4 hg2; omega
      · clear * - hx₁_2g hx₁_half hw2_le hD2_g hD2_2g hw₂4 hg2; omega
      · clear * - hx₁_2g hx₁_half hw2_le hD2_g hD2_2g hw₂4 hg2; omega
      · clear * - h0_W h0_V hx₁_2g hx₁_half hw2_le hD2_g hD2_2g hmW_w1 hmW_w2 hB_tot hC_tot hB_sp hC_sp
          hw₁4 hw₂4 hv₁4 hv₂4 hg2
        omega
  · have hB2ne : B₂.sum ≠ C₂.sum - g + v₂ := by
      intro heq
      have h1 : g ∣ C₂.sum - g := Nat.dvd_sub hgSC (dvd_refl g)
      have h2 : v₂ = B₂.sum - (C₂.sum - g) := by clear * - heq hD2_g; omega
      exact hdivV (h2 ▸ Nat.dvd_sub hgSB h1)
    have hhg : g ∈ (B₂ : Multiset ℕ) + (C₂ : Multiset ℕ).erase g :=
      Multiset.mem_add.mpr (Or.inr hgC2)
    have hbound_B : g * (B₂.length + C₂.length) ≤ 2 * B₂.sum := by clear * - hbound_C hD2_g; omega
    refine h4_sub4_p3_swV (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (g := g) (y := g)
      hf₀ hf₂ hd_eq hg2 hv₂4 hdivV hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
      hB_tot hC_tot hB_sp hC_sp hgC1 hhg (Or.inl hbound_B) rfl rfl hne h0_orig hB2ne ?_ ?_ ?_ ?_
    · clear * - hmW_v2 hmW_w1 hB_tot hC_tot hB_sp hC_sp hD2_g hC2_ge2g hv₁4 hw₂4 hg2; omega
    · clear * - hmW_v2 hD2_g hC2_ge2g hg2; omega
    · clear * - hmW_v2 hmW_w1 hB_tot hC_tot hB_sp hC_sp hD2_g hC2_ge2g hv₁4 hw₂4 hg2; omega
    · clear * - h0_W h0_V hmW_v2 hmW_w1 hB_tot hC_tot hB_sp hC_sp hD2_g hC2_ge2g hw₁4 hw₂4 hv₁4 hv₂4 hg2; omega

/-- `3Aii` Mode V (`C₂.sum + v₂ ≤ B₂.sum + g`): `swV` or `swW` (under `v₁ ≤ g + 1`). -/
private lemma h4_sub4_p3_3Aii_mV
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ g x₁ : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁)
    (hg2 : 2 ≤ g) (hv1_le : v₁ ≤ g + 1) (hgSB : g ∣ B₂.sum) (hgSC : g ∣ C₂.sum)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hne : w₁ + B₀.sum ≠ v₁ + (C₀.sum + 1))
    (hd0_W : C₀.sum + 1 ≤ B₀.sum + (w₁ - 2)) (hd0_V : B₀.sum ≤ C₀.sum + 1 + (v₁ - 2))
    (hd2_V : B₂.sum ≤ C₂.sum + (v₂ - 2))
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1) (hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1)
    (hD2_g : C₂.sum + g ≤ B₂.sum) (hC2_ge2g : 2 * g ≤ C₂.sum)
    (hbound_C : g * (B₂.length + C₂.length) ≤ 2 * C₂.sum)
    (hx₁ : x₁ ∈ (B₂ : Multiset ℕ)) (hx₁_2g : 2 * g ≤ x₁) (hx₁_dvd : g ∣ x₁)
    (hx₁_half : 2 * x₁ ≤ B₂.sum)
    (hgC1 : g ∈ (C₂ : Multiset ℕ)) (hgC2 : g ∈ (C₂ : Multiset ℕ).erase g)
    (hmV : C₂.sum + v₂ ≤ B₂.sum + g) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h0_orig := h4_sub4_p3_h0_orig hw₁4 hv₁4 hwv1 hne hd0_W hd0_V hf0_W hf0_V
  have h0_W : max f₀ (if B₀.sum = C₀.sum + 1 then B₀.sum + 2 else max B₀.sum (C₀.sum + 1) + 1) ≤ B₀.sum + w₁ - 1 :=
    le_trans h0_orig (le_trans (min_le_left _ _) (min_le_left _ _))
  have h0_V : max f₀ (if B₀.sum = C₀.sum + 1 then B₀.sum + 2 else max B₀.sum (C₀.sum + 1) + 1) ≤ C₀.sum + 1 + v₁ - 1 :=
    le_trans h0_orig (le_trans (min_le_left _ _) (min_le_right _ _))
  by_cases hdivV : g ∣ v₂
  · have hv2_eq : C₂.sum + v₂ = B₂.sum + g := by
      have hlt : B₂.sum < C₂.sum + v₂ := by clear * - hd2_V hv₂4; omega
      have h2 : g ∣ C₂.sum + v₂ := Nat.dvd_add hgSC hdivV
      have := h4_sub4_p3_dvd_step hgSB h2 hlt
      clear * - this hmV; omega
    have hswW : ¬ g ∣ w₂ ∧ (w₂ < x₁ ∨ (x₁ = 2 * g ∧ w₂ + 2 ≤ 3 * g)) := by
      by_contra hswW
      have hw2_lt_2g : w₂ ≤ 2 * g - 1 := by
        clear * - hv1_le hd0_W hv2_eq hB_tot hC_tot hB_sp hC_sp hw₁4 hg2; omega
      have hdivW : g ∣ w₂ := by
        by_contra hnd; exact hswW ⟨hnd, Or.inl (by clear * - hw2_lt_2g hx₁_2g hg2; omega)⟩
      rcases hdivW with ⟨k, hk⟩
      have hk_eq : k = 1 := by
        have h1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by clear * - h0; omega
          rw [hk0] at hk; clear * - hk hw₂4; omega
        have h2 : k < 2 := by
          by_contra hge
          have h2g : g * 2 ≤ w₂ := by rw [hk]; exact Nat.mul_le_mul_left g (by omega)
          clear * - h2g hw2_lt_2g hg2; omega
        omega
      have hw2_eq : w₂ = g := by rw [hk, hk_eq]; ring
      clear * - hw2_eq hv2_eq hB_tot hC_tot hB_sp hC_sp hne; omega
    have hB2ne : B₂.sum - x₁ + w₂ ≠ C₂.sum := by
      intro heq
      have h1 : g ∣ B₂.sum - x₁ := Nat.dvd_sub hgSB hx₁_dvd
      have h2 : w₂ = C₂.sum - (B₂.sum - x₁) := by clear * - heq hx₁_half; omega
      exact hswW.1 (h2 ▸ Nat.dvd_sub hgSC h1)
    have hhg : g ∈ (B₂ : Multiset ℕ).erase x₁ + (C₂ : Multiset ℕ) :=
      Multiset.mem_add.mpr (Or.inr hgC1)
    refine h4_sub4_p3_swW (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (g := g) (x := x₁)
      hf₀ hf₂ hd_eq hg2 hw₂4 hswW.1 hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
      hB_tot hC_tot hB_sp hC_sp hx₁ hhg (Or.inl hbound_C) rfl rfl hne h0_orig hB2ne ?_ ?_ ?_ ?_
    · clear * - hswW hx₁_2g hx₁_half hD2_g hw₂4 hg2; rcases hswW.2 with h | ⟨h1, h2⟩ <;> omega
    · clear * - hswW hx₁_2g hx₁_half hD2_g hv2_eq hw₂4 hg2; rcases hswW.2 with h | ⟨h1, h2⟩ <;> omega
    · clear * - hswW hx₁_2g hx₁_half hD2_g hv2_eq hw₂4 hg2; rcases hswW.2 with h | ⟨h1, h2⟩ <;> omega
    · clear * - h0_W h0_V hswW hx₁_2g hx₁_half hD2_g hv2_eq hB_tot hC_tot hB_sp hC_sp hw₁4 hw₂4 hv₁4 hg2
      rcases hswW.2 with h | ⟨h1, h2⟩ <;> omega
  · have hB2ne : B₂.sum ≠ C₂.sum - g + v₂ := by
      intro heq
      have h1 : g ∣ C₂.sum - g := Nat.dvd_sub hgSC (dvd_refl g)
      have h2 : v₂ = B₂.sum - (C₂.sum - g) := by clear * - heq hD2_g; omega
      exact hdivV (h2 ▸ Nat.dvd_sub hgSB h1)
    have hhg : g ∈ (B₂ : Multiset ℕ) + (C₂ : Multiset ℕ).erase g :=
      Multiset.mem_add.mpr (Or.inr hgC2)
    have hbound_B : g * (B₂.length + C₂.length) ≤ 2 * B₂.sum := by clear * - hbound_C hD2_g; omega
    refine h4_sub4_p3_swV (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (g := g) (y := g)
      hf₀ hf₂ hd_eq hg2 hv₂4 hdivV hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
      hB_tot hC_tot hB_sp hC_sp hgC1 hhg (Or.inl hbound_B) rfl rfl hne h0_orig hB2ne ?_ ?_ ?_ ?_
    · clear * - hmV hD2_g hC2_ge2g hw₂4 hg2; omega
    · clear * - hmV hd2_V hD2_g hC2_ge2g hv₂4 hg2; omega
    · clear * - hmV hd2_V hD2_g hC2_ge2g hw₂4 hv₂4 hg2; omega
    · clear * - h0_W h0_V hmV hD2_g hC2_ge2g hB_tot hC_tot hB_sp hC_sp hw₁4 hw₂4 hv₁4 hv₂4 hg2; omega

/-- Quadrant 3 top-level dispatcher: `3Aii` (`C₂.sum < B₂.sum`, `g ∉ B₂`). -/
private lemma h4_sub4_p3_3Aii
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ g : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁) (hwv2 : 9 ≤ w₂ + v₂)
    (hg2 : 2 ≤ g) (hg4 : 4 ≤ g) (hw2_lo : g + 3 ≤ w₂) (hw2_hi : w₂ ≤ 2 * g + 1)
    (hw21 : w₂ ≤ w₁) (hv1_le : v₁ ≤ g + 1)
    (hgB_all : ∀ u ∈ B₂, g ∣ u) (hgC_all : ∀ u ∈ C₂, g ∣ u)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hne : w₁ + B₀.sum ≠ v₁ + (C₀.sum + 1))
    (hd0_W : C₀.sum + 1 ≤ B₀.sum + (w₁ - 2)) (hd0_V : B₀.sum ≤ C₀.sum + 1 + (v₁ - 2))
    (hd2_V : B₂.sum ≤ C₂.sum + (v₂ - 2))
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1) (hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1)
    (hC2_lt_B2 : C₂.sum < B₂.sum) (hB2_pos : 1 ≤ B₂.length)
    (hC2_g : g * C₂.length ≤ C₂.sum) (hB2_lt_rs : B₂.sum < g * (B₂.length + C₂.length))
    (hg_notB : g ∉ (B₂ : Multiset ℕ))
    (hgC1 : g ∈ (C₂ : Multiset ℕ)) (hgC2 : g ∈ (C₂ : Multiset ℕ).erase g) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgSB : g ∣ B₂.sum := List.dvd_sum hgB_all
  have hgSC : g ∣ C₂.sum := List.dvd_sum hgC_all
  have hD2_g : C₂.sum + g ≤ B₂.sum := h4_sub4_p3_dvd_step hgSC hgSB hC2_lt_B2
  have hB2_2g : ∀ u ∈ B₂, 2 * g ≤ u := by
    intro u hu
    have hd := hgB_all u hu
    have hge : g ≤ u := Nat.le_of_dvd (by have := hB₂p u hu; omega) hd
    have hne_g : u ≠ g := fun h => hg_notB (h ▸ Multiset.mem_coe.mpr hu)
    have := h4_sub4_p3_dvd_step (dvd_refl g) hd (by omega)
    omega
  have hB2_sum_2g : 2 * g * B₂.length ≤ B₂.sum := h4_list_sum_ge_mul B₂ hB2_2g
  have hr_lt_s : B₂.length + 1 ≤ C₂.length := by
    by_contra hge
    have hle : B₂.length + C₂.length ≤ 2 * B₂.length := by omega
    have h1 : g * (B₂.length + C₂.length) ≤ g * (2 * B₂.length) := Nat.mul_le_mul_left g hle
    have h2 : g * (2 * B₂.length) = 2 * g * B₂.length := by ring
    omega
  have hr_ge2 : 2 ≤ B₂.length := by
    by_contra hlt
    have hr1 : B₂.length = 1 := by omega
    have h1 : B₂.sum < g * (1 + C₂.length) := by rwa [hr1] at hB2_lt_rs
    have h2 : g * (1 + C₂.length) = g + g * C₂.length := by ring
    omega
  have hC2_ge2g : 2 * g ≤ C₂.sum := by
    have : g * 2 ≤ g * C₂.length := Nat.mul_le_mul_left g (by omega)
    omega
  have hbound_C : g * (B₂.length + C₂.length) ≤ 2 * C₂.sum := by
    have hle : B₂.length + C₂.length ≤ 2 * C₂.length := by omega
    calc g * (B₂.length + C₂.length) ≤ g * (2 * C₂.length) := Nat.mul_le_mul_left g hle
      _ = 2 * (g * C₂.length) := by ring
      _ ≤ 2 * C₂.sum := by omega
  have hgf2_C : g * f₂ ≤ 2 * C₂.sum := by
    have hle : f₂ ≤ 2 * C₂.length := by clear * - hr_lt_s hc2 hf₂; omega
    calc g * f₂ ≤ g * (2 * C₂.length) := Nat.mul_le_mul_left g hle
      _ = 2 * (g * C₂.length) := by ring
      _ ≤ 2 * C₂.sum := by omega
  have hSC_f2g : f₂ + g ≤ C₂.sum + 2 := by
    have hprod : 2 * (f₂ + g) ≤ g * f₂ + 4 := by
      have : 0 ≤ (g - 2) * (f₂ - 2) := Nat.zero_le _
      have heq : (g - 2) * (f₂ - 2) + 2 * (f₂ + g) = g * f₂ + 4 := by
        zify [hg2, show 2 ≤ f₂ by omega]; ring
      omega
    omega
  have hSC_f2 : f₂ ≤ C₂.sum := by clear * - hSC_f2g hg2; omega
  obtain ⟨x₁, hx₁, hx₁_2g, hx₁_mul⟩ := h4_sub4_p3_list_min B₂ (List.ne_nil_of_length_pos (by omega)) (2 * g) hB2_2g
  have hx₁_dvd : g ∣ x₁ := hgB_all x₁ (Multiset.mem_coe.mp hx₁)
  have hx₁_half : 2 * x₁ ≤ B₂.sum := le_trans (Nat.mul_le_mul_right x₁ hr_ge2) hx₁_mul
  by_cases hE1p : v₁ + C₀.sum + g = w₁ + B₀.sum
  · exact h4_sub4_p3_tri3_E1p (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (x₁ := x₁) (y₁ := g) (y₂ := g)
      hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2
      hB_tot hC_tot hB_sp hC_sp rfl rfl hx₁ hgC1 hgC2 hE1p
      (by clear * - hf0_V hg2; omega) (by clear * - hSC_f2g hv₂4 hC2_ge2g; omega)
  · by_cases hmV : C₂.sum + v₂ ≤ B₂.sum + g
    · exact h4_sub4_p3_3Aii_mV hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hg2 hv1_le hgSB hgSC
        hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
        hne hd0_W hd0_V hd2_V hf0_W hf0_V hD2_g hC2_ge2g hbound_C hx₁ hx₁_2g hx₁_dvd hx₁_half hgC1 hgC2 hmV
    · have hmW_v2 : B₂.sum + g + 1 ≤ C₂.sum + v₂ := by omega
      by_cases hmW_w1 : B₀.sum + w₁ ≤ C₀.sum + g + 1
      · exact h4_sub4_p3_3Aii_mW hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hg2 hg4 hw2_lo hw2_hi hw21 hv1_le hgSB hgSC
          hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
          hne hd0_W hd0_V hf0_W hf0_V hD2_g hC2_ge2g hSC_f2 hbound_C hx₁ hx₁_2g hx₁_dvd hx₁_half hgC1 hgC2
          hmW_v2 hmW_w1
      · refine h4_sub4_p3_M1_C (Wa := w₁) (Wb := w₂) (Va := v₁) (Vb := v₂) (y := g)
          hf₀ hf₂ hd_eq hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
          hgC1 rfl rfl (by omega) ?_ ?_ ?_
        · apply le_min (le_min _ _) _
          · clear * - hf0_W hmW_w1 hw₁4 hg2; split_ifs <;> omega
          · clear * - hf0_V hd0_V hmW_w1 hv₁4 hg2; split_ifs <;> omega
          · clear * - hf0_W hf0_V hd0_V hmW_w1 hw₁4 hv₁4 hwv1 hg2; split_ifs <;> omega
        · have hB2_ne : B₂.sum ≠ C₂.sum - g + 1 := by clear * - hD2_g hC2_ge2g hg2; omega
          rw [if_neg hB2_ne]
          apply le_min (le_min _ _) _
          · clear * - hD2_g hC2_ge2g hSC_f2 hw₂4 hg2; omega
          · clear * - hD2_g hmW_v2 hC2_ge2g hSC_f2 hv₂4 hg2; omega
          · clear * - hD2_g hmW_v2 hC2_ge2g hSC_f2 hw₂4 hv₂4 hwv2 hg2; omega
        · have hB2_ne : B₂.sum ≠ C₂.sum - g + 1 := by clear * - hD2_g hC2_ge2g hg2; omega
          rw [if_neg hB2_ne]
          clear * - hd_eq hB_tot hC_tot hB_sp hC_sp hf0_W hf0_V hd0_V hmW_w1 hmW_v2 hD2_g hC2_ge2g hSC_f2
            hw₁4 hw₂4 hv₁4 hv₂4 hg2
          split_ifs <;> omega

-- =============================================================================
-- Part 3 top-level dispatcher: `h4_sub4_M1_exec_c0_badgcd`
-- =============================================================================

/-- Extract 3 copies of `g` from `s = B + C` when every element is `> 0`, divisible by `g ≥ 2`,
    and `s.sum + 3 * g ≤ 2 * g * s.card`. -/
private lemma h4_sub4_p3_three_g_split {B C : Multiset ℕ} {g : ℕ}
    (hg2 : 2 ≤ g)
    (hdvdB : ∀ u ∈ B, g ∣ u) (hdvdC : ∀ u ∈ C, g ∣ u)
    (hposB : ∀ u ∈ B, 0 < u) (hposC : ∀ u ∈ C, 0 < u)
    (hsum : B.sum + C.sum + 3 * g ≤ 2 * g * (B.card + C.card)) :
    (g ∈ B → g ∈ B.erase g ∨ (g ∈ C ∧ g ∈ C.erase g)) ∧
    (g ∉ B → g ∈ C ∧ g ∈ C.erase g) := by
  set s := B + C
  have hs_sum : s.sum = B.sum + C.sum := Multiset.sum_add B C
  have hs_card : s.card = B.card + C.card := Multiset.card_add B C
  have hdvd : ∀ u ∈ s, g ∣ u := fun u hu => (Multiset.mem_add.mp hu).elim (hdvdB u) (hdvdC u)
  have hpos : ∀ u ∈ s, 0 < u := fun u hu => (Multiset.mem_add.mp hu).elim (hposB u) (hposC u)
  have hg1 : g ∈ s := h4_sub4_mem_of_dvd_sum_lt hdvd hpos (by rw [hs_sum, hs_card]; clear * - hsum hg2; omega)
  have hs1_sum : (s.erase g).sum + g = s.sum := multiset_sum_erase hg1
  have hs1_card : (s.erase g).card + 1 = s.card := multiset_card_erase hg1
  have hg2_m : g ∈ s.erase g := h4_sub4_mem_of_dvd_sum_lt
    (fun u hu => hdvd u (Multiset.mem_of_mem_erase hu))
    (fun u hu => hpos u (Multiset.mem_of_mem_erase hu))
    (by have hmul : 2 * g * s.card = 2 * g * (s.erase g).card + 2 * g := by rw [← hs1_card]; ring
        rw [hs_sum] at hs1_sum; rw [hs_card] at hmul; clear * - hsum hs1_sum hmul hg2; omega)
  have hs2_sum : ((s.erase g).erase g).sum + g = (s.erase g).sum := multiset_sum_erase hg2_m
  have hs2_card : ((s.erase g).erase g).card + 1 = (s.erase g).card := multiset_card_erase hg2_m
  have hg3 : g ∈ (s.erase g).erase g := h4_sub4_mem_of_dvd_sum_lt
    (fun u hu => hdvd u (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hu)))
    (fun u hu => hpos u (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hu)))
    (by have hmul : 2 * g * s.card = 2 * g * ((s.erase g).erase g).card + 4 * g := by
          rw [← hs1_card, ← hs2_card]; ring
        rw [hs_sum] at hs1_sum; rw [hs_card] at hmul; clear * - hsum hs1_sum hs2_sum hmul hg2; omega)
  have hcnt : 3 ≤ Multiset.count g B + Multiset.count g C := by
    have h1 : 1 ≤ Multiset.count g ((s.erase g).erase g) := Multiset.count_pos.mpr hg3
    have h2 : Multiset.count g ((s.erase g).erase g) = Multiset.count g s - 2 := by
      rw [Multiset.count_erase_self, Multiset.count_erase_self]; omega
    have h3 : Multiset.count g s = Multiset.count g B + Multiset.count g C := Multiset.count_add g B C
    omega
  refine ⟨fun hB => ?_, fun hnotB => ?_⟩
  · by_cases hB2 : 2 ≤ Multiset.count g B
    · left; exact Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
    · right
      have hC2 : 2 ≤ Multiset.count g C := by omega
      exact ⟨Multiset.count_pos.mp (by omega), Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)⟩
  · have hB0 : Multiset.count g B = 0 := Multiset.count_eq_zero.mpr hnotB
    have hC2 : 2 ≤ Multiset.count g C := by omega
    exact ⟨Multiset.count_pos.mp (by omega), Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)⟩

/-- Part 3 top-level dispatcher: handles `B₂.sum ≠ C₂.sum` and `¬ hgcd` by routing into `3Ai`/`3Aii`/`3Bi`. -/
private lemma h4_sub4_M1_exec_c0_badgcd
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ t : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hsA2 : 2 ≤ sA) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁) (hwv2 : 9 ≤ w₂ + v₂)
    (ht4 : 4 ≤ t) (hB₂t : ∀ u ∈ B₂, t ≤ u) (hC₂t : ∀ u ∈ C₂, u = t)
    (hw2_lo : t + 3 ≤ w₂) (hw2_hi : w₂ ≤ 2 * t + 1) (hw21 : w₂ ≤ w₁)
    (hv_lo : t ≤ v₁ ∧ t ≤ v₂ ∧ 2 * t + 1 ≤ v₁ + v₂) (hv_bound : v₁ ≤ t + 1 ∨ v₂ = t)
    (hB₀_ge : 3 * B₀.length ≤ B₀.sum) (hC₀_ge : 3 * C₀.length ≤ C₀.sum)
    (hB₀p : ∀ u ∈ B₀, 3 ≤ u) (hB₂p : ∀ u ∈ B₂, 2 ≤ u)
    (hC₀p : ∀ u ∈ C₀, 3 ≤ u) (hC₂p : ∀ u ∈ C₂, 2 ≤ u)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hB_sp : B₀.sum + B₂.sum = Lb_.sum) (hC_sp : C₀.sum + C₂.sum = Lc_.sum)
    (hne : w₁ + B₀.sum ≠ v₁ + (C₀.sum + 1))
    (hd0_W : C₀.sum + 1 ≤ B₀.sum + (w₁ - 2)) (hd0_V : B₀.sum ≤ C₀.sum + 1 + (v₁ - 2))
    (hd2_W : C₂.sum ≤ B₂.sum + (w₂ - 2)) (hd2_V : B₂.sum ≤ C₂.sum + (v₂ - 2))
    (hf0_W : f₀ ≤ B₀.sum + w₁ - 1) (hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1)
    (hB2_ne_C2 : B₂.sum ≠ C₂.sum)
    (hnot_gcd : ¬ (if (C₂ : Multiset ℕ).sum < (B₂ : Multiset ℕ).sum
      then ((B₂ : Multiset ℕ) + (((B₂ : Multiset ℕ).sum - (C₂ : Multiset ℕ).sum) ::ₘ (C₂ : Multiset ℕ))).gcd *
          ((B₂ : Multiset ℕ).card + (C₂ : Multiset ℕ).card) ≤ (B₂ : Multiset ℕ).sum
      else ((C₂ : Multiset ℕ) + (((C₂ : Multiset ℕ).sum - (B₂ : Multiset ℕ).sum) ::ₘ (B₂ : Multiset ℕ))).gcd *
          ((C₂ : Multiset ℕ).card + (B₂ : Multiset ℕ).card) ≤ (C₂ : Multiset ℕ).sum)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hlt : C₂.sum < B₂.sum
  · have hlt' : (C₂ : Multiset ℕ).sum < (B₂ : Multiset ℕ).sum := by simpa using hlt
    rw [if_pos hlt'] at hnot_gcd
    simp only [Multiset.sum_coe, Multiset.coe_card, not_le] at hnot_gcd
    set g := ((B₂ : Multiset ℕ) + ((B₂.sum - C₂.sum) ::ₘ (C₂ : Multiset ℕ))).gcd
    have hgB_all : ∀ u ∈ B₂, g ∣ u := fun u hu =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hu)))
    have hgC_all : ∀ u ∈ C₂, g ∣ u := fun u hu =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hu))))
    have hB2_pos : 1 ≤ B₂.length := by
      by_contra h0
      have hB0 : B₂.sum = 0 := List.sum_eq_zero (fun u hu => absurd (List.length_pos_of_mem hu) (by clear * - h0; omega))
      clear * - hB0 hlt; omega
    have hC2_pos : 1 ≤ C₂.length := by
      by_contra h0
      have hC0 : C₂.length = 0 := by clear * - h0; omega
      have hB2_ge_g : g * B₂.length ≤ B₂.sum :=
        h4_list_sum_ge_mul B₂ (fun u hu => Nat.le_of_dvd (by have := hB₂p u hu; clear * - this; omega) (hgB_all u hu))
      rw [hC0, add_zero] at hnot_gcd; clear * - hnot_gcd hB2_ge_g; omega
    have hg2 : 2 ≤ g := by
      by_contra hlt2
      have hg_le1 : g ≤ 1 := by clear * - hlt2; omega
      have h1 : g * (B₂.length + C₂.length) ≤ B₂.length + C₂.length := by
        calc g * (B₂.length + C₂.length) ≤ 1 * (B₂.length + C₂.length) := Nat.mul_le_mul_right _ hg_le1
          _ = B₂.length + C₂.length := one_mul _
      have hB2_ge2 : 2 * B₂.length ≤ B₂.sum := h4_list_sum_ge_mul B₂ hB₂p
      have hC2_ge2 : 2 * C₂.length ≤ C₂.sum := h4_list_sum_ge_mul C₂ hC₂p
      clear * - h1 hB2_ge2 hC2_ge2 hnot_gcd hlt; omega
    have hg_eq_t : g = t := by
      by_contra hg_ne_t
      have h0_lt : 0 < C₂.length := by clear * - hC2_pos; omega
      have ht_mem : t ∈ C₂ := by
        have hmem : C₂[0]'h0_lt ∈ C₂ := List.getElem_mem h0_lt
        rwa [hC₂t _ hmem] at hmem
      obtain ⟨k, hk⟩ := hgC_all t ht_mem
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · simp at hk; clear * - hk ht4; omega
        · simp at hk; exact absurd hk.symm hg_ne_t
        · exact Nat.le_add_left 2 k
      have h2g_le_t : 2 * g ≤ t := by
        calc 2 * g = g * 2 := Nat.mul_comm 2 g
          _ ≤ g * k := Nat.mul_le_mul_left g hk2
          _ = t := hk.symm
      have hB2_2g : 2 * g * B₂.length ≤ B₂.sum :=
        h4_list_sum_ge_mul B₂ (fun u hu => le_trans h2g_le_t (hB₂t u hu))
      have hC2_2g : 2 * g * C₂.length ≤ C₂.sum :=
        h4_list_sum_ge_mul C₂ (fun u hu => by rw [hC₂t u hu]; exact h2g_le_t)
      have h2g_add : 2 * (g * (B₂.length + C₂.length)) = 2 * g * B₂.length + 2 * g * C₂.length := by ring
      clear * - hB2_2g hC2_2g hlt hnot_gcd h2g_add; omega
    have hB2_g : g * B₂.length ≤ B₂.sum :=
      h4_list_sum_ge_mul B₂ (fun u hu => Nat.le_of_dvd (by have := hB₂p u hu; clear * - this; omega) (hgB_all u hu))
    have hC2_g : g * C₂.length ≤ C₂.sum :=
      h4_list_sum_ge_mul C₂ (fun u hu => Nat.le_of_dvd (by have := hC₂p u hu; clear * - this; omega) (hgC_all u hu))
    have hgSB : g ∣ B₂.sum := List.dvd_sum hgB_all
    have hgSC : g ∣ C₂.sum := List.dvd_sum hgC_all
    have hD2_g : C₂.sum + g ≤ B₂.sum := h4_sub4_p3_dvd_step hgSC hgSB hlt
    have hv1_le : v₁ ≤ g + 1 := by
      rcases hv_bound with h | h
      · clear * - h hg_eq_t; omega
      · clear * - h hg_eq_t hD2_g hd2_V ht4; omega
    have hB2_le_rs : B₂.sum + g ≤ g * (B₂.length + C₂.length) :=
      h4_sub4_p3_dvd_step hgSB (dvd_mul_right g _) hnot_gcd
    have h3g := h4_sub4_p3_three_g_split (B := (B₂ : Multiset ℕ)) (C := (C₂ : Multiset ℕ)) (g := g) hg2
      (fun u hu => hgB_all u (Multiset.mem_coe.mp hu)) (fun u hu => hgC_all u (Multiset.mem_coe.mp hu))
      (fun u hu => by have := hB₂p u (Multiset.mem_coe.mp hu); clear * - this; omega)
      (fun u hu => by have := hC₂p u (Multiset.mem_coe.mp hu); clear * - this; omega)
      (by simp only [Multiset.sum_coe, Multiset.coe_card]
          have h2g : 2 * g * (B₂.length + C₂.length) = 2 * (g * (B₂.length + C₂.length)) := by ring
          clear * - h2g hD2_g hB2_le_rs; omega)
    by_cases hgB : g ∈ (B₂ : Multiset ℕ)
    · exact h4_sub4_p3_3Ai hf₀ hf₂ hsA2 hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hwv2 hg2
        (by clear * - ht4 hg_eq_t; omega) (by clear * - hw2_lo hg_eq_t; omega) hw21 hv1_le
        hgB_all hgC_all
        hB₀_ge hC₀_ge hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
        hne hd0_W hd0_V hd2_V hf0_W hf0_V hlt hC2_pos hB2_g hC2_g hgB (h3g.1 hgB)
    · obtain ⟨hgC1, hgC2⟩ := h3g.2 hgB
      exact h4_sub4_p3_3Aii hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hwv2 hg2
        (by clear * - ht4 hg_eq_t; omega) (by clear * - hw2_lo hg_eq_t; omega) (by clear * - hw2_hi hg_eq_t; omega)
        hw21 hv1_le hgB_all hgC_all
        hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
        hne hd0_W hd0_V hd2_V hf0_W hf0_V hlt hB2_pos hC2_g hnot_gcd hgB hgC1 hgC2
  · have hgt : B₂.sum < C₂.sum := by clear * - hlt hB2_ne_C2; omega
    have hnot_lt : ¬ (C₂ : Multiset ℕ).sum < (B₂ : Multiset ℕ).sum := by simp only [Multiset.sum_coe]; clear * - hgt; omega
    rw [if_neg hnot_lt] at hnot_gcd
    simp only [Multiset.sum_coe, Multiset.coe_card, not_le] at hnot_gcd
    set g := ((C₂ : Multiset ℕ) + ((C₂.sum - B₂.sum) ::ₘ (B₂ : Multiset ℕ))).gcd
    have hgC_all : ∀ u ∈ C₂, g ∣ u := fun u hu =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hu)))
    have hgB_all : ∀ u ∈ B₂, g ∣ u := fun u hu =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hu))))
    have hC2_pos : 1 ≤ C₂.length := by
      by_contra h0
      have hC0 : C₂.sum = 0 := List.sum_eq_zero (fun u hu => absurd (List.length_pos_of_mem hu) (by clear * - h0; omega))
      clear * - hC0 hgt; omega
    have hB2_pos : 1 ≤ B₂.length := by
      by_contra h0
      have hB0 : B₂.length = 0 := by clear * - h0; omega
      have hC2_ge_g : g * C₂.length ≤ C₂.sum :=
        h4_list_sum_ge_mul C₂ (fun u hu => Nat.le_of_dvd (by have := hC₂p u hu; clear * - this; omega) (hgC_all u hu))
      rw [hB0, add_zero] at hnot_gcd; clear * - hnot_gcd hC2_ge_g; omega
    have hg2 : 2 ≤ g := by
      by_contra hlt2
      have hg_le1 : g ≤ 1 := by clear * - hlt2; omega
      have h1 : g * (C₂.length + B₂.length) ≤ C₂.length + B₂.length := by
        calc g * (C₂.length + B₂.length) ≤ 1 * (C₂.length + B₂.length) := Nat.mul_le_mul_right _ hg_le1
          _ = C₂.length + B₂.length := one_mul _
      have hB2_ge2 : 2 * B₂.length ≤ B₂.sum := h4_list_sum_ge_mul B₂ hB₂p
      have hC2_ge2 : 2 * C₂.length ≤ C₂.sum := h4_list_sum_ge_mul C₂ hC₂p
      clear * - h1 hB2_ge2 hC2_ge2 hnot_gcd hgt; omega
    have hB2_g : g * B₂.length ≤ B₂.sum :=
      h4_list_sum_ge_mul B₂ (fun u hu => Nat.le_of_dvd (by have := hB₂p u hu; clear * - this; omega) (hgB_all u hu))
    have hC2_g : g * C₂.length ≤ C₂.sum :=
      h4_list_sum_ge_mul C₂ (fun u hu => Nat.le_of_dvd (by have := hC₂p u hu; clear * - this; omega) (hgC_all u hu))
    by_cases hgC : g ∈ (C₂ : Multiset ℕ)
    · have hg_eq_t : g = t := hC₂t g (Multiset.mem_coe.mp hgC)
      exact h4_sub4_p3_3Bi hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hwv2 hg2
        (by clear * - ht4 hg_eq_t; omega) (by clear * - hw2_hi hg_eq_t; omega) hw21
        (by clear * - hv_lo hg_eq_t; omega) hgB_all hgC_all
        hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
        hne hd0_W hd0_V hd2_W hf0_W hf0_V hgt hB2_pos hB2_g hC2_g hgC
    · exfalso
      have h0_lt : 0 < C₂.length := by clear * - hC2_pos; omega
      have ht_mem : t ∈ C₂ := by
        have hmem : C₂[0]'h0_lt ∈ C₂ := List.getElem_mem h0_lt
        rwa [hC₂t _ hmem] at hmem
      have hg_dvd_t : g ∣ t := hgC_all t ht_mem
      have hg_ne_t : g ≠ t := fun h => hgC (Multiset.mem_coe.mpr (h ▸ ht_mem))
      obtain ⟨k, hk⟩ := hg_dvd_t
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · simp at hk; clear * - hk ht4; omega
        · simp at hk; exact absurd hk.symm hg_ne_t
        · exact Nat.le_add_left 2 k
      have h2g_le_t : 2 * g ≤ t := by
        calc 2 * g = g * 2 := Nat.mul_comm 2 g
          _ ≤ g * k := Nat.mul_le_mul_left g hk2
          _ = t := hk.symm
      have hB2_2g : 2 * g * B₂.length ≤ B₂.sum :=
        h4_list_sum_ge_mul B₂ (fun u hu => le_trans h2g_le_t (hB₂t u hu))
      have hC2_2g : 2 * g * C₂.length ≤ C₂.sum :=
        h4_list_sum_ge_mul C₂ (fun u hu => by rw [hC₂t u hu]; exact h2g_le_t)
      have h2g_add : 2 * (g * (C₂.length + B₂.length)) = 2 * g * C₂.length + 2 * g * B₂.length := by ring
      clear * - hB2_2g hC2_2g hgt hnot_gcd h2g_add; omega

/-- List executor for `h4_sub4_m1_c0` (`1 ∈ C₀`) when `B₀, C₀` have all entries `≥ 3` and `B₂, C₂` have all entries `≥ 2`
    with `B₂.sum + C₂.sum ≥ 2 * f₂ - 2` (`4 ≤ w₁, w₂, v₁, v₂`, `9 ≤ w₁+v₁`, `9 ≤ w₂+v₂`, `f₀ = 4 → 5 ≤ w₁`). -/
private lemma h4_sub4_M1_exec_c0_ge2
    {d f₀ f₂ sA w₁ w₂ v₁ v₂ t : ℕ} {Lb_ Lc_ B₀ B₂ C₀ C₂ : List ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hsA2 : 2 ≤ sA) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁4 : 4 ≤ w₁) (hw₂4 : 4 ≤ w₂) (hv₁4 : 4 ≤ v₁) (hv₂4 : 4 ≤ v₂)
    (hwv1 : 9 ≤ w₁ + v₁) (hwv2 : 9 ≤ w₂ + v₂)
    (hq4_w1 : f₀ = 4 → 5 ≤ w₁)
    (ht4 : 4 ≤ t) (hB₀t : ∀ x ∈ B₀, t ≤ x) (hB₂t : ∀ x ∈ B₂, t ≤ x) (hC₂t : ∀ y ∈ C₂, y = t)
    (hw2_lo : t + 3 ≤ w₂) (hw2_hi : w₂ ≤ 2 * t + 1) (hw21 : w₂ ≤ w₁)
    (hv_lo : t ≤ v₁ ∧ t ≤ v₂ ∧ 2 * t + 1 ≤ v₁ + v₂) (hv_bound : v₁ ≤ t + 1 ∨ v₂ = t)
    (hB₀p : ∀ x ∈ B₀, 3 ≤ x) (hB₂p : ∀ x ∈ B₂, 2 ≤ x)
    (hC₀p : ∀ y ∈ C₀, 3 ≤ y) (hC₂p : ∀ y ∈ C₂, 2 ≤ y)
    (hB_perm : (B₀ : Multiset ℕ) + (B₂ : Multiset ℕ) = (Lb_ : Multiset ℕ))
    (hC_perm : (C₀ : Multiset ℕ) + (C₂ : Multiset ℕ) = (Lc_ : Multiset ℕ))
    (hc0 : B₀.length + C₀.length = f₀ - 4) (hc2 : B₂.length + C₂.length = f₂ - 1)
    (hB_tot : w₁ + w₂ + Lb_.sum = d) (hC_tot : v₁ + v₂ + Lc_.sum + 1 = d)
    (hne : w₁ + B₀.sum ≠ v₁ + (C₀.sum + 1))
    (hd0_W : C₀.sum + 1 ≤ B₀.sum + (w₁ - 2)) (hd0_V : B₀.sum ≤ C₀.sum + 1 + (v₁ - 2))
    (hd2_W : C₂.sum ≤ B₂.sum + (w₂ - 2)) (hd2_V : B₂.sum ≤ C₂.sum + (v₂ - 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = w₁ ::ₘ w₂ ::ₘ (Lb_ : Multiset ℕ) ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ ((Lc_ : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB₀_ge := h4_list_sum_ge_mul B₀ hB₀p
  have hC₀_ge := h4_list_sum_ge_mul C₀ hC₀p
  have hB_sp : B₀.sum + B₂.sum = Lb_.sum := by have := congrArg Multiset.sum hB_perm; simpa using this
  have hC_sp : C₀.sum + C₂.sum = Lc_.sum := by have := congrArg Multiset.sum hC_perm; simpa using this
  by_cases hf0_V : f₀ ≤ (C₀.sum + 1) + v₁ - 1
  · have hf0_W : f₀ ≤ B₀.sum + w₁ - 1 := by
      by_cases h4 : f₀ = 4
      · have := hq4_w1 h4; clear * - this h4; omega
      · by_cases hBl0 : B₀.length = 0
        · have hBs0 : B₀.sum = 0 := list_sum_eq_zero_of_len_zero hBl0
          clear * - hBl0 hBs0 hC₀_ge hc0 hd0_W hf₀ h4 hw₁4; omega
        · clear * - hBl0 hB₀_ge hC₀_ge hc0 hd0_W hf₀ h4 hw₁4; omega
    by_cases heq : B₂.sum = C₂.sum
    · exact h4_sub4_M1_exec_c0_eq hf₀ hf₂ hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hwv2 hq4_w1
        ht4 hB₂t hC₂t hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hd0_W hf0_V heq
    · by_cases hgcd : if (C₂ : Multiset ℕ).sum < (B₂ : Multiset ℕ).sum
          then ((B₂ : Multiset ℕ) + (((B₂ : Multiset ℕ).sum - (C₂ : Multiset ℕ).sum) ::ₘ (C₂ : Multiset ℕ))).gcd *
              ((B₂ : Multiset ℕ).card + (C₂ : Multiset ℕ).card) ≤ (B₂ : Multiset ℕ).sum
          else ((C₂ : Multiset ℕ) + (((C₂ : Multiset ℕ).sum - (B₂ : Multiset ℕ).sum) ::ₘ (B₂ : Multiset ℕ))).gcd *
              ((C₂ : Multiset ℕ).card + (B₂ : Multiset ℕ).card) ≤ (C₂ : Multiset ℕ).sum
      · have h0_orig := h4_sub4_p3_h0_orig hw₁4 hv₁4 hwv1 hne hd0_W hd0_V hf0_W hf0_V
        have h0_W : max f₀ (if B₀.sum = C₀.sum + 1 then B₀.sum + 2 else max B₀.sum (C₀.sum + 1) + 1) ≤ B₀.sum + w₁ - 1 :=
          le_trans h0_orig (le_trans (min_le_left _ _) (min_le_left _ _))
        have h0_V : max f₀ (if B₀.sum = C₀.sum + 1 then B₀.sum + 2 else max B₀.sum (C₀.sum + 1) + 1) ≤ C₀.sum + 1 + v₁ - 1 :=
          le_trans h0_orig (le_trans (min_le_left _ _) (min_le_right _ _))
        have hres := h4_sub4_m1_c0_hgcd_wrap (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
          (W₁ := w₁) (W₂ := w₂) (V₁ := v₁) (V₂ := v₂)
          (B₀ := (B₀ : Multiset ℕ)) (B₂ := (B₂ : Multiset ℕ))
          (C₀ := (C₀ : Multiset ℕ) + {1}) (C₂ := (C₂ : Multiset ℕ))
          hf₀ hf₂ hd_eq
          (fun x hx => by have := hB₀p x (Multiset.mem_coe.mp hx); omega)
          (fun x hx => hB₂p x (Multiset.mem_coe.mp hx))
          (fun y hy => (Multiset.mem_add.mp hy).elim
            (fun h => by have := hC₀p y (Multiset.mem_coe.mp h); omega)
            (fun h => by rw [Multiset.mem_singleton.mp h]))
          (fun y hy => hC₂p y (Multiset.mem_coe.mp hy))
          (by simp only [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card]; clear * - hc0 hf₀; omega)
          (by simp only [Multiset.coe_card]; clear * - hc2 hf₂; omega)
          (by simp only [Multiset.sum_coe]; clear * - hB_tot hB_sp; omega)
          (by simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_coe]; clear * - hC_tot hC_sp; omega)
          (by simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_coe]; exact hne)
          (by simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_coe]; exact h0_orig)
          (by simp only [Multiset.sum_coe]; exact heq)
          (by simp only [Multiset.sum_coe]; clear * - hd2_W hw₂4; omega)
          (by simp only [Multiset.sum_coe]; clear * - hd2_V hv₂4; omega)
          (by simp only [Multiset.sum_coe]; clear * - hd2_W hd2_V hw₂4 hv₂4 hwv2; omega)
          (by simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_coe]
              clear * - h0_W h0_V hB_tot hC_tot hB_sp hC_sp hw₁4 hw₂4 hv₁4 hv₂4; omega)
          hgcd
        rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
        · rw [hfy, hB_perm]
        · rw [hfz, show ((C₀ : Multiset ℕ) + {1} + (C₂ : Multiset ℕ)) = ((C₀ : Multiset ℕ) + (C₂ : Multiset ℕ)) + {1} by abel, hC_perm]
      · exact h4_sub4_M1_exec_c0_badgcd hf₀ hf₂ hsA2 hd_eq hw₁4 hw₂4 hv₁4 hv₂4 hwv1 hwv2
          ht4 hB₂t hC₂t hw2_lo hw2_hi hw21 hv_lo hv_bound
          hB₀_ge hC₀_ge hB₀p hB₂p hC₀p hC₂p hB_perm hC_perm hc0 hc2 hB_tot hC_tot hB_sp hC_sp
          hne hd0_W hd0_V hd2_W hd2_V hf0_W hf0_V heq hgcd
  · exfalso
    have hpin : B₀.length = 1 ∧ B₀.sum = 3 := by
      clear * - hf0_V hB₀_ge hC₀_ge hc0 hd0_V hf₀ hv₁4; omega
    rcases hpin with ⟨hBl, hBs⟩
    have hB0_eq : B₀ = [3] := by
      cases hB : B₀ with
      | nil => rw [hB] at hBl; simp at hBl
      | cons a l =>
        rw [hB] at hBl hBs
        have hl : l = [] := by simp at hBl; exact hBl
        rw [hl] at hBs; simp at hBs; rw [hl, hBs]
    have h3 : t ≤ 3 := hB₀t 3 (by rw [hB0_eq]; simp)
    clear * - h3 ht4; omega

/-- 0-alert `M1_3pt` for `bigW2` (`x0 = y0 = t`, `Lb2 = [t, t, ...]` sorted ascending, `Lc2 = [t]^lc`,
    `v1 = V2 ∈ {t, t+1}`, `v2 = V1 ≥ t + 1`, `t + 3 ≤ W2 ≤ W1`). -/
private lemma h4_sub4_M1_3pt_bigW2
    {d p q sA t W₁ W₂ V₁ V₂ : ℕ} {Lb2 Lc2 : List ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hsA2 : 2 ≤ sA) (hd_eq : p + q + 3 + sA = d)
    (ht4 : 4 ≤ t) (hW2_lo : t + 3 ≤ W₂) (hW2_hi : W₂ ≤ 2 * t + 1) (hW21 : W₂ ≤ W₁)
    (hV2_lo : t ≤ V₂) (hV2_hi : V₂ ≤ t + 1) (hV1_lo : t + 1 ≤ V₁) (hV21 : V₂ ≤ V₁)
    (hLb2_len : 2 ≤ Lb2.length)
    (hLb2_0 : Lb2[0]'(by omega) = t) (hLb2_1 : Lb2[1]'(by omega) = t)
    (hLb2_p : ∀ x ∈ Lb2, t ≤ x ∧ x ≤ W₂) (hLc2_t : ∀ y ∈ Lc2, y = t)
    (hcard : Lb2.length + Lc2.length = p + q - 5)
    (hB_tot : W₁ + W₂ + Lb2.sum = d) (hC_tot : V₁ + V₂ + Lc2.sum + 1 = d)
    (hstart : ((Lb2.take (q - 3 - Lc2.length)).sum : ℤ) - ((Lc2.take (q - 3 - (q - 3 - Lc2.length))).sum : ℤ) ≤
      min ((V₂ - 2 : ℤ)) (((Lb2.sum : ℤ) - (Lc2.sum + 1 : ℤ)) + (W₂ - 2 : ℤ)))
    (hend : max (-(W₁ - 2 : ℤ)) (((Lb2.sum : ℤ) - (Lc2.sum + 1 : ℤ)) - (V₁ - 2 : ℤ)) ≤
      ((Lb2.take (min Lb2.length (q - 3))).sum : ℤ) - ((Lc2.take (q - 3 - min Lb2.length (q - 3))).sum : ℤ))
    (hRL_t : (t : ℤ) ≤ min ((V₂ - 2 : ℤ)) (((Lb2.sum : ℤ) - (Lc2.sum + 1 : ℤ)) + (W₂ - 2 : ℤ)) -
      max (-(W₁ - 2 : ℤ)) (((Lb2.sum : ℤ) - (Lc2.sum + 1 : ℤ)) - (V₁ - 2 : ℤ)))
    (hW2_w : (W₂ : ℤ) ≤ min ((V₂ - 2 : ℤ)) (((Lb2.sum : ℤ) - (Lc2.sum + 1 : ℤ)) + (W₂ - 2 : ℤ)) -
      max (-(W₁ - 2 : ℤ)) (((Lb2.sum : ℤ) - (Lc2.sum + 1 : ℤ)) - (V₁ - 2 : ℤ)) + 1 + t) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (Lb2 : Multiset ℕ) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hV21
  set D : ℤ := (Lb2.sum : ℤ) - (Lc2.sum + 1 : ℤ)
  set L : ℤ := max (-(W₁ - 2 : ℤ)) (D - (V₁ - 2 : ℤ))
  set R : ℤ := min ((V₂ - 2 : ℤ)) (D + (W₂ - 2 : ℤ))
  have hD_eq : D = (V₁ : ℤ) + V₂ - W₁ - W₂ := by clear * - hB_tot hC_tot; dsimp only [D]; omega
  set k₀ := q - 3; set lo := k₀ - Lc2.length; set hi := min Lb2.length k₀
  have hlohi : lo ≤ hi := by clear * - hcard hp7 hq4; dsimp only [lo, hi, k₀]; omega
  let P : ℕ → Prop := fun kb => L ≤ ((Lb2.take kb).sum : ℤ) - ((Lc2.take (k₀ - kb)).sum : ℤ)
  obtain ⟨ks, hlo, hhi, hksP, hfirst⟩ := exists_first_in_range P hlohi hend
  set kc := k₀ - ks
  have hks_L : ks ≤ Lb2.length := by clear * - hhi; dsimp only [hi] at hhi; omega
  have hks_k0 : ks ≤ k₀ := by clear * - hhi; dsimp only [hi] at hhi; omega
  have hkc_L : kc ≤ Lc2.length := by clear * - hlo; dsimp only [lo, kc] at *; omega
  have hB_sp : (Lb2.take ks).sum + (Lb2.drop ks).sum = Lb2.sum := by rw [← List.sum_append, List.take_append_drop]
  have hC_sp : (Lc2.take kc).sum + (Lc2.drop kc).sum = Lc2.sum := by rw [← List.sum_append, List.take_append_drop]
  have hLb3 : ∀ x ∈ Lb2, 3 ≤ x := fun x hx => by have := (hLb2_p x hx).1; omega
  have hLc3 : ∀ y ∈ Lc2, 3 ≤ y := fun y hy => by rw [hLc2_t y hy]; omega
  have hLb2 : ∀ x ∈ Lb2, 2 ≤ x := fun x hx => by have := hLb3 x hx; omega
  have hLc2 : ∀ y ∈ Lc2, 2 ≤ y := fun y hy => by have := hLc3 y hy; omega
  by_cases hle : ((Lb2.take ks).sum : ℤ) - ((Lc2.take kc).sum : ℤ) ≤ R
  · by_cases hne : W₁ + (Lb2.take ks).sum ≠ V₂ + (Lc2.take kc).sum
    · have hres := h4_sub4_M1_exec_list_t2o2 (f₀ := q) (f₂ := p) (sA := sA)
        (w₁ := W₁) (w₂ := W₂) (v₁ := V₂) (v₂ := V₁) (o1W := 2) (o1V := 2)
        (Lb_ := Lb2) (Lc_ := Lc2) (B₀ := Lb2.take ks) (B₂ := Lb2.drop ks)
        (C₀ := Lc2.take kc) (C₂ := Lc2.drop kc)
        hq4 (by omega) hsA2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (Or.inl ⟨rfl, by omega⟩)) (Or.inr (Or.inr ⟨rfl, by omega, fun x hx => hLb3 x (List.mem_of_mem_take hx)⟩))
        (fun x hx => hLb2 x (List.mem_of_mem_take hx)) (fun x hx => hLb2 x (List.mem_of_mem_drop hx))
        (fun y hy => hLc2 y (List.mem_of_mem_take hy)) (fun y hy => hLc2 y (List.mem_of_mem_drop hy))
        (by rw [Multiset.coe_add, List.take_append_drop]) (by rw [Multiset.coe_add, List.take_append_drop])
        (by rw [List.length_take, List.length_take, Nat.min_eq_left hks_L, Nat.min_eq_left hkc_L]
            clear * - hks_k0 hq4; dsimp only [kc, k₀] at *; omega)
        (by rw [List.length_drop, List.length_drop]
            clear * - hcard hks_L hkc_L hks_k0 hp7 hq4; dsimp only [kc, k₀] at *; omega)
        hB_tot (by omega) hne
        (by clear * - hksP; dsimp only [P, L, D, kc] at *; omega)
        (by clear * - hle; dsimp only [R, D] at *; omega)
        (by clear * - hle hB_sp hC_sp; dsimp only [R, D] at *; omega)
        (by clear * - hksP hB_sp hC_sp; dsimp only [P, L, D, kc] at *; omega)
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, by rw [hfz, Multiset.cons_swap], hxyz, htr⟩
    · have heq : W₁ + (Lb2.take ks).sum = V₂ + (Lc2.take kc).sum := by omega
      have hkc_pos : 1 ≤ kc := by
        by_contra h0; have hkc0 : kc = 0 := by omega
        have hcs0 : (Lc2.take kc).sum = 0 := by simp [hkc0]
        clear * - heq hcs0 hW2_lo hW21 hV2_hi; omega
      have hC_step : (Lc2.take kc).sum = (Lc2.take (kc - 1)).sum + Lc2[kc - 1]'(by omega) := by
        have := List.take_succ_eq_append_getElem (l := Lc2) (i := kc - 1) (by omega)
        rw [show kc - 1 + 1 = kc by omega] at this; rw [this, List.sum_append, List.sum_singleton]
      have hyc : Lc2[kc - 1]'(by omega) = t := hLc2_t _ (List.getElem_mem _)
      have hC_sp' : (Lc2.take (kc - 1)).sum + (Lc2.drop (kc - 1)).sum = Lc2.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hres := h4_sub4_M1_exec_c0_ge2 (f₀ := q) (f₂ := p) (sA := sA)
        (w₁ := W₁) (w₂ := W₂) (v₁ := V₂) (v₂ := V₁)
        (Lb_ := Lb2) (Lc_ := Lc2) (B₀ := Lb2.take ks) (B₂ := Lb2.drop ks)
        (C₀ := Lc2.take (kc - 1)) (C₂ := Lc2.drop (kc - 1))
        hq4 (by omega) hsA2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => by omega)
        ht4 (fun x hx => (hLb2_p x (List.mem_of_mem_take hx)).1)
        (fun x hx => (hLb2_p x (List.mem_of_mem_drop hx)).1)
        (fun y hy => hLc2_t y (List.mem_of_mem_drop hy))
        hW2_lo hW2_hi hW21 ⟨hV2_lo, by clear * - hV1_lo; omega, by clear * - hV2_lo hV1_lo; omega⟩ (Or.inl hV2_hi)
        (fun x hx => hLb3 x (List.mem_of_mem_take hx)) (fun x hx => hLb2 x (List.mem_of_mem_drop hx))
        (fun y hy => hLc3 y (List.mem_of_mem_take hy)) (fun y hy => hLc2 y (List.mem_of_mem_drop hy))
        (by rw [Multiset.coe_add, List.take_append_drop]) (by rw [Multiset.coe_add, List.take_append_drop])
        (by rw [List.length_take, List.length_take, Nat.min_eq_left hks_L, Nat.min_eq_left (by omega : kc - 1 ≤ Lc2.length)]
            clear * - hks_k0 hkc_pos hq4; dsimp only [kc, k₀] at *; omega)
        (by rw [List.length_drop, List.length_drop]
            clear * - hcard hks_L hkc_L hkc_pos hks_k0 hp7 hq4; dsimp only [kc, k₀] at *; omega)
        hB_tot (by omega)
        (by clear * - heq hC_step hyc ht4; omega)
        (by clear * - heq hC_step hyc ht4 hW2_lo hW21 hV2_hi; omega)
        (by clear * - heq hC_step hyc ht4 hW2_lo hW21; omega)
        (by clear * - heq hC_step hyc hB_sp hC_sp' hB_tot hC_tot hV1_lo; omega)
        (by clear * - heq hC_step hyc hB_sp hC_sp' hB_tot hC_tot hW2_lo; omega)
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, by rw [hfz, Multiset.cons_swap], hxyz, htr⟩
  · have hlt_lo : lo < ks := by
      by_contra h0; have heq : ks = lo := Nat.le_antisymm (not_lt.mp h0) hlo
      subst heq; exact hle hstart
    have hprev := hfirst hlt_lo; simp only [P, not_le] at hprev
    have hkc_lt : kc < Lc2.length := by clear * - hlt_lo hks_k0; dsimp only [lo, kc] at *; omega
    have hB_step : (Lb2.take ks).sum = (Lb2.take (ks - 1)).sum + Lb2[ks - 1]'(by omega) := by
      have := List.take_succ_eq_append_getElem (l := Lb2) (i := ks - 1) (by omega)
      rw [show ks - 1 + 1 = ks by omega] at this; rw [this, List.sum_append, List.sum_singleton]
    have hC_step : (Lc2.take (k₀ - (ks - 1))).sum = (Lc2.take kc).sum + Lc2[kc]'hkc_lt := by
      rw [show k₀ - (ks - 1) = kc + 1 by omega, List.take_succ_eq_append_getElem hkc_lt,
          List.sum_append, List.sum_singleton]
    have hC_step' : (Lc2.take (kc + 1)).sum = (Lc2.take kc).sum + Lc2[kc]'hkc_lt := by
      rw [List.take_succ_eq_append_getElem hkc_lt, List.sum_append, List.sum_singleton]
    have hB_sp' : (Lb2.take (ks - 1)).sum + (Lb2.drop (ks - 1)).sum = Lb2.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hC_sp' : (Lc2.take (kc + 1)).sum + (Lc2.drop (kc + 1)).sum = Lc2.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hxb := hLb2_p (Lb2[ks - 1]'(by omega)) (List.getElem_mem _)
    have hyc : Lc2[kc]'hkc_lt = t := hLc2_t _ (List.getElem_mem _)
    set P1 : ℤ := ((Lb2.take ks).sum : ℤ) - ((Lc2.take (kc + 1)).sum : ℤ)
    have hP1_lo : L + 1 ≤ P1 := by
      clear * - hle hC_step' hyc hRL_t; dsimp only [P1, L, R, D] at *; omega
    by_cases hP1_hi : P1 ≤ R + 1
    · by_cases hP1_ne : W₂ + (Lb2.drop ks).sum ≠ V₁ + (Lc2.drop (kc + 1)).sum
      · have hres := h4_sub4_M1_exec_list_t2o2 (f₀ := p) (f₂ := q) (sA := sA)
          (w₁ := W₂) (w₂ := W₁) (v₁ := V₁) (v₂ := V₂) (o1W := 2) (o1V := 2)
          (Lb_ := Lb2) (Lc_ := Lc2) (B₀ := Lb2.drop ks) (B₂ := Lb2.take ks)
          (C₀ := Lc2.drop (kc + 1)) (C₂ := Lc2.take (kc + 1))
          (by omega) hq4 hsA2 hd_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (Or.inr (Or.inl ⟨rfl, by omega⟩)) (Or.inr (Or.inl ⟨rfl, by omega⟩))
          (fun x hx => hLb2 x (List.mem_of_mem_drop hx)) (fun x hx => hLb2 x (List.mem_of_mem_take hx))
          (fun y hy => hLc2 y (List.mem_of_mem_drop hy)) (fun y hy => hLc2 y (List.mem_of_mem_take hy))
          (by rw [add_comm, Multiset.coe_add, List.take_append_drop])
          (by rw [add_comm, Multiset.coe_add, List.take_append_drop])
          (by rw [List.length_drop, List.length_drop]; clear * - hcard hks_L hkc_lt hks_k0 hp7 hq4; dsimp only [kc, k₀] at *; omega)
          (by rw [List.length_take, List.length_take, Nat.min_eq_left hks_L, Nat.min_eq_left (by omega : kc + 1 ≤ Lc2.length)]
              clear * - hks_k0 hq4; dsimp only [kc, k₀] at *; omega)
          (by omega) hC_tot hP1_ne
          (by clear * - hP1_hi hB_sp hC_sp'; dsimp only [P1, R, D] at *; omega)
          (by clear * - hP1_lo hB_sp hC_sp'; dsimp only [P1, L, D] at *; omega)
          (by clear * - hP1_lo; dsimp only [P1, L, D] at *; omega)
          (by clear * - hP1_hi; dsimp only [P1, R, D] at *; omega)
        rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, hfx, by rw [hfy, Multiset.cons_swap], hfz, hxyz, htr⟩
      · have hP1_eq : W₂ + (Lb2.drop ks).sum = V₁ + (Lc2.drop (kc + 1)).sum := by omega
        by_cases hV_sw : V₂ < V₁ ∧ V₁ - V₂ ≤ W₂ - 2
        · have hres := h4_sub4_M1_exec_list_t2o2 (f₀ := p) (f₂ := q) (sA := sA)
            (w₁ := W₂) (w₂ := W₁) (v₁ := V₂) (v₂ := V₁) (o1W := 2) (o1V := 2)
            (Lb_ := Lb2) (Lc_ := Lc2) (B₀ := Lb2.drop ks) (B₂ := Lb2.take ks)
            (C₀ := Lc2.drop (kc + 1)) (C₂ := Lc2.take (kc + 1))
            (by omega) hq4 hsA2 hd_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (Or.inr (Or.inl ⟨rfl, by omega⟩)) (Or.inr (Or.inr ⟨rfl, by omega, fun x hx => hLb3 x (List.mem_of_mem_drop hx)⟩))
            (fun x hx => hLb2 x (List.mem_of_mem_drop hx)) (fun x hx => hLb2 x (List.mem_of_mem_take hx))
            (fun y hy => hLc2 y (List.mem_of_mem_drop hy)) (fun y hy => hLc2 y (List.mem_of_mem_take hy))
            (by rw [add_comm, Multiset.coe_add, List.take_append_drop])
            (by rw [add_comm, Multiset.coe_add, List.take_append_drop])
            (by rw [List.length_drop, List.length_drop]; clear * - hcard hks_L hkc_lt hks_k0 hp7 hq4; dsimp only [kc, k₀] at *; omega)
            (by rw [List.length_take, List.length_take, Nat.min_eq_left hks_L, Nat.min_eq_left (by omega : kc + 1 ≤ Lc2.length)]
                clear * - hks_k0 hq4; dsimp only [kc, k₀] at *; omega)
            (by omega) (by omega) (by clear * - hP1_eq hV_sw; omega)
            (by clear * - hP1_eq hV_sw ht4 hW2_lo hV2_lo; omega)
            (by clear * - hP1_eq hV_sw ht4 hW2_lo hV2_lo; omega)
            (by clear * - hP1_eq hB_sp hC_sp' hB_tot hC_tot ht4 hW2_lo hW21 hV2_lo; omega)
            (by clear * - hP1_eq hB_sp hC_sp' hB_tot hC_tot hV_sw hW21 ht4 hW2_lo hV2_lo; omega)
          rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
          exact ⟨x, y, z, hfx, by rw [hfy, Multiset.cons_swap], by rw [hfz, Multiset.cons_swap], hxyz, htr⟩
        · have hV1_le : V₁ ≤ t + 2 := by
            clear * - hP1_eq hle hB_sp hC_sp' hB_tot hC_tot hC_step' hyc hW2_lo hW21; dsimp only [R, D] at *; omega
          have hV_eq : V₁ = t + 1 ∧ V₂ = t + 1 := by clear * - hV_sw hV1_le hV1_lo hV2_lo hV2_hi hV21 hW2_lo ht4; omega
          have hks3 : 3 ≤ ks := by
            by_contra hlt3
            have hxb_t : Lb2[ks - 1]'(by omega) = t := by
              have h12 : ks - 1 = 0 ∨ ks - 1 = 1 := by clear * - hlt_lo hlt3; omega
              rcases h12 with h0 | h1
              · simp only [h0, hLb2_0]
              · simp only [h1, hLb2_1]
            clear * - hprev hP1_eq hB_step hC_step hC_step' hB_sp hC_sp' hB_tot hC_tot hxb_t hyc hV_eq ht4 hW2_lo hW21
            dsimp only [L, D] at *; omega
          have htake_ne : Lb2.take ks ≠ [] := by intro h; have := congrArg List.length h; simp [hks_L] at this; omega
          have htake_hd : (Lb2.take ks).head htake_ne = t := by
            rw [List.head_eq_getElem_zero, List.getElem_take]; exact hLb2_0
          set B0_sw := (Lb2.take ks).tail
          set B2_sw := t :: Lb2.drop ks
          have hB_sw_eq : t :: B0_sw = Lb2.take ks := by
            dsimp only [B0_sw]; rw [← htake_hd, List.cons_head_tail]
          have hB_sw_perm : (B0_sw : Multiset ℕ) + (B2_sw : Multiset ℕ) = (Lb2 : Multiset ℕ) := by
            have h1 : (t ::ₘ (B0_sw : Multiset ℕ)) = ((Lb2.take ks : List ℕ) : Multiset ℕ) := by
              simpa using congrArg (fun l : List ℕ => (l : Multiset ℕ)) hB_sw_eq
            dsimp only [B2_sw]; rw [show (B0_sw : Multiset ℕ) + ((t :: Lb2.drop ks : List ℕ) : Multiset ℕ) =
              (t ::ₘ (B0_sw : Multiset ℕ)) + (Lb2.drop ks : Multiset ℕ) by simp]
            rw [h1, Multiset.coe_add, List.take_append_drop]
          have hB0_sw_sum : B0_sw.sum + t = (Lb2.take ks).sum := by
            have := congrArg List.sum hB_sw_eq; simp at this; omega
          have hB2_sw_sum : B2_sw.sum = t + (Lb2.drop ks).sum := rfl
          have hB0_sw_len : B0_sw.length + 1 = ks := by
            have := congrArg List.length hB_sw_eq; simp [hks_L] at this; omega
          have hres := h4_sub4_M1_exec_list_t2o2 (f₀ := q) (f₂ := p) (sA := sA)
            (w₁ := W₁) (w₂ := W₂) (v₁ := V₂) (v₂ := V₁) (o1W := 2) (o1V := 2)
            (Lb_ := Lb2) (Lc_ := Lc2) (B₀ := B0_sw) (B₂ := B2_sw)
            (C₀ := Lc2.take (kc + 1)) (C₂ := Lc2.drop (kc + 1))
            hq4 (by omega) hsA2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (Or.inr (Or.inl ⟨rfl, by omega⟩)) (Or.inr (Or.inl ⟨rfl, by omega⟩))
            (fun x hx => hLb2 x (List.mem_of_mem_take (by rw [← hB_sw_eq]; exact List.mem_cons_of_mem _ hx)))
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h
              · omega
              · exact hLb2 x (List.mem_of_mem_drop h))
            (fun y hy => hLc2 y (List.mem_of_mem_take hy))
            (fun y hy => hLc2 y (List.mem_of_mem_drop hy))
            hB_sw_perm (by rw [Multiset.coe_add, List.take_append_drop])
            (by rw [List.length_take, Nat.min_eq_left (by omega : kc + 1 ≤ Lc2.length)]
                clear * - hB0_sw_len hks_k0 hq4; dsimp only [kc, k₀] at *; omega)
            (by dsimp only [B2_sw]; rw [List.length_cons, List.length_drop, List.length_drop]
                clear * - hcard hks_L hkc_lt hks_k0 hp7 hq4; dsimp only [kc, k₀] at *; omega)
            hB_tot (by omega)
            (by clear * - hP1_eq hB_sp hC_sp' hB_tot hC_tot hB0_sw_sum hV_eq ht4; omega)
            (by clear * - hP1_eq hB_sp hC_sp' hB_tot hC_tot hB0_sw_sum hV_eq hW2_lo hW21 ht4; omega)
            (by clear * - hP1_eq hB_sp hC_sp' hB_tot hC_tot hB0_sw_sum hV_eq ht4; omega)
            (by clear * - hP1_eq hB2_sw_sum hV_eq hW2_lo ht4; omega)
            (by clear * - hP1_eq hB2_sw_sum hV_eq hW2_lo ht4; omega)
          rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
          exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, by rw [hfz, Multiset.cons_swap], hxyz, htr⟩
    · have hP2_lo : L ≤ ((Lb2.take (ks - 1)).sum : ℤ) - ((Lc2.take kc).sum + 1 : ℤ) := by
        clear * - hP1_hi hB_step hC_step' hxb hyc hW2_w; dsimp only [P1, L, R, D] at *; omega
      have hP2_hi : ((Lb2.take (ks - 1)).sum : ℤ) - ((Lc2.take kc).sum + 1 : ℤ) ≤ R := by
        clear * - hprev hC_step hyc hRL_t; dsimp only [L, R, D] at *; omega
      by_cases hP2_ne : W₁ + (Lb2.take (ks - 1)).sum ≠ V₂ + ((Lc2.take kc).sum + 1)
      · have hres := h4_sub4_M1_exec_c0_ge2 (f₀ := q) (f₂ := p) (sA := sA)
          (w₁ := W₁) (w₂ := W₂) (v₁ := V₂) (v₂ := V₁)
          (Lb_ := Lb2) (Lc_ := Lc2) (B₀ := Lb2.take (ks - 1)) (B₂ := Lb2.drop (ks - 1))
          (C₀ := Lc2.take kc) (C₂ := Lc2.drop kc)
          hq4 (by omega) hsA2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun _ => by omega)
          ht4 (fun x hx => (hLb2_p x (List.mem_of_mem_take hx)).1)
          (fun x hx => (hLb2_p x (List.mem_of_mem_drop hx)).1)
          (fun y hy => hLc2_t y (List.mem_of_mem_drop hy))
          hW2_lo hW2_hi hW21 ⟨hV2_lo, by clear * - hV1_lo; omega, by clear * - hV2_lo hV1_lo; omega⟩ (Or.inl hV2_hi)
          (fun x hx => hLb3 x (List.mem_of_mem_take hx)) (fun x hx => hLb2 x (List.mem_of_mem_drop hx))
          (fun y hy => hLc3 y (List.mem_of_mem_take hy)) (fun y hy => hLc2 y (List.mem_of_mem_drop hy))
          (by rw [Multiset.coe_add, List.take_append_drop]) (by rw [Multiset.coe_add, List.take_append_drop])
          (by rw [List.length_take, List.length_take, Nat.min_eq_left (by omega : ks - 1 ≤ Lb2.length), Nat.min_eq_left hkc_L]
              clear * - hlt_lo hks_k0 hq4; dsimp only [kc, k₀] at *; omega)
          (by rw [List.length_drop, List.length_drop]
              clear * - hcard hks_L hkc_L hlt_lo hks_k0 hp7 hq4; dsimp only [kc, k₀] at *; omega)
          hB_tot (by omega) hP2_ne
          (by clear * - hP2_lo; dsimp only [L, D] at *; omega)
          (by clear * - hP2_hi; dsimp only [R, D] at *; omega)
          (by clear * - hP2_hi hB_sp' hC_sp; dsimp only [R, D] at *; omega)
          (by clear * - hP2_lo hB_sp' hC_sp; dsimp only [L, D] at *; omega)
        rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, by rw [hfz, Multiset.cons_swap], hxyz, htr⟩
      · have hV2_t : V₂ = t := by
          clear * - hP2_ne hprev hC_step hyc hV2_lo hD_eq hW2_lo ht4; dsimp only [L] at *; omega
        have hV1_ub : V₁ + t ≤ W₂ + 1 := by
          clear * - hP1_hi hP2_ne hB_step hC_step' hxb hyc hD_eq hV2_t hW2_lo hW21 ht4; dsimp only [P1, R] at *; omega
        have hres := h4_sub4_M1_exec_c0_ge2 (f₀ := q) (f₂ := p) (sA := sA)
          (w₁ := W₁) (w₂ := W₂) (v₁ := V₁) (v₂ := V₂)
          (Lb_ := Lb2) (Lc_ := Lc2) (B₀ := Lb2.take (ks - 1)) (B₂ := Lb2.drop (ks - 1))
          (C₀ := Lc2.take kc) (C₂ := Lc2.drop kc)
          hq4 (by omega) hsA2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun _ => by omega)
          ht4 (fun x hx => (hLb2_p x (List.mem_of_mem_take hx)).1)
          (fun x hx => (hLb2_p x (List.mem_of_mem_drop hx)).1)
          (fun y hy => hLc2_t y (List.mem_of_mem_drop hy))
          hW2_lo hW2_hi hW21 ⟨by clear * - hV1_lo; omega, hV2_lo, by clear * - hV2_lo hV1_lo; omega⟩ (Or.inr hV2_t)
          (fun x hx => hLb3 x (List.mem_of_mem_take hx)) (fun x hx => hLb2 x (List.mem_of_mem_drop hx))
          (fun y hy => hLc3 y (List.mem_of_mem_take hy)) (fun y hy => hLc2 y (List.mem_of_mem_drop hy))
          (by rw [Multiset.coe_add, List.take_append_drop]) (by rw [Multiset.coe_add, List.take_append_drop])
          (by rw [List.length_take, List.length_take, Nat.min_eq_left (by omega : ks - 1 ≤ Lb2.length), Nat.min_eq_left hkc_L]
              clear * - hlt_lo hks_k0 hq4; dsimp only [kc, k₀] at *; omega)
          (by rw [List.length_drop, List.length_drop]
              clear * - hcard hks_L hkc_L hlt_lo hks_k0 hp7 hq4; dsimp only [kc, k₀] at *; omega)
          hB_tot hC_tot
          (by clear * - hP2_ne hV2_t hV1_lo; omega)
          (by clear * - hP2_ne hV2_t ht4; omega)
          (by clear * - hP2_ne hV2_t hW2_lo hW21 hV1_lo; omega)
          (by clear * - hP2_ne hB_sp' hC_sp hB_tot hC_tot hV1_lo hV2_t hW2_lo ht4; omega)
          (by clear * - hP2_ne hB_sp' hC_sp hB_tot hC_tot hV1_ub hV2_t hW2_lo ht4; omega)
        rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩

/-- 0-alert `M1_3pt` for `bigV2` (`Lb_ = [t^(lb-1), x0]` with `x0 ≤ t`, `Lc_ = Lc2.reverse` ending with `t` when `y0 = t`,
    `w1 = W1 ≥ t + 1` or `x0 < t`, `w2 = W2 ∈ {t, t+1}`, `t + 3 ≤ v1, v2`). -/
private lemma h4_sub4_D1_tge4_bigW2_eq_t
    {d p q sA t W₁ W₂ V₁ V₂ : ℕ} {a b c : Multiset ℕ} {Lb2 Lc2 Lb2r Lc2r : List ℕ}
    (hq4 : 4 ≤ q) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ (Lb2 : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + {1}))
    (ht4 : 4 ≤ t) (hW2_lo : t + 3 ≤ W₂) (hW2_hi : W₂ ≤ 2 * t + 1) (hW21 : W₂ ≤ W₁)
    (hV2_lo : t ≤ V₂) (hV2_hi : V₂ ≤ t + 1) (hV1_lo : t + 1 ≤ V₁) (hV21 : V₂ ≤ V₁) (hsA2 : 2 ≤ sA)
    (hLb2_ge2 : 2 ≤ Lb2.length) (hLb2_eq : Lb2 = t :: t :: Lb2r)
    (hLc2_eq : Lc2 = t :: t :: Lc2r) (hLc2r_t : ∀ y ∈ Lc2r, y = t)
    (hLb2_ge_t : ∀ x ∈ Lb2, t ≤ x ∧ x ≤ W₂) (hLc2_all_t : ∀ y ∈ Lc2, y = t)
    (hcard : Lb2.length + Lc2.length = p + q - 5)
    (hB_tot : W₁ + W₂ + Lb2.sum = d) (hC_tot : V₁ + V₂ + Lc2.sum + 1 = d)
    (hC_sum_eq : Lc2.sum = t + t + t * Lc2r.length) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb2_sum_ge : t * Lb2.length ≤ Lb2.sum := h4_list_sum_ge_mul Lb2 (fun x hx => (hLb2_ge_t x hx).1)
  have hLc2_sum_ge : t * Lc2.length ≤ Lc2.sum := h4_list_sum_ge_mul Lc2 (fun y hy => by rw [hLc2_all_t y hy])
  have hsum_ge4 : 4 * (p + q - 5) ≤ Lb2.sum + Lc2.sum := by
    have h1 : t * (Lb2.length + Lc2.length) ≤ Lb2.sum + Lc2.sum := by
      rw [mul_add]; exact Nat.add_le_add hLb2_sum_ge hLc2_sum_ge
    rw [hcard] at h1
    exact le_trans (Nat.mul_le_mul_right _ ht4) h1
  have hd3_stC_sA : 2 * t + 1 ≤ 3 + sA := by
    clear * - hB_tot hC_tot hsum_ge4 hd_eq hW2_lo hW2_hi hW21 hV2_lo hV1_lo ht4 hp7 hq4; omega
  -- Check S1_W2 (d3 = W2 + 1) when V1 is large
  by_cases hS1_W2 : 4 + (V₂ + (Lc2.sum - t) + 1) + (W₂ + 1) ≤ d ∧
      W₂ + V₂ + Lb2.sum + (V₂ + (Lc2.sum - t) + 1) + 2 * (W₂ + 1) + 3 ≤ 2 * d
  · set Lb_ := Lb2.reverse
    set Lc_ := V₂ :: (t :: Lc2r).reverse
    have hLb_sum : Lb_.sum = Lb2.sum := by simp [Lb_]
    have hLb_len : Lb_.length = Lb2.length := by simp [Lb_]
    have hLc_sum : Lc_.sum + t = V₂ + Lc2.sum := by
      dsimp only [Lc_]; rw [List.sum_cons, List.sum_reverse, hLc2_eq]; simp; omega
    have hLc_len : Lc_.length = Lc2.length := by
      dsimp only [Lc_]; rw [List.length_cons, List.length_reverse, hLc2_eq]; simp
    have hres := h4_sub4_s1_crossing_p4 (d := d) (p := p) (q := q) (sA := sA)
      (W₁ := W₁) (V₁ := V₁) (d₃ := W₂ + 1) (U_B := W₂) (U_C := V₂)
      (B₃ := {W₂}) (C₃ := {t}) (Lb_ := Lb_) (Lc_ := Lc_)
      hp7 hq4 hd_eq
      (fun x hx => by have := hLb2_ge_t x (List.mem_reverse.mp hx); omega)
      (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | h
        · omega
        · have hmem : y ∈ Lc2 := by
            rw [hLc2_eq]; exact List.mem_cons_of_mem _ (List.mem_reverse.mp h)
          rw [hLc2_all_t y hmem]; omega)
      (by clear * - hcard hLb_len hLc_len hp7 hq4; omega)
      (by simp) (by rw [hLb_sum]; simp; omega) (by simp; omega)
      (by omega) (by simp) (by simp; omega)
      (by simpa [Nat.max_eq_left (by omega : t ≤ W₂), show W₂ + 1 - W₂ = 1 by omega] using
          (h4_edgeAt_xy_ne (d := W₂ + 1) (x := W₂) (y := t) (by omega) (by omega) (by omega) (by omega)))
      (by rw [hLb_sum]; clear * - hB_tot hW2_lo hW21 ht4; omega)
      (by clear * - hS1_W2 hLc_sum hC_sum_eq; omega)
      (by rw [hLb_sum]; clear * - hS1_W2 hLc_sum hC_sum_eq; omega)
      (h4_sub4_hpM_of_head3 hp7
        (fun x hx => by have := (hLb2_ge_t x (List.mem_reverse.mp hx)).1; omega)
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | h
          · omega
          · have hmem : y ∈ Lc2 := by
              rw [hLc2_eq]; exact List.mem_cons_of_mem _ (List.mem_reverse.mp h)
            rw [hLc2_all_t y hmem]; omega)
        (fun hne => by have := (hLb2_ge_t _ (List.mem_reverse.mp (List.head_mem hne))).1; omega)
        (fun hne => by
          have : Lc_.head hne = V₂ := rfl
          rw [this]; omega))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, by rw [hfx, ha_eq], ?_, ?_, hxyz, htr⟩
    · rw [hfy, hb_eq]; dsimp only [Lb_]
      rw [multiset_add_singleton, Multiset.coe_eq_coe.mpr (List.reverse_perm Lb2)]
    · rw [hfz, hc_eq, hLc2_eq]; dsimp only [Lc_]
      simp only [multiset_add_singleton, multiset_coe_cons_eq]
      rw [Multiset.coe_eq_coe.mpr (List.reverse_perm (t :: Lc2r))]
      simp only [multiset_coe_cons_eq]
      congr 1
      rw [Multiset.cons_swap t 1, Multiset.cons_swap t V₂, Multiset.cons_swap 1 V₂]
  -- Check S1_stC (d3 = 2*t + 1) when W1 is large
  by_cases hS1_stC : 4 + (W₂ + Lb2.sum) + (2 * t + 1) ≤ d ∧
      W₂ + V₂ + (W₂ + Lb2.sum) + (V₂ + (Lc2.sum - 2 * t) + 1) + 2 * (2 * t + 1) + 3 ≤ 2 * d
  · set Lb_ := W₂ :: Lb2.reverse
    set Lc_ := V₂ :: Lc2r.reverse
    have hLc_sum : Lc_.sum + 2 * t = V₂ + Lc2.sum := by
      dsimp only [Lc_]; rw [List.sum_cons, List.sum_reverse, hLc2_eq]; simp; omega
    have hLc_len : Lc_.length + 1 = Lc2.length := by
      dsimp only [Lc_]; rw [List.length_cons, List.length_reverse, hLc2_eq]; simp
    have hLb_sum : Lb_.sum = W₂ + Lb2.sum := by dsimp only [Lb_]; rw [List.sum_cons, List.sum_reverse]
    have hLb_len : Lb_.length = Lb2.length + 1 := by dsimp only [Lb_]; simp
    have hres := h4_sub4_s1_crossing_p4 (d := d) (p := p) (q := q) (sA := sA)
      (W₁ := W₁) (V₁ := V₁) (d₃ := 2 * t + 1) (U_B := W₂) (U_C := V₂)
      (B₃ := 0) (C₃ := {t, t}) (Lb_ := Lb_) (Lc_ := Lc_)
      hp7 hq4 hd_eq
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h
        · omega
        · have := hLb2_ge_t x (List.mem_reverse.mp h); omega)
      (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | h
        · omega
        · rw [hLc2r_t y (List.mem_reverse.mp h)]; omega)
      (by clear * - hcard hLb_len hLc_len hp7 hq4; omega)
      (by simp) (by simp; omega) (by simp; omega)
      (by omega) (by simp) (by simp; omega)
      (by simpa [show 1 + t + t = 2 * t + 1 by omega, show 2 * t + 1 - (t + t) = 1 by omega] using
          (edgeAt_star3_B (v₂ := 1) (y₁ := t) (y₂ := t) le_rfl (by omega) (by omega)))
      (by rw [hLb_sum]; exact hS1_stC.1)
      (by clear * - hC_tot hLc_sum hV1_lo ht4; omega)
      (by rw [hLb_sum]; clear * - hS1_stC hLc_sum hC_sum_eq hLc2_eq; omega)
      (h4_sub4_hpM_of_head3 hp7
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · omega
          · have := (hLb2_ge_t x (List.mem_reverse.mp h)).1; omega)
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | h
          · omega
          · rw [hLc2r_t y (List.mem_reverse.mp h)]; omega)
        (fun hne => by
          have : Lb_.head hne = W₂ := rfl
          rw [this]; omega)
        (fun hne => by
          have : Lc_.head hne = V₂ := rfl
          rw [this]; omega))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, by rw [hfx, ha_eq], ?_, ?_, hxyz, htr⟩
    · rw [hfy, hb_eq]; dsimp only [Lb_]
      rw [add_zero, multiset_coe_cons_eq, Multiset.coe_eq_coe.mpr (List.reverse_perm Lb2)]
    · rw [hfz, hc_eq, hLc2_eq]; dsimp only [Lc_]
      rw [Multiset.insert_eq_cons, ← multiset_add_singleton {t} t, ← add_assoc]
      simp only [multiset_add_singleton, multiset_coe_cons_eq]
      rw [Multiset.coe_eq_coe.mpr (List.reverse_perm Lc2r)]
      congr 1
      rw [Multiset.cons_swap t 1, Multiset.cons_swap t V₂, Multiset.cons_swap t 1,
          Multiset.cons_swap t V₂, Multiset.cons_swap 1 V₂]
  -- S1_stC failed; try sw_flip when W1 >= 2*t + 2, else get W1 <= 2*t + 3 and finish by M1_3pt_bigW2
  have hW1_le_2t3_or_sol : W₁ ≤ 2 * t + 3 ∨
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    by_cases hW1_big : 2 * t + 2 ≤ W₁
    · by_cases hsw_ok : W₁ + t + 1 + 4 ≤ W₂ + V₁ + V₂ + (2 * t + 1) + 2 ∧
          V₂ + W₂ + (2 * t + 1) + 4 ≤ W₂ + V₁ + W₁ + 1 ∧
          ((Lc2r.take (q - 3 - Lb2.length)).sum ≤ (Lb2.take (q - 3 - (q - 3 - Lb2.length))).sum + (W₂ - 2)) ∧
          ((Lb2.take (q - 3 - min Lc2r.length (q - 3))).sum ≤ (Lc2r.take (min Lc2r.length (q - 3))).sum + (V₁ - 2))
      · right
        have hcard' : Lb2.length + Lc2r.length = p + q - 7 := by
          rw [hLc2_eq] at hcard; simp at hcard; omega
        have hres := h4_sub4_sw_dual_C_u3 (d := d) (p := p) (q := q) (sA := sA) (d₂ := 2 * t + 1)
          (hW := W₂) (pW := W₁) (hV := V₁) (pV := V₂) (w₂ := 2 * t + 1) (v₂ := 1)
          (U_B := W₂) (U_C := t) (oW := 2) (oV := 2) (sp := p - 4) (sq := q - 4)
          (B₂' := 0) (C₂' := {t, t}) (Lb_ := Lb2) (Lc_ := Lc2r)
          hp7 hq4 hd_eq (by omega) hd3_stC_sA (by simp) (by simp; omega) (by simp)
          (by simpa [show 1 + t + t = 2 * t + 1 by omega] using
              (edgeAt_star3_B (v₂ := 1) (y₁ := t) (y₂ := t) le_rfl (by omega) (by omega)))
          (by omega) (by omega) (by omega)
          (Or.inr (Or.inl ⟨rfl, by omega⟩)) (Or.inr (Or.inl ⟨rfl, by omega⟩))
          (Or.inr ⟨rfl, fun x hx => by have := (hLb2_ge_t x hx).1; omega, fun y hy => by rw [hLc2r_t y hy]; omega⟩)
          (Or.inr ⟨rfl, fun x hx => by have := (hLb2_ge_t x hx).1; omega, fun y hy => by rw [hLc2r_t y hy]; omega⟩)
          (Or.inl ⟨by omega, by omega⟩)
          (by omega) (by omega) le_rfl (by omega) (by omega)
          (fun x hx => by have := hLb2_ge_t x hx; omega) (fun y hy => by rw [hLc2r_t y hy]; omega)
          hcard' (by simp; omega) (by rw [hLc2_eq] at hC_tot; simp at hC_tot ⊢; omega)
          hsw_ok.1 hsw_ok.2.1 (by omega) (by omega) (by omega) (by omega) hsw_ok.2.2.1 hsw_ok.2.2.2
        rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        refine ⟨x, y, z, by rw [hfx, ha_eq], ?_, ?_, hxyz, htr⟩
        · rw [hfy, hb_eq, add_zero, Multiset.cons_swap]
        · rw [hfz, hc_eq, hLc2_eq]
          rw [Multiset.insert_eq_cons, ← multiset_add_singleton {t} t, ← add_assoc]
          simp only [multiset_add_singleton, multiset_coe_cons_eq]
          congr 2
          rw [Multiset.cons_swap t 1, Multiset.cons_swap t 1]
      · left
        have hW1_bd : W₁ ≤ 2 * t + 4 ∨ W₁ + V₁ ≤ W₂ + V₂ + 2 * t + 4 := by
          clear * - hS1_stC hB_tot hC_tot hC_sum_eq ht4; omega
        have hc1 : W₁ + t + 1 + 4 ≤ W₂ + V₁ + V₂ + (2 * t + 1) + 2 := by
          clear * - hW1_bd hW2_lo hW2_hi hV2_lo hV2_hi hV1_lo ht4; omega
        have hcard' : Lb2.length + Lc2r.length = p + q - 7 := by
          rw [hLc2_eq] at hcard; simp at hcard; omega
        have hc3 : (Lc2r.take (q - 3 - Lb2.length)).sum ≤ (Lb2.take (q - 3 - (q - 3 - Lb2.length))).sum + (W₂ - 2) := by
          set lo := q - 3 - Lb2.length
          by_cases hlo0 : lo = 0
          · simp [hlo0]
          · have hkb_full : q - 3 - lo = Lb2.length := by dsimp only [lo] at *; omega
            rw [hkb_full, List.take_length]
            have hC_sp : (Lc2r.take lo).sum + (Lc2r.drop lo).sum = Lc2r.sum := by
              rw [← List.sum_append, List.take_append_drop]
            have hC_drop := h4_list_sum_ge_mul (Lc2r.drop lo) (fun y hy => by rw [hLc2r_t y (List.mem_of_mem_drop hy)])
            rw [List.length_drop] at hC_drop
            have hC_drop3 : 3 * t ≤ (Lc2r.drop lo).sum :=
              le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left t (by clear * - hcard' hlo0 hp7; dsimp only [lo] at *; omega)) hC_drop
            have hLc2r_sum : Lc2r.sum + 2 * t = Lc2.sum := by rw [hLc2_eq]; simp; omega
            clear * - hC_sp hC_drop3 hLc2r_sum hB_tot hC_tot hW1_bd hW2_lo hW2_hi hV2_lo hV2_hi hV1_lo ht4; omega
        have hc4 : (Lb2.take (q - 3 - min Lc2r.length (q - 3))).sum ≤ (Lc2r.take (min Lc2r.length (q - 3))).sum + (V₁ - 2) := by
          set hi := min Lc2r.length (q - 3)
          by_cases hhi_q : hi = q - 3
          · rw [hhi_q, Nat.sub_self, List.take_zero, List.sum_nil]; omega
          · have hhi_L : hi = Lc2r.length := by dsimp only [hi] at *; omega
            rw [hhi_L, List.take_length]
            have hB_sp : (Lb2.take (q - 3 - Lc2r.length)).sum + (Lb2.drop (q - 3 - Lc2r.length)).sum = Lb2.sum := by
              rw [← List.sum_append, List.take_append_drop]
            have hB_drop := h4_list_sum_ge_mul (Lb2.drop (q - 3 - Lc2r.length))
              (fun x hx => (hLb2_ge_t x (List.mem_of_mem_drop hx)).1)
            rw [List.length_drop] at hB_drop
            have hB_drop3 : 3 * t ≤ (Lb2.drop (q - 3 - Lc2r.length)).sum :=
              le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left t (by clear * - hcard' hhi_L hhi_q hp7; dsimp only [hi] at *; omega)) hB_drop
            have hLc2r_sum : Lc2r.sum + 2 * t = Lc2.sum := by rw [hLc2_eq]; simp; omega
            clear * - hB_sp hB_drop3 hLc2r_sum hB_tot hC_tot hW2_lo hW21 hV2_hi ht4; omega
        have hc2_neg : ¬ (V₂ + W₂ + (2 * t + 1) + 4 ≤ W₂ + V₁ + W₁ + 1) := fun hc2 => hsw_ok ⟨hc1, hc2, hc3, hc4⟩
        clear * - hc2_neg hV21; omega
    · left; omega
  rcases hW1_le_2t3_or_sol with hW1_le_2t3 | hsol
  · have hV1_bd : V₁ + t ≤ W₂ + 4 ∨ W₁ + V₁ + t ≤ 2 * W₂ + V₂ + 4 := by
      clear * - hS1_W2 hB_tot hC_tot hC_sum_eq hW2_lo ht4; omega
    rw [ha_eq, hb_eq, hc_eq]
    exact h4_sub4_M1_3pt_bigW2 hp7 hq4 hsA2 hd_eq ht4 hW2_lo hW2_hi hW21 hV2_lo hV2_hi hV1_lo hV21
      hLb2_ge2 (by simp [hLb2_eq]) (by simp [hLb2_eq]) hLb2_ge_t hLc2_all_t hcard hB_tot hC_tot
      (by
        set lo := q - 3 - Lc2.length
        by_cases hlo0 : lo = 0
        · simp only [hlo0, List.take_zero, List.sum_nil, Nat.cast_zero, Nat.sub_zero, zero_sub]
          have htake_c := h4_list_sum_ge_mul (Lc2.take (q - 3)) (fun y hy => by rw [hLc2_all_t y (List.mem_of_mem_take hy)])
          rw [List.length_take, Nat.min_eq_left (by clear * - hlo0; dsimp only [lo] at *; omega)] at htake_c
          have ht_le : t ≤ (Lc2.take (q - 3)).sum :=
            le_trans (Nat.le_mul_of_pos_right t (by omega)) htake_c
          clear * - ht_le hB_tot hC_tot hW2_lo hW2_hi hW21 hV2_lo hV2_hi hV1_lo hW1_le_2t3 ht4; omega
        · have hkc_full : q - 3 - lo = Lc2.length := by dsimp only [lo] at *; omega
          rw [hkc_full, List.take_length]
          have hB_sp : (Lb2.take lo).sum + (Lb2.drop lo).sum = Lb2.sum := by rw [← List.sum_append, List.take_append_drop]
          have hB_drop := h4_list_sum_ge_mul (Lb2.drop lo) (fun x hx => (hLb2_ge_t x (List.mem_of_mem_drop hx)).1)
          rw [List.length_drop] at hB_drop
          have hB_drop5 : 5 * t ≤ (Lb2.drop lo).sum :=
            le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left t (by clear * - hcard hlo0 hp7; dsimp only [lo] at *; omega)) hB_drop
          clear * - hB_sp hB_drop5 hB_tot hC_tot hV1_bd hW2_lo hW2_hi hW21 hV2_lo hV2_hi hV1_lo hW1_le_2t3 ht4; omega)
      (by
        set hi := min Lb2.length (q - 3)
        by_cases hhi_q : hi = q - 3
        · rw [hhi_q, Nat.sub_self, List.take_zero, List.sum_nil]
          clear * - hB_tot hC_tot hW2_lo hW21 hV2_lo hV2_hi hV1_lo ht4; omega
        · have hhi_L : hi = Lb2.length := by dsimp only [hi] at *; omega
          rw [hhi_L, List.take_length]
          have hC_sp : (Lc2.take (q - 3 - Lb2.length)).sum + (Lc2.drop (q - 3 - Lb2.length)).sum = Lc2.sum := by
            rw [← List.sum_append, List.take_append_drop]
          have hC_drop := h4_list_sum_ge_mul (Lc2.drop (q - 3 - Lb2.length)) (fun y hy => by rw [hLc2_all_t y (List.mem_of_mem_drop hy)])
          rw [List.length_drop] at hC_drop
          have hC_drop5 : 5 * t ≤ (Lc2.drop (q - 3 - Lb2.length)).sum :=
            le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left t (by clear * - hcard hhi_L hhi_q hp7; dsimp only [hi] at *; omega)) hC_drop
          clear * - hC_sp hC_drop5 hB_tot hC_tot hW2_lo hW2_hi hW21 hV2_lo hV2_hi hV1_lo hW1_le_2t3 ht4; omega)
      (by clear * - hB_tot hC_tot hW2_lo hW2_hi hW21 hV2_lo hV2_hi hV1_lo ht4; omega)
      (by clear * - hB_tot hC_tot hW2_lo hW2_hi hW21 hV2_lo hV2_hi hV1_lo ht4; omega)
  · exact hsol

/-- Complete `D1_tge4_bigW2` (`t ≥ 4, V₂ ∈ {t, t+1}, t + 3 ≤ W₂ ≤ 2*t + 1, lb ≥ 2, lc ≥ 3, Lc2 = [y0, t^(lc-1)]`). -/
private lemma h4_sub4_D1_tge4_bigW2
    {d p q sA t W₁ W₂ V₁ V₂ : ℕ} {a b c : Multiset ℕ} {Lb2 Lc2 : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hbc_card : b.card + c.card = p + q)
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ (Lb2 : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + {1}))
    (ht4 : 4 ≤ t) (hW2_lo : t + 3 ≤ W₂) (hW2_hi : W₂ ≤ 2 * t + 1) (hW21 : W₂ ≤ W₁)
    (hV2_lo : t ≤ V₂) (hV2_hi : V₂ ≤ t + 1) (hV21 : V₂ ≤ V₁) (hsA2 : 2 ≤ sA)
    (hsb2 : Lb2.Pairwise (· ≤ ·)) (hsc2 : Lc2.Pairwise (· ≤ ·))
    (hLb2_p : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ W₂) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ t)
    (hLb2_ge2 : 2 ≤ Lb2.length) (hLc2_ge3 : 3 ≤ Lc2.length)
    (hx1_t : Lb2[1]'(by omega) = t)
    (hLc2_tail : ∀ i (hi : i < Lc2.length), 1 ≤ i → Lc2[i]'hi = t)
    (hnot_c1_b : ¬ ∀ x ∈ b, x = 1 ∨ x = W₁) (hnot_c1_c : ¬ ∀ y ∈ c, y = 1 ∨ y = V₁) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hqp; have _ := hsc2; have _ := hnot_c1_b
  have hB_tot : W₁ + W₂ + Lb2.sum = d := by
    have := hb.2.1; rw [hb_eq] at this; simp only [Multiset.sum_cons, Multiset.sum_coe] at this; omega
  have hC_tot : V₁ + V₂ + Lc2.sum + 1 = d := by
    have := hc.2.1; rw [hc_eq] at this
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_singleton] at this; omega
  have hcard : Lb2.length + Lc2.length = p + q - 5 := by
    have hb_c : b.card = Lb2.length + 2 := by rw [hb_eq]; simp
    have hc_c : c.card = Lc2.length + 3 := by rw [hc_eq]; simp
    clear * - hbc_card hb_c hc_c hp7 hq4; omega
  have hLb2_cons : ∃ x0 Lb2r, Lb2 = x0 :: t :: Lb2r := by
    match h : Lb2 with
    | [] => simp at hLb2_ge2
    | [_] => simp at hLb2_ge2
    | x0 :: x1 :: r =>
      have : x1 = t := by simpa [h] using hx1_t
      subst this; exact ⟨x0, r, rfl⟩
  rcases hLb2_cons with ⟨x0, Lb2r, hLb2_eq⟩
  have hLc2_cons : ∃ y0 Lc2r, Lc2 = y0 :: t :: Lc2r ∧ ∀ y ∈ Lc2r, y = t := by
    match h : Lc2 with
    | [] => simp at hLc2_ge3
    | [_] => simp at hLc2_ge3
    | y0 :: y1 :: r =>
      have hy1 : y1 = t := by have := hLc2_tail 1 (by simp) (by omega); simpa [h] using this
      subst hy1
      refine ⟨y0, r, rfl, fun y hy => ?_⟩
      rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
      have := hLc2_tail (j + 2) (by simp; omega) (by omega)
      simpa [h] using this
  rcases hLc2_cons with ⟨y0, Lc2r, hLc2_eq, hLc2r_t⟩
  have hx0_lo : 2 ≤ x0 := (hLb2_p x0 (by rw [hLb2_eq]; simp)).1
  have hx0_hi : x0 ≤ t := by
    rw [hLb2_eq, List.pairwise_cons] at hsb2; exact hsb2.1 t (by simp)
  have hy0_lo : 2 ≤ y0 := (hLc2_p y0 (by rw [hLc2_eq]; simp)).1
  have hy0_hi : y0 ≤ t := (hLc2_p y0 (by rw [hLc2_eq]; simp)).2
  have hLb2r_t : ∀ x ∈ Lb2r, t ≤ x ∧ x ≤ W₂ := by
    intro x hx
    have h1 : t ≤ x := by
      rw [hLb2_eq, List.pairwise_cons, List.pairwise_cons] at hsb2; exact hsb2.2.1 x hx
    exact ⟨h1, (hLb2_p x (by rw [hLb2_eq]; simp [hx])).2⟩
  have hC_sum_eq : Lc2.sum = y0 + t + t * Lc2r.length := by
    rw [hLc2_eq, List.sum_cons, List.sum_cons]
    have : Lc2r.sum = t * Lc2r.length := by
      clear * - hLc2r_t
      induction Lc2r with
      | nil => simp
      | cons z zs ih =>
        rw [List.sum_cons, List.length_cons, hLc2r_t z (by simp),
            ih (fun u hu => hLc2r_t u (List.mem_cons_of_mem _ hu))]
        ring
    omega
  have hd2_sA_t1 : t + 1 ≤ 3 + sA := by
    have hLb_ge2 := h4_list_sum_ge_mul Lb2 (fun x hx => (hLb2_p x hx).1)
    have hLc_ge2 := h4_list_sum_ge_mul Lc2 (fun y hy => (hLc2_p y hy).1)
    clear * - hB_tot hC_tot hcard hLb_ge2 hLc_ge2 hd_eq hW2_lo hW21 hV2_lo hV21 ht4; omega
  -- Case 1: y0 < t -> ONE unconditional call to sw_dual_B_u3 (pair(t, y0))!
  by_cases hy0_lt : y0 < t
  · set Lb_ := x0 :: Lb2r
    set Lc_ := t :: Lc2r
    have hLc_t : ∀ y ∈ Lc_, y = t := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | h
      · rfl
      · exact hLc2r_t y h
    have hLb_sum : Lb_.sum + t = Lb2.sum := by rw [hLb2_eq]; simp [Lb_]; omega
    have hLc_sum : Lc_.sum + y0 = Lc2.sum := by rw [hLc2_eq]; simp [Lc_]; omega
    have hLc_len : Lc_.length + 1 = Lc2.length := by rw [hLc2_eq]; simp [Lc_]
    have hLb_len : Lb_.length + 1 = Lb2.length := by rw [hLb2_eq]; simp [Lb_]
    have hcard' : Lb_.length + Lc_.length = p + q - 7 := by clear * - hcard hLb_len hLc_len hp7 hq4; omega
    have hres := h4_sub4_sw_dual_B_u3 (d := d) (p := p) (q := q) (sA := sA) (d₂ := t + 1)
      (hW := W₁) (pW := W₂) (hV := V₁) (pV := V₂) (w₂ := 1) (v₂ := t + 1 - y0)
      (U_B := W₂) (U_C := t) (oW := 2) (oV := if 5 ≤ V₁ then 2 else 3) (sp := 0) (sq := 0)
      (B₂' := {t}) (C₂' := {y0}) (Lb_ := Lb_) (Lc_ := Lc_)
      hp7 hq4 hd_eq (by omega) hd2_sA_t1 (by simp; omega) (by simp; omega) (by simp)
      (by simpa [Nat.max_eq_left (by omega : y0 ≤ t)] using
          (h4_edgeAt_xy_ne (d := t + 1) (x := t) (y := y0) (by omega) (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega)
      (Or.inr (Or.inl ⟨rfl, by omega⟩))
      (by
        split_ifs with h5
        · exact Or.inr (Or.inl ⟨rfl, h5⟩)
        · exact Or.inl ⟨rfl, by omega⟩)
      (Or.inl rfl) (Or.inl rfl) (Or.inl ⟨by omega, by omega⟩)
      le_rfl (by omega) (by omega) (by omega) (by omega)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h
        · exact ⟨hx0_lo, by omega⟩
        · have := hLb2r_t x h; exact ⟨by omega, this.2⟩)
      (fun y hy => by rw [hLc_t y hy]; omega)
      hcard' (by simp; omega) (by simp; omega)
      (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega) (by omega)
      (by split_ifs <;> omega) (by omega)
      (by
        set lo := q - 3 - Lc_.length
        by_cases hlo0 : lo = 0
        · simp [hlo0]
        · have hkc_full : q - 3 - lo = Lc_.length := by dsimp only [lo] at *; omega
          rw [hkc_full, List.take_length]
          have htake_le : (Lb_.take lo).sum ≤ Lb_.sum := by
            have h := congrArg List.sum (List.take_append_drop lo Lb_); rw [List.sum_append] at h; omega
          clear * - htake_le hLb_sum hLc_sum hB_tot hC_tot hW2_lo hW21 hV2_hi hy0_lt ht4
          split_ifs <;> omega)
      (by
        set hi := min Lb_.length (q - 3)
        by_cases hhi_q : hi = q - 3
        · rw [hhi_q, Nat.sub_self, List.take_zero, List.sum_nil]; omega
        · have hhi_L : hi = Lb_.length := by dsimp only [hi] at *; omega
          rw [hhi_L, List.take_length]
          have hC_sp : (Lc_.take (q - 3 - Lb_.length)).sum + (Lc_.drop (q - 3 - Lb_.length)).sum = Lc_.sum := by
            rw [← List.sum_append, List.take_append_drop]
          have hC_drop := h4_list_sum_ge_mul (Lc_.drop (q - 3 - Lb_.length))
            (fun y hy => by rw [hLc_t y (List.mem_of_mem_drop hy)])
          rw [List.length_drop] at hC_drop
          have hC_drop3 : 3 * t ≤ (Lc_.drop (q - 3 - Lb_.length)).sum :=
            le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left t (by clear * - hcard' hhi_L hhi_q hp7; dsimp only [hi] at *; omega)) hC_drop
          clear * - hC_sp hC_drop3 hLb_sum hLc_sum hB_tot hC_tot hW2_hi hV2_lo hV21 hy0_lo ht4; omega)
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, by rw [hfx, ha_eq], ?_, ?_, hxyz, htr⟩
    · rw [hfy, hb_eq, hLb2_eq]; dsimp only [Lb_]
      simp only [multiset_add_singleton, multiset_coe_cons_eq]
      congr 2; exact Multiset.cons_swap _ _ _
    · rw [hfz, hc_eq, hLc2_eq]; dsimp only [Lc_]
      simp only [multiset_add_singleton, multiset_coe_cons_eq]
      congr 2; exact Multiset.cons_swap _ _ _
  -- Now y0 = t!
  have hy0_eq : y0 = t := by omega
  subst y0
  have hLc2_all_t : ∀ y ∈ Lc2, y = t := by
    intro y hy; rw [hLc2_eq] at hy
    rcases List.mem_cons.mp hy with rfl | h1
    · rfl
    · rcases List.mem_cons.mp h1 with rfl | h2
      · rfl
      · exact hLc2r_t y h2
  have hV1_lo : t + 1 ≤ V₁ := by
    by_contra hlt
    have hV1_t : V₁ = t := by omega
    have hV2_t : V₂ = t := by omega
    apply hnot_c1_c; intro y hy; rw [hc_eq] at hy
    rcases Multiset.mem_cons.mp hy with rfl | h1
    · exact Or.inr rfl
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · exact Or.inr (by omega)
      · rcases Multiset.mem_add.mp h2 with h3 | h3
        · exact Or.inr (by rw [hLc2_all_t y (Multiset.mem_coe.mp h3), hV1_t])
        · exact Or.inl (Multiset.mem_singleton.mp h3)
  -- Case 2: x0 < t -> ONE unconditional call to sw_dual_C_u3 (pair(x0, t))!
  by_cases hx0_lt : x0 < t
  · set Lb_ := t :: Lb2r
    set Lc_ := t :: Lc2r
    have hLb_t : ∀ x ∈ Lb_, t ≤ x ∧ x ≤ W₂ := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h
      · exact ⟨le_rfl, by omega⟩
      · exact hLb2r_t x h
    have hLc_t : ∀ y ∈ Lc_, y = t := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | h
      · rfl
      · exact hLc2r_t y h
    have hLb_sum : Lb_.sum + x0 = Lb2.sum := by rw [hLb2_eq]; simp [Lb_]; omega
    have hLc_sum : Lc_.sum + t = Lc2.sum := by rw [hLc2_eq]; simp [Lc_]; omega
    have hLb_len : Lb_.length + 1 = Lb2.length := by rw [hLb2_eq]; simp [Lb_]
    have hLc_len : Lc_.length + 1 = Lc2.length := by rw [hLc2_eq]; simp [Lc_]
    have hcard' : Lb_.length + Lc_.length = p + q - 7 := by clear * - hcard hLb_len hLc_len hp7 hq4; omega
    have hres := h4_sub4_sw_dual_C_u3 (d := d) (p := p) (q := q) (sA := sA) (d₂ := t + 1)
      (hW := W₁) (pW := W₂) (hV := V₁) (pV := V₂) (w₂ := t + 1 - x0) (v₂ := 1)
      (U_B := W₂) (U_C := t) (oW := 2) (oV := 2) (sp := p - 4) (sq := q - 4)
      (B₂' := {x0}) (C₂' := {t}) (Lb_ := Lb_) (Lc_ := Lc_)
      hp7 hq4 hd_eq (by omega) hd2_sA_t1 (by simp; omega) (by simp; omega) (by simp)
      (by simpa [Nat.max_eq_right (by omega : x0 ≤ t)] using
          (h4_edgeAt_xy_ne (d := t + 1) (x := x0) (y := t) (by omega) (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega)
      (Or.inr (Or.inl ⟨rfl, by omega⟩)) (Or.inr (Or.inl ⟨rfl, by omega⟩))
      (Or.inr ⟨rfl, fun x hx => by have := (hLb_t x hx).1; omega, fun y hy => by rw [hLc_t y hy]; omega⟩)
      (Or.inr ⟨rfl, fun x hx => by have := (hLb_t x hx).1; omega, fun y hy => by rw [hLc_t y hy]; omega⟩)
      (Or.inl ⟨by omega, by omega⟩)
      (by omega) (by omega) le_rfl (by omega) (by omega)
      (fun x hx => by have := hLb_t x hx; omega) (fun y hy => by rw [hLc_t y hy]; omega)
      hcard' (by simp; omega) (by simp; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by
        set lo := q - 3 - Lb_.length
        by_cases hlo0 : lo = 0
        · simp [hlo0]
        · have hkb_full : q - 3 - lo = Lb_.length := by dsimp only [lo] at *; omega
          rw [hkb_full, List.take_length]
          have hC_sp : (Lc_.take lo).sum + (Lc_.drop lo).sum = Lc_.sum := by rw [← List.sum_append, List.take_append_drop]
          have hC_drop := h4_list_sum_ge_mul (Lc_.drop lo) (fun y hy => by rw [hLc_t y (List.mem_of_mem_drop hy)])
          rw [List.length_drop] at hC_drop
          have hC_drop3 : 3 * t ≤ (Lc_.drop lo).sum :=
            le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left t (by clear * - hcard' hlo0 hp7; dsimp only [lo] at *; omega)) hC_drop
          clear * - hC_sp hC_drop3 hLb_sum hLc_sum hB_tot hC_tot hW2_hi hV2_lo hV1_lo hx0_lt ht4; omega)
      (by
        set hi := min Lc_.length (q - 3)
        by_cases hhi_q : hi = q - 3
        · rw [hhi_q, Nat.sub_self, List.take_zero, List.sum_nil]; omega
        · have hhi_L : hi = Lc_.length := by dsimp only [hi] at *; omega
          rw [hhi_L, List.take_length]
          have hB_sp : (Lb_.take (q - 3 - Lc_.length)).sum + (Lb_.drop (q - 3 - Lc_.length)).sum = Lb_.sum := by
            rw [← List.sum_append, List.take_append_drop]
          have hB_drop := h4_list_sum_ge_mul (Lb_.drop (q - 3 - Lc_.length))
            (fun x hx => (hLb_t x (List.mem_of_mem_drop hx)).1)
          rw [List.length_drop] at hB_drop
          have hB_drop3 : 3 * t ≤ (Lb_.drop (q - 3 - Lc_.length)).sum :=
            le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left t (by clear * - hcard' hhi_L hhi_q hp7; dsimp only [hi] at *; omega)) hB_drop
          clear * - hB_sp hB_drop3 hLb_sum hLc_sum hB_tot hC_tot hW2_lo hW21 hV2_hi hx0_lo ht4; omega)
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, by rw [hfx, ha_eq], ?_, ?_, hxyz, htr⟩
    · rw [hfy, hb_eq, hLb2_eq]; dsimp only [Lb_]
      simp only [multiset_add_singleton, multiset_coe_cons_eq]
    · rw [hfz, hc_eq, hLc2_eq]; dsimp only [Lc_]
      simp only [multiset_add_singleton, multiset_coe_cons_eq]
      congr 2; exact Multiset.cons_swap _ _ _
  -- Now x0 = t AND y0 = t!
  have hx0_eq : x0 = t := by omega
  subst x0
  have hLb2_ge_t : ∀ x ∈ Lb2, t ≤ x ∧ x ≤ W₂ := by
    intro x hx; rw [hLb2_eq] at hx
    rcases List.mem_cons.mp hx with rfl | h1
    · exact ⟨le_rfl, by omega⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨le_rfl, by omega⟩
      · exact hLb2r_t x h2
  exact h4_sub4_D1_tge4_bigW2_eq_t hq4 hp7 hd_eq ha_eq hb_eq hc_eq
    ht4 hW2_lo hW2_hi hW21 hV2_lo hV2_hi hV1_lo hV21 hsA2
    hLb2_ge2 hLb2_eq hLc2_eq hLc2r_t hLb2_ge_t hLc2_all_t hcard hB_tot hC_tot hC_sum_eq

private lemma h4_r1_h4_mem_le_top {W₁ W₂ sB : ℕ} {b : Multiset ℕ} {Lb2 : List ℕ}
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ ((Lb2 : Multiset ℕ) + Multiset.replicate sB 1))
    (hLb2_p : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ W₂) (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) :
    ∀ x ∈ b, x ≤ W₁ := by
  intro x hx
  rw [hb_eq] at hx
  rcases Multiset.mem_cons.mp hx with rfl | h1
  · exact le_rfl
  · rcases Multiset.mem_cons.mp h1 with rfl | h2
    · exact hW21
    · rcases Multiset.mem_add.mp h2 with h3 | h3
      · have := hLb2_p x (Multiset.mem_coe.mp h3); omega
      · have := Multiset.eq_of_mem_replicate h3; omega

private lemma h4_r1_h4_filter_b_card_ge2 {W₁ W₂ x0 x1 u : ℕ} {b : Multiset ℕ} {Lb2r : List ℕ}
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ ((x0 :: x1 :: Lb2r : List ℕ) : Multiset ℕ))
    (hsb : (x0 :: x1 :: Lb2r).Pairwise (· ≤ ·))
    (hLb_hi : ∀ x ∈ x0 :: x1 :: Lb2r, x ≤ W₂) (hW21 : W₂ ≤ W₁) :
    2 ≤ (b.filter (· ≤ u)).card ↔ x1 ≤ u := by
  have hx01 : x0 ≤ x1 := (List.pairwise_cons.mp hsb).1 x1 (by simp)
  have hx1r : ∀ x ∈ Lb2r, x1 ≤ x := (List.pairwise_cons.mp (List.pairwise_cons.mp hsb).2).1
  have hx1W2 : x1 ≤ W₂ := hLb_hi x1 (by simp)
  constructor
  · intro hge
    by_contra hlt
    have hfilt : b.filter (· ≤ u) ≤ {x0} := by
      rw [hb_eq]
      refine Multiset.le_iff_count.mpr fun t => ?_
      rw [Multiset.count_filter]
      split_ifs with htu
      · have hzero : Multiset.count t (Lb2r : Multiset ℕ) = 0 :=
          Multiset.count_eq_zero.mpr fun hm => by have := hx1r t (Multiset.mem_coe.mp hm); omega
        simp only [multiset_coe_cons_eq, Multiset.count_cons, Multiset.count_singleton, hzero]
        split_ifs <;> omega
      · exact Nat.zero_le _
    have hc := Multiset.card_le_card hfilt; simp at hc; omega
  · intro hle
    have hsub : (x0 ::ₘ {x1} : Multiset ℕ) ≤ b.filter (· ≤ u) := by
      rw [hb_eq]
      have h1 : (x0 ::ₘ {x1} : Multiset ℕ) ≤ W₁ ::ₘ W₂ ::ₘ ((x0 :: x1 :: Lb2r : List ℕ) : Multiset ℕ) := by
        simp only [multiset_coe_cons_eq]
        exact Multiset.le_iff_count.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_singleton]; omega
      exact (Multiset.le_filter).mpr ⟨h1, fun t ht => by
        rcases Multiset.mem_cons.mp ht with rfl | h2
        · omega
        · rw [Multiset.mem_singleton.mp h2]; omega⟩
    have hc := Multiset.card_le_card hsub; simp at hc; exact hc

private lemma h4_r1_h4_filter_c_card_ge2 {V₁ V₂ y0 y1 u : ℕ} {c : Multiset ℕ} {Lc2r : List ℕ}
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ (((y0 :: y1 :: Lc2r : List ℕ) : Multiset ℕ) + {1}))
    (hsc : (y0 :: y1 :: Lc2r).Pairwise (· ≤ ·))
    (hLc_p : ∀ y ∈ y0 :: y1 :: Lc2r, 2 ≤ y ∧ y ≤ V₂) (hV21 : V₂ ≤ V₁) :
    2 ≤ (c.filter (fun y => 2 ≤ y ∧ y ≤ u)).card ↔ y1 ≤ u := by
  have hy01 : y0 ≤ y1 := (List.pairwise_cons.mp hsc).1 y1 (by simp)
  have hy02 : 2 ≤ y0 := (hLc_p y0 (by simp)).1
  have hy12 : 2 ≤ y1 := (hLc_p y1 (by simp)).1
  have hy1r : ∀ y ∈ Lc2r, y1 ≤ y := (List.pairwise_cons.mp (List.pairwise_cons.mp hsc).2).1
  have hy1V2 : y1 ≤ V₂ := (hLc_p y1 (by simp)).2
  constructor
  · intro hge
    by_contra hlt
    have hfilt : c.filter (fun y => 2 ≤ y ∧ y ≤ u) ≤ {y0} := by
      rw [hc_eq]
      refine Multiset.le_iff_count.mpr fun t => ?_
      rw [Multiset.count_filter]
      split_ifs with htu
      · have hzero : Multiset.count t (Lc2r : Multiset ℕ) = 0 :=
          Multiset.count_eq_zero.mpr fun hm => by have := hy1r t (Multiset.mem_coe.mp hm); omega
        simp only [multiset_coe_cons_eq, Multiset.count_cons, Multiset.count_add, Multiset.count_singleton, hzero]
        split_ifs <;> omega
      · exact Nat.zero_le _
    have hc := Multiset.card_le_card hfilt; simp at hc; omega
  · intro hle
    have hsub : (y0 ::ₘ {y1} : Multiset ℕ) ≤ c.filter (fun y => 2 ≤ y ∧ y ≤ u) := by
      rw [hc_eq]
      have h1 : (y0 ::ₘ {y1} : Multiset ℕ) ≤ V₁ ::ₘ V₂ ::ₘ (((y0 :: y1 :: Lc2r : List ℕ) : Multiset ℕ) + {1}) := by
        simp only [multiset_coe_cons_eq]
        exact Multiset.le_iff_count.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; omega
      exact (Multiset.le_filter).mpr ⟨h1, fun t ht => by
        rcases Multiset.mem_cons.mp ht with rfl | h2
        · omega
        · rw [Multiset.mem_singleton.mp h2]; omega⟩
    have hc := Multiset.card_le_card hsub; simp at hc; exact hc

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H4 := by
  intro d _hd12 a b c
  dsimp only
  intro hT ha_r2 hcards h2not h3in hc3 _hnot3 hnot6 hnotsp ha2 hb1 hc1 _hb4 _hc5 hWge4 hVge4 hnot_lt hnot_gt hbigW2
  have ha_all := hT a (by simp)
  have hb_all := hT b (by simp)
  have hc_all := hT c (by simp)
  rcases h4_decomp_a ha_all.1 ha_r2 h2not h3in hc3 hnot6 with
    ⟨p, q, sA, hq4, hqp, hp7, ha_eq, hd_eq, ha_cnt1⟩
  rcases h4_extract_top2_ge3 hb_all.1 hb_all.2.2 with
    ⟨W₁, W₂, sB, Lb2, hW23, hW21, hb_eq, hsb2, hLb2_p, hb_cnt1⟩
  rcases h4_extract_top2_ge3 hc_all.1 hc_all.2.2 with
    ⟨V₁, V₂, sC, Lc2, hV23, hV21, hc_eq, hsc2, hLc2_p, hc_cnt1⟩
  have hbc_card : b.card + c.card = p + q := by
    have hac : a.card = 3 + sA := by rw [ha_eq]; simp; omega
    omega
  have hnot_c1_b : ¬ ∀ x ∈ b, x = 1 ∨ x = W₁ := fun h => hnotsp (Or.inl ⟨W₁, h⟩)
  have hnot_c1_c : ¬ ∀ y ∈ c, y = 1 ∨ y = V₁ := fun h => hnotsp (Or.inr (Or.inl ⟨V₁, h⟩))
  have hnot_sp1 : ¬ ((∀ x ∈ b, x = 1 ∨ x = W₁ ∨ x = W₁ - 1) ∧
      (∀ y ∈ c, y = 1 ∨ y = V₁ ∨ y = V₁ - 1)) := fun h => hnotsp (Or.inr (Or.inr ⟨W₁, V₁, h⟩))
  have hsA2 : 2 ≤ sA := by omega
  have hsB0 : sB = 0 := by rw [← hb_cnt1]; exact Multiset.count_eq_zero.mpr hb1
  have hsC1 : sC = 1 := by omega
  have hb_eq0 : b = W₁ ::ₘ W₂ ::ₘ (Lb2 : Multiset ℕ) := by
    rw [hb_eq, hsB0, Multiset.replicate_zero, add_zero]
  have hc_eq1 : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + {1}) := by
    rw [hc_eq, hsC1, Multiset.replicate_one]
  have hLb2_ge2 : 2 ≤ Lb2.length := by
    have : b.card = 2 + Lb2.length := by rw [hb_eq0]; simp; omega
    omega
  have hLc2_ge2 : 2 ≤ Lc2.length := by
    have : c.card = 3 + Lc2.length := by rw [hc_eq1]; simp; omega
    omega
  have hW24 : 4 ≤ W₂ := by
    obtain ⟨x, hx, hx3⟩ := hWge4 W₁ (by rw [hb_eq0]; simp)
    rw [hb_eq0, Multiset.erase_cons_head] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx2
    · omega
    · have := (hLb2_p x (Multiset.mem_coe.mp hx2)).2; omega
  have hV24 : 4 ≤ V₂ := by
    obtain ⟨y, hy, hy3⟩ := hVge4 V₁ (by rw [hc_eq1]; simp)
    rw [hc_eq1, Multiset.erase_cons_head] at hy
    rcases Multiset.mem_cons.mp hy with rfl | hy2
    · omega
    · rcases Multiset.mem_add.mp hy2 with hy3' | hy3'
      · have := (hLc2_p y (Multiset.mem_coe.mp hy3')).2; omega
      · have := Multiset.mem_singleton.mp hy3'; omega
  have hB_tot : W₁ + W₂ + Lb2.sum = d := by
    have := hb_all.1.2.1; rw [hb_eq0] at this; simp only [Multiset.sum_cons, Multiset.sum_coe] at this; omega
  have hC_tot : V₁ + V₂ + Lc2.sum + 1 = d := by
    have := hc_all.1.2.1; rw [hc_eq1] at this
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_singleton] at this; omega
  have hcard : Lb2.length + Lc2.length = p + q - 5 := by
    have hb_c : b.card = Lb2.length + 2 := by rw [hb_eq0]; simp
    have hc_c : c.card = Lc2.length + 3 := by rw [hc_eq1]; simp
    clear * - hbc_card hb_c hc_c hp7 hq4; omega
  have hLb2_c : ∃ x0 x1 r, Lb2 = x0 :: x1 :: r := by
    match Lb2 with | x0 :: x1 :: r => exact ⟨x0, x1, r, rfl⟩ | [] | [_] => simp at hLb2_ge2
  rcases hLb2_c with ⟨x0, x1, Lb2r, hLb2_eq⟩
  have hLc2_c : ∃ y0 y1 r, Lc2 = y0 :: y1 :: r := by
    match Lc2 with | y0 :: y1 :: r => exact ⟨y0, y1, r, rfl⟩ | [] | [_] => simp at hLc2_ge2
  rcases hLc2_c with ⟨y0, y1, Lc2r, hLc2_eq⟩
  have hfb_iff : ∀ u, 2 ≤ (b.filter (· ≤ u)).card ↔ x1 ≤ u := fun u =>
    h4_r1_h4_filter_b_card_ge2 (hb_eq0.trans (by rw [hLb2_eq])) (hLb2_eq ▸ hsb2)
      (fun x hx => (hLb2_p x (hLb2_eq ▸ hx)).2) hW21
  have hfc_iff : ∀ u, 2 ≤ (c.filter (fun y => 2 ≤ y ∧ y ≤ u)).card ↔ y1 ≤ u := fun u =>
    h4_r1_h4_filter_c_card_ge2 (hc_eq1.trans (by rw [hLc2_eq])) (hLc2_eq ▸ hsc2)
      (fun y hy => hLc2_p y (hLc2_eq ▸ hy)) hV21
  have hx1_eq_y1 : x1 = y1 := by
    have h1 : ¬ x1 < y1 := fun hlt => hnot_lt ⟨x1, (hfb_iff x1).mpr le_rfl, by
      by_contra h2; have := (hfc_iff x1).mp (by omega); omega⟩
    have h2 : ¬ y1 < x1 := fun hgt => hnot_gt ⟨y1, (hfc_iff y1).mpr le_rfl, by
      by_contra h3; have := (hfb_iff y1).mp (by omega); omega⟩
    omega
  rcases hbigW2 with ⟨t, ht4, hbt_ge2, hbt_lt1, hc6, ⟨W, hW_in, hWm, W', hW'_in, hW'm, hW_lo, hW_hi⟩,
    ⟨V, hV_in, hVm, V', hV'_in, hV'm, hV_hi, hLc_le_t⟩⟩
  have ht_eq_x1 : t = x1 := by
    have hle : x1 ≤ t := (hfb_iff t).mp hbt_ge2
    have hge : t ≤ x1 := by
      by_contra hlt
      have hx01 : x0 ≤ x1 := (List.pairwise_cons.mp (hLb2_eq ▸ hsb2)).1 x1 (by simp)
      have hsub : (x0 ::ₘ {x1} : Multiset ℕ) ≤ b.filter (· < t) := by
        rw [hb_eq0, hLb2_eq]
        have h1 : (x0 ::ₘ {x1} : Multiset ℕ) ≤ W₁ ::ₘ W₂ ::ₘ ((x0 :: x1 :: Lb2r : List ℕ) : Multiset ℕ) := by
          simp only [multiset_coe_cons_eq]
          exact Multiset.le_iff_count.mpr fun u => by simp only [Multiset.count_cons, Multiset.count_singleton]; omega
        exact (Multiset.le_filter).mpr ⟨h1, fun u hu => by
          rcases Multiset.mem_cons.mp hu with rfl | h2; · omega
          · rw [Multiset.mem_singleton.mp h2]; omega⟩
      have hc := Multiset.card_le_card hsub; simp at hc; omega
    omega
  subst ht_eq_x1
  have hW_eq : W = W₁ := le_antisymm (h4_r1_h4_mem_le_top hb_eq hLb2_p hW23 hW21 W hW_in) (hWm W₁ (by rw [hb_eq0]; simp))
  subst hW_eq
  have hW'_eq : W' = W₂ := by
    have hle : W' ≤ W₂ := by
      rw [hb_eq0, Multiset.erase_cons_head] at hW'_in
      rcases Multiset.mem_cons.mp hW'_in with rfl | h2; · exact le_rfl
      · exact (hLb2_p W' (Multiset.mem_coe.mp h2)).2
    have hge : W₂ ≤ W' := hW'm W₂ (by rw [hb_eq0, Multiset.erase_cons_head]; simp)
    omega
  subst hW'_eq
  have hV_eq : V = V₁ := le_antisymm (h4_r1_h4_mem_le_top hc_eq hLc2_p hV23 hV21 V hV_in) (hVm V₁ (by rw [hc_eq1]; simp))
  subst hV_eq
  have hV'_eq : V' = V₂ := by
    have hle : V' ≤ V₂ := by
      rw [hc_eq1, Multiset.erase_cons_head] at hV'_in
      rcases Multiset.mem_cons.mp hV'_in with rfl | h2; · exact le_rfl
      · rcases Multiset.mem_add.mp h2 with h3 | h3
        · exact (hLc2_p V' (Multiset.mem_coe.mp h3)).2
        · rw [Multiset.mem_singleton.mp h3]; omega
    have hge : V₂ ≤ V' := hV'm V₂ (by rw [hc_eq1, Multiset.erase_cons_head]; simp)
    omega
  subst hV'_eq
  have hLc2_ge3 : 3 ≤ Lc2.length := by
    have : c.card = 3 + Lc2.length := by rw [hc_eq1]; simp; omega
    omega
  have hLc_p' : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ t := fun y hy =>
    ⟨(hLc2_p y hy).1, hLc_le_t y (by rw [hc_eq1, Multiset.erase_cons_head, Multiset.erase_cons_head]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy)))⟩
  have htail_c_t : ∀ j (hj : j < Lc2.length), 1 ≤ j → Lc2[j]'hj = t := fun j hj hj1 => by
    have hge : t ≤ Lc2[j]'hj := by
      by_cases h1 : j = 1; · subst h1; simp [hLc2_eq, hx1_eq_y1]
      · have := (List.pairwise_iff_getElem.mp hsc2) 1 j (by omega) hj (by omega); simpa [hLc2_eq, hx1_eq_y1] using this
    have hle : Lc2[j]'hj ≤ t := (hLc_p' _ (List.getElem_mem hj)).2
    omega
  have ht_V : t ≤ V' := by rw [hx1_eq_y1]; exact (hLc2_p y1 (by rw [hLc2_eq]; simp)).2
  exact h4_sub4_D1_tge4_bigW2 hb_all.1 hc_all.1 hq4 hqp hp7 hd_eq ha_eq hbc_card hb_eq0 hc_eq1
    ht4 hW_lo hW_hi hW21 ht_V hV_hi hV21 hsA2 hsb2 hsc2 hLb2_p hLc_p'
    hLb2_ge2 hLc2_ge3 (by simp [hLb2_eq]) htail_c_t hnot_c1_b hnot_c1_c

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H4 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4.solution_impl
