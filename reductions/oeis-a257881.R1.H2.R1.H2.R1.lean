import OMAReductions.R_oeis_a257881_R1_H2_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257881_R1_H2_R1_H2_R1
open OMA.S_oeis_a257881 Finset
open scoped Classical

/-- For each requested positive difference there is an explicit
cutoff on the initial position. Here m is the length of the first
descent, so T_m < a ≤ T_(m+1). -/
def H1 : Prop := ∀ (a d z : ℤ) (m : ℕ), 0 ≤ d → 0 < z →
    (m:ℤ)*(m+1) < 2*a → 2*a ≤ (m+1:ℤ)*(m+2) → z*(z+1) < 2*(m:ℤ) →
    ∃ i ≤ m + z.toNat + 1, y a d i = z

/-- The remaining tests for each z are finite once n and L are
supplied. Run the zero-difference seed to z, then replay only the
positive seeds actually seen before that hit. -/
def H2 : Prop := ∀ a z : ℤ, 0 < a → 0 < z → 8*a ≤ (z*(z+1)+2)*(z*(z+1)+4) →
    ∃ n L : ℕ, y a 0 n = z ∧
      ∀ i < n, 0 < y a 0 i → ∃ j ≤ L, y a (y a 0 i) j = z

lemma triangle (a : ℤ) (ha : 0 < a) :
    ∃ m : ℕ, (m:ℤ)*(m+1) < 2*a ∧ 2*a ≤ (m+1:ℤ)*(m+2) := by
  have h : ∃ m : ℕ, 2*a ≤ (m+1:ℤ)*(m+2) := by
    refine ⟨a.toNat,?_⟩
    rw [Int.toNat_of_nonneg ha.le]
    nlinarith
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  generalize he : Nat.find h = m
  cases m with
  | zero => simp; omega
  | succ m =>
    have e := Nat.find_min h (show m < Nat.find h by omega)
    push_cast
    nlinarith

-- Private lemmas from @mythintios, reductions/oeis-a257881.R1.lean
-- (PR 167597), through y_succ_ne_zero.
private theorem step_rule (A D : List ℤ) :
    step A D ∉ D ∧ A.headD 0 + step A D ∉ A ∧
    (step A D < 0 ∧ 1 ≤ A.headD 0 + step A D ∧
      (∀ h : ℤ, 1 ≤ A.headD 0 + h → h < 0 → h ∉ D →
        A.headD 0 + h ∉ A → h ≤ step A D) ∨
     0 < step A D ∧
      (∀ h : ℤ, 1 ≤ A.headD 0 + h → h < 0 → h ∉ D → A.headD 0 + h ∈ A) ∧
      (∀ h : ℤ, 0 < h → h ∉ D → A.headD 0 + h ∉ A → step A D ≤ h)) := by
  classical
  unfold step
  split
  next hex =>
    let S : Set ℤ := {h | 1 - A.headD 0 ≤ h ∧ h < 0 ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    have hn : S.Nonempty := hex
    have hb : BddAbove S := ⟨0, fun _ h => le_of_lt h.2.1⟩
    have hs := Int.csSup_mem hn hb
    exact ⟨hs.2.2.1, hs.2.2.2, Or.inl ⟨hs.2.1, by linarith [hs.1],
      fun h h₁ h₂ h₃ h₄ => le_csSup hb ⟨by linarith, h₂, h₃, h₄⟩⟩⟩
  next hex =>
    let S : Set ℤ := {h | 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    have hb : BddBelow S := ⟨0, fun _ h => le_of_lt h.1⟩
    have hfinite : {z : ℤ | z ∈ A ++ D}.Finite := by
      convert (A ++ D).toFinset.finite_toSet using 1
      ext z
      exact List.mem_toFinset.symm
    obtain ⟨K, hK⟩ := hfinite.bddAbove
    let h := max 0 (max K (K - A.headD 0)) + 1
    have hpos : 0 < h := by dsimp [h]; omega
    have hlarge : K < h ∧ K < A.headD 0 + h := by dsimp [h]; omega
    have hn : S.Nonempty := ⟨h, hpos,
      fun hm => (not_le_of_gt hlarge.1) (hK (show h ∈ A ++ D from List.mem_append_right _ hm)),
      fun hm => (not_le_of_gt hlarge.2) (hK (show _ ∈ A ++ D from List.mem_append_left _ hm))⟩
    have hs := Int.csInf_mem hn hb
    refine ⟨hs.2.1, hs.2.2, Or.inr ⟨hs.1, ?_, fun h h₁ h₂ h₃ => csInf_le hb ⟨h₁, h₂, h₃⟩⟩⟩
    intro h h₁ h₂ h₃
    by_contra h₄
    exact hex ⟨h, by linarith, h₂, h₃, h₄⟩

private theorem step_eq (a d : ℤ) (n : ℕ) :
    x a d (n + 1) = x a d n + y a d (n + 1) := by
  rfl

private theorem x_history (a d z : ℤ) (n : ℕ) :
    z ∈ (state a d n).1 ↔ ∃ i ≤ n, x a d i = z := by
  induction n with
  | zero => simp [state, x, eq_comm]
  | succ n ih =>
    change z ∈ x a d (n + 1) :: (state a d n).1 ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

private theorem y_history (a d z : ℤ) (n : ℕ) :
    z ∈ (state a d n).2 ↔ ∃ i ≤ n, y a d i = z := by
  induction n with
  | zero => simp [state, y, eq_comm]
  | succ n ih =>
    change z ∈ y a d (n + 1) :: (state a d n).2 ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

private theorem x_injective (a d : ℤ) : Function.Injective (x a d) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij heq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := (step_rule (state a d j).1 (state a d j).2).2.1
  apply h
  exact (x_history a d _ j).2 ⟨i, by omega, heq⟩

private theorem y_injective (a d : ℤ) : Function.Injective (y a d) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij heq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := (step_rule (state a d j).1 (state a d j).2).1
  apply h
  exact (y_history a d _ j).2 ⟨i, by omega, heq⟩

private theorem step_choice (a d : ℤ) (n : ℕ) :
    (y a d (n + 1) < 0 ∧ 1 ≤ x a d (n + 1) ∧
      (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → (∀ i ≤ n, y a d i ≠ h) →
        (∀ i ≤ n, x a d i ≠ x a d n + h) → h ≤ y a d (n + 1))) ∨
    (0 < y a d (n + 1) ∧
      (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → (∀ i ≤ n, y a d i ≠ h) →
        ∃ i ≤ n, x a d i = x a d n + h) ∧
      (∀ h : ℤ, 0 < h → (∀ i ≤ n, y a d i ≠ h) →
        (∀ i ≤ n, x a d i ≠ x a d n + h) → y a d (n + 1) ≤ h)) := by
  classical
  have h :
      (y a d (n + 1) < 0 ∧ 1 ≤ x a d (n + 1) ∧
        (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → h ∉ (state a d n).2 →
          x a d n + h ∉ (state a d n).1 → h ≤ y a d (n + 1))) ∨
      (0 < y a d (n + 1) ∧
        (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → h ∉ (state a d n).2 →
          x a d n + h ∈ (state a d n).1) ∧
        (∀ h : ℤ, 0 < h → h ∉ (state a d n).2 →
          x a d n + h ∉ (state a d n).1 → y a d (n + 1) ≤ h)) :=
    (step_rule (state a d n).1 (state a d n).2).2.2
  simpa only [x_history, y_history, not_exists, not_and] using h

private theorem y_succ_ne_zero (a d : ℤ) (n : ℕ) : y a d (n + 1) ≠ 0 := by
  rcases step_choice a d n with hn | hp
  · omega
  · omega

variable {a d z : ℤ} {m : ℕ}

lemma descent (hd : 0 ≤ d) (hm : (m:ℤ)*(m+1) < 2*a) :
    ∀ i ≤ m, 2*x a d i = 2*a - (i:ℤ)*(i+1) ∧ (0 < i → y a d i = -(i:ℤ)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => simp [x,state]
    | succ n =>
      have ex := (ih n (by omega) (by omega)).1
      let b := -((n:ℤ)+1)
      have hb : b < 0 := by unfold b; omega
      have pos : 1 ≤ x a d n + b := by
        have hu : (n:ℤ)+1 ≤ m := by omega
        unfold b
        nlinarith [mul_self_le_mul_self (by omega) hu]
      have fresh (i : ℕ) (h : i ≤ n) : y a d i ≠ b := by
        by_cases h0 : i = 0
        · subst i
          change d ≠ b
          omega
        rw [(ih i (by omega) (by omega)).2 (by omega)]
        unfold b
        omega
      have free (i : ℕ) (h : i ≤ n) : x a d i ≠ x a d n + b := by
        have old := (ih i (by omega) (by omega)).1
        have hn : (i:ℤ) ≤ n := by omega
        nlinarith [mul_self_le_mul_self (by omega) hn]
      have eq : y a d (n+1) = b := by
        rcases step_choice a d n with neg|up
        · have h := neg.2.2 b pos hb fresh free
          have hn := neg.1
          by_contra hn'
          let k := (-y a d (n+1)).toNat
          have ek : (k:ℤ) = -y a d (n+1) := Int.toNat_of_nonneg (by omega)
          have hk : k < n+1 := by unfold b at *; omega
          have hy := (ih k hk (by omega)).2 (by omega)
          exact hk.ne (y_injective a d (by omega))
        · obtain ⟨i,h,e⟩ := up.2.1 b pos hb fresh
          exact (free i h e).elim
      rw [step_eq,eq]
      unfold b
      push_cast
      constructor
      · linarith
      · simp

lemma deep (hd : 0 ≤ d) (hm : (m:ℤ)*(m+1) < 2*a) (n : ℕ) (hn : m ≤ n)
    (hy : y a d (n+1) < 0) : y a d (n+1) < -(m:ℤ) := by
  by_contra! h
  let i := (-y a d (n+1)).toNat
  have ei : (i:ℤ) = -y a d (n+1) := Int.toNat_of_nonneg (by omega)
  have e := (descent hd hm i (by omega)).2 (by omega)
  have := y_injective a d (show y a d i = y a d (n+1) by omega)
  omega

lemma allowance (a d : ℤ) (m t : ℕ) (hz : 0 < z) :
    let f := fun i : ℕ => y a d (m+i+1)
    let R := ∑ i ∈ range t, if f i ∈ Ioo (0:ℤ) z then f i else 0
    0 ≤ R ∧ 2*R ≤ z*(z-1) := by
  intro f R
  let S := (range t).filter fun i => f i ∈ Ioo (0:ℤ) z
  have e : R = ∑ i ∈ S, f i := by unfold S; rw [sum_filter]
  rw [e]
  constructor
  · exact sum_nonneg fun i hi => (mem_Ioo.mp (mem_filter.mp hi).2).1.le
  have inj : Function.Injective f := by
    intro i j h
    have he := y_injective a d (show y a d (m+i+1) = y a d (m+j+1) from h)
    omega
  have sub : S.image f ⊆ Ioo (0:ℤ) z := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hi).2
  have le : (∑ i ∈ S, f i) ≤ ∑ q ∈ Ioo (0:ℤ) z, q := by
    rw [show (∑ i ∈ S, f i) = ∑ q ∈ S.image f, q by rw [sum_image inj.injOn]]
    exact sum_le_sum_of_subset_of_nonneg sub fun q hq _ => (mem_Ioo.mp hq).1.le
  have eq (n : ℕ) : 2*(∑ q ∈ Ioo (0:ℤ) n, q) = (n:ℤ)*(n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases h : n = 0
      · subst n
        have he : Ioo (0:ℤ) 1 = ∅ := by ext q; simp; omega
        norm_num [he]
      have ins : Ioo (0:ℤ) (↑(n+1)) = insert (n:ℤ) (Ioo (0:ℤ) n) := by
        ext q; simp only [mem_Ioo,mem_insert]; omega
      rw [ins, sum_insert (by simp)]
      push_cast
      linarith
  have h := eq z.toNat
  rw [Int.toNat_of_nonneg hz.le] at h
  linarith

lemma under (hz : 0 < z) (miss : ∀ i ≤ m + z.toNat + 1, y a d i ≠ z)
    (t : ℕ) (ht : t < z.toNat+1) (R : ℤ) (bound : R + z < m)
    (gap : ∀ i ≤ m+t, x a d i ≤ x a d (m+t) ∨
      x a d (m+t) + m ≤ x a d i + R) : y a d (m+t+1) < z := by
  rcases step_choice a d (m+t) with neg|up
  · exact neg.1.trans hz
  have free (j : ℕ) (hj : j ≤ m+t) : x a d j ≠ x a d (m+t) + z := by
    have := gap j hj
    omega
  have := up.2.2 z hz (fun j hj => miss j (by omega)) free
  exact lt_of_le_of_ne this (miss _ (by omega))

/-- At the bottom of the descent every older position lies at
least m above the current one. The gap shrinks at most by the
sum of small positive moves. A descent restores the separation. -/
lemma clearance (hd : 0 ≤ d) (hz : 0 < z) (hm : (m:ℤ)*(m+1) < 2*a)
    (big : z*(z+1) < 2*(m:ℤ)) (miss : ∀ i ≤ m + z.toNat + 1, y a d i ≠ z) :
    let f := fun i : ℕ => y a d (m+i+1)
    let R := fun t : ℕ => ∑ i ∈ range t, if f i ∈ Ioo (0:ℤ) z then f i else 0
    ∀ t ≤ z.toNat+1, ∀ i ≤ m+t,
      x a d (m+t) ≤ x a d i + R t ∧
      (x a d i ≤ x a d (m+t) ∨ x a d (m+t) + m ≤ x a d i + R t) := by
  intro f R t
  induction t with
  | zero =>
    intro _ i hi
    simp only [R, sum_range_zero, add_zero] at *
    rcases hi.eq_or_lt with e|e
    · subst i; exact ⟨le_rfl,Or.inl le_rfl⟩
    have hx := (descent hd hm m le_rfl).1
    have hi' := (descent hd hm i hi).1
    have h : (i:ℤ)+1 ≤ m := by omega
    have : x a d m + m ≤ x a d i := by
      nlinarith [mul_self_le_mul_self (by omega) h]
    omega
  | succ t ih =>
    intro ht i hi
    have budget : 2*R t ≤ z*(z-1) := (allowance a d m t hz).2
    have small := under hz miss t (by omega) (R t) (by nlinarith)
      (fun j hj => (ih (by omega) j hj).2)
    rw [← Nat.add_assoc] at hi ⊢
    rcases hi.eq_or_lt with e|e
    · subst i
      have hp : 0 ≤ R (t+1) := (allowance a d m (t+1) hz).1
      omega
    obtain ⟨h,g⟩ := ih (by omega) i (by omega)
    have cost : R (t+1) = R t + if y a d (m+t+1) ∈ Ioo (0:ℤ) z then
        y a d (m+t+1) else 0 := sum_range_succ _ t
    rw [step_eq,cost]
    split
    next hpos =>
      have := (mem_Ioo.mp hpos).1
      omega
    next hneg =>
      have ne := y_succ_ne_zero a d (m+t)
      rw [mem_Ioo] at hneg
      have := deep hd hm (m+t) (by omega) (by omega)
      omega

theorem large_seed : H1 := by
  intro a d z m hd hz hm htop big
  by_contra! miss
  let f := fun t : ℕ => y a d (m+t+1)
  let W := range (z.toNat+1)
  let P := W.filter fun t => 0 < f t
  let R := fun t : ℕ => ∑ i ∈ range t, if f i ∈ Ioo (0:ℤ) z then f i else 0
  have small (t : ℕ) (ht : t ∈ W) : f t < z := by
    have h := mem_range.mp ht
    have budget : 2*R t ≤ z*(z-1) := (allowance a d m t hz).2
    exact under hz miss t h (R t) (by nlinarith) (fun j hj => (clearance hd hz hm big miss t h.le j hj).2)
  have pc : P.card ≤ (Ioo (0:ℤ) z).card := by
    apply card_le_card_of_injOn f
    · intro t ht
      obtain ⟨ht,hp⟩ := mem_filter.mp ht
      exact mem_Ioo.mpr ⟨hp,small t ht⟩
    · intro i _ j _ h
      have he := y_injective a d (show y a d (m+i+1) = y a d (m+j+1) from h)
      omega
  rw [Int.card_Ioo] at pc
  have sum : (∑ t ∈ W, f t) ≤
      R (z.toNat+1) + ((P.card:ℤ) - (z+1))*m := by
    calc
      _ ≤ ∑ t ∈ W, ((if f t ∈ Ioo (0:ℤ) z then f t else 0) +
          ((if 0 < f t then (m:ℤ) else 0) - m)) := by
        apply sum_le_sum
        intro t ht
        have h := small t ht
        have ne : f t ≠ 0 := y_succ_ne_zero a d _
        by_cases hp : 0 < f t
        · rw [if_pos (mem_Ioo.mpr ⟨hp,h⟩), if_pos hp]; omega
        · have hy : y a d (m+t+1) < 0 := show f t < 0 by omega
          have he := deep hd hm (m+t) (by omega) hy
          change f t < _ at he
          rw [if_neg (show f t ∉ Ioo (0:ℤ) z from fun e => hp (mem_Ioo.mp e).1), if_neg hp]
          omega
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib, ← sum_filter (fun i => 0 < f i), sum_const, sum_const,
          nsmul_eq_mul, nsmul_eq_mul, sub_mul]
        rw [show W.card = z.toNat+1 from card_range _, Nat.cast_add, Nat.cast_one,
          Int.toNat_of_nonneg hz.le]
  have budget : 2*R (z.toNat+1) ≤ z*(z-1) := (allowance a d m _ hz).2
  have walk (k : ℕ) : x a d (m+k) = x a d m + ∑ t ∈ range k, f t := by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc,step_eq,ih,sum_range_succ,add_assoc]
  have height := (descent hd hm m le_rfl).1
  have hx (n : ℕ) : 0 < x a d n := by
    induction n with
    | zero =>
      change 0 < a
      nlinarith
    | succ n ih =>
      rcases step_choice a d n with g|g
      · exact lt_of_lt_of_le zero_lt_one g.2.1
      · rw [step_eq]; exact add_pos ih g.1
  have pos := hx (m+(z.toNat+1))
  rw [walk] at pos
  change 0 < x a d m + ∑ t ∈ W, f t at pos
  have cp : (P.card:ℤ) ≤ z-1 := by omega
  nlinarith [mul_le_mul_of_nonneg_right cp (show 0 ≤ (m:ℤ) by omega)]

/-- The only seed change that can affect the next chosen jump
is the one that forbids that very jump. The reference seed is 0. -/
lemma replay_next (a d : ℤ) (n : ℕ)
    (hx : ∀ i ≤ n, x a d i = x a 0 i)
    (hy : ∀ i ≤ n, 0 < i → y a d i = y a 0 i)
    (avoid : y a 0 (n+1) ≠ d) : y a d (n+1) = y a 0 (n+1) := by
  have ed : ∀ i ≤ n, y a d i ≠ y a 0 (n+1) := by
    intro i hi
    by_cases h : i = 0
    · subst i; exact avoid.symm
    rw [hy i hi (by omega)]
    exact fun e => (by omega : i ≠ n+1) (y_injective a 0 e)
  have ez : ∀ i ≤ n, y a 0 i ≠ y a d (n+1) := by
    intro i hi
    by_cases h : i = 0
    · subst i; exact (y_succ_ne_zero a d n).symm
    rw [← hy i hi (by omega)]
    exact fun e => (by omega : i ≠ n+1) (y_injective a d e)
  have fd : ∀ i ≤ n, x a d i ≠ x a d n + y a 0 (n+1) := by
    intro i hi
    rw [hx i hi,hx n le_rfl,← step_eq]
    exact fun e => (by omega : i ≠ n+1) (x_injective a 0 e)
  have fz : ∀ i ≤ n, x a 0 i ≠ x a 0 n + y a d (n+1) := by
    intro i hi
    rw [← hx i hi,← hx n le_rfl,← step_eq]
    exact fun e => (by omega : i ≠ n+1) (x_injective a d e)
  have pos {b c : ℤ} (h : x a b n = x a c n) (g : 1 ≤ x a c (n+1)) :
      1 ≤ x a b n + y a c (n+1) := by rw [h,← step_eq]; exact g
  rcases step_choice a d n with l|l <;> rcases step_choice a 0 n with r|r
  · exact le_antisymm (r.2.2 _ (pos (hx n le_rfl).symm l.2.1) l.1 ez fz)
      (l.2.2 _ (pos (hx n le_rfl) r.2.1) r.1 ed fd)
  · obtain ⟨i,hi,e⟩ := r.2.1 _ (pos (hx n le_rfl).symm l.2.1) l.1 ez
    exact (fz i hi e).elim
  · obtain ⟨i,hi,e⟩ := l.2.1 _ (pos (hx n le_rfl) r.2.1) r.1 ed
    exact (fd i hi e).elim
  · exact le_antisymm (l.2.2 _ r.1 ed fd) (r.2.2 _ l.1 ez fz)

theorem replay (a d : ℤ) (n : ℕ) (avoid : ∀ i ≤ n, 0 < i → y a 0 i ≠ d) :
    (∀ i ≤ n, x a d i = x a 0 i) ∧ (∀ i ≤ n, 0 < i → y a d i = y a 0 i) := by
  induction n with
  | zero =>
    constructor
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rfl
    · intro i hi h; omega
  | succ n ih =>
    obtain ⟨hx,hy⟩ := ih fun i hi => avoid i (by omega)
    have h := replay_next a d n hx hy (avoid (n+1) le_rfl (by omega))
    constructor
    · intro i hi
      rcases hi.eq_or_lt with e|e
      · subst i; rw [step_eq,step_eq a 0,hx n le_rfl,h]
      · exact hx i (by omega)
    · intro i hi hp
      rcases hi.eq_or_lt with e|e
      · subst i; exact h
      · exact hy i (by omega) hp

/-- The finite replay test gives a single bound for *all* initial
differences, including arbitrarily large ones. -/
theorem uniform (a z : ℤ) (hz : 0 < z) (n L : ℕ) (hit : y a 0 n = z)
    (test : ∀ i < n, 0 < y a 0 i → ∃ j ≤ L, y a (y a 0 i) j = z) :
    ∀ d : ℤ, 0 ≤ d → ∃ j ≤ max n L, y a d j = z := by
  intro d hd
  have hn : 0 < n := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    change (0:ℤ) = z at hit
    omega
  by_cases h0 : d = 0
  · subst d; exact ⟨n,le_max_left _ _,hit⟩
  by_cases he : d = z
  · exact ⟨0,Nat.zero_le _,he⟩
  by_cases ex : ∃ i < n, y a 0 i = d
  · obtain ⟨i,hi,ei⟩ := ex
    obtain ⟨j,hj,ej⟩ := test i hi (by omega)
    rw [ei] at ej
    exact ⟨j,hj.trans (le_max_right _ _),ej⟩
  have avoid (i : ℕ) (hi : i ≤ n) (_ : 0 < i) : y a 0 i ≠ d := by
    rcases hi.eq_or_lt with e|e
    · subst i; omega
    · exact fun h => ex ⟨i,e,h⟩
  exact ⟨n,le_max_left _ _,((replay a d n avoid).2 n le_rfl hn).trans hit⟩

theorem main : H1 → H2 → OMA.R_oeis_a257881_R1_H2_R1.H2 := by
  intro h1 h2 a d z ha _ hd hz
  obtain ⟨m,hm,ht⟩ := triangle a ha
  by_cases big : z*(z+1) < 2*(m:ℤ)
  · obtain ⟨i,_,hi⟩ := h1 a d z m hd hz hm ht big
    exact ⟨i,hi⟩
  have hs : 8*a ≤ (z*(z+1)+2)*(z*(z+1)+4) := by
    have h : 0 ≤ 2*(m:ℤ) := by omega
    nlinarith [mul_self_le_mul_self h (le_of_not_gt big)]
  obtain ⟨n,L,hit,test⟩ := h2 a z ha hz hs
  obtain ⟨i,_,hi⟩ := uniform a z hz n L hit test d hd
  exact ⟨i,hi⟩

/-- No extra conjecture on the rate of occurrence is imposed. -/
theorem exact_test : OMA.R_oeis_a257881_R1_H2_R1.H2 ↔ H2 := by
  refine ⟨?_,main large_seed⟩
  intro all a z ha hz _
  have bound (k : ℕ) :
      ∃ L : ℕ, ∀ i < k, 0 < y a 0 i → ∃ j ≤ L, y a (y a 0 i) j = z := by
    induction k with
    | zero => exact ⟨0,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨L,hL⟩ := ih
      by_cases h : 0 < y a 0 k
      · obtain ⟨j,hj⟩ := all a (y a 0 k) z ha ha.le h.le hz
        refine ⟨max L j,fun i hi hp => ?_⟩
        by_cases e : i = k
        · subst i; exact ⟨j,le_max_right _ _,hj⟩
        obtain ⟨t,ht,et⟩ := hL i (by omega) hp
        exact ⟨t,ht.trans (le_max_left _ _),et⟩
      · refine ⟨L,fun i hi hp => hL i ?_ hp⟩
        by_cases e : i = k
        · subst i; contradiction
        omega
  obtain ⟨n,hit⟩ := all a 0 z ha ha.le le_rfl hz
  obtain ⟨L,test⟩ := bound n
  exact ⟨n,L,hit,test⟩

end OMA.R_oeis_a257881_R1_H2_R1_H2_R1
