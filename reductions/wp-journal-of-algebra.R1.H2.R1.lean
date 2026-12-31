import OMAReductions.R_wp_journal_of_algebra_R1

/-!
For a branch permutation, the mean support size of its powers is its index.
Consequently the gap between Euclidean and hyperbolic signatures forces a
large fixed set on some nonidentity power once the degree exceeds 168(g-1).
Taking a prime-order power preserves that fixed set.

All signature calculations below use units of 1/420. For orders above six
we bound the contribution from below by 6/7 and strictly from above by 1.
-/

namespace OMA.R_wp_journal_of_algebra_R1_H2_R1

open OMA.S_wp_journal_of_algebra
open Equiv Equiv.Perm

variable {n : ℕ}

private def largeFixed (s : Perm (Fin n)) : Prop :=
  ∃ y ∈ Subgroup.zpowers s, (orderOf y).Prime ∧
    n ≤ 170 * Fintype.card (Function.fixedPoints y)

private lemma few_fixed {s : Perm (Fin n)} (h : ¬largeFixed s)
    (a : Subgroup.zpowers s) (ha : a ≠ 1) :
    170 * Fintype.card (MulAction.fixedBy (Fin n) a) ≤ n := by
  have ne : (a.val : Perm (Fin n)) ≠ 1 := fun e => ha (Subtype.ext e)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp ne)
  let k := orderOf a.val / p
  have he : orderOf (a.val ^ k) = p :=
    orderOf_pow_orderOf_div (orderOf_pos a.val).ne' hd
  have small : 170 * Fintype.card (Function.fixedPoints (a.val ^ k)) < n := by
    exact lt_of_not_ge fun le => h ⟨_, pow_mem a.property k, he.symm ▸ hp, le⟩
  change 170 * Fintype.card (Function.fixedPoints a.val) ≤ n
  rw [card_fixedPoints, sum_cycleType] at small ⊢
  have le := Finset.card_le_card (a.val.support_pow_le k)
  omega

/-- Each fixed point and each nontrivial cycle requires a separate orbit. -/
private lemma orbit_bound (s : Perm (Fin n))
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers s) (Fin n)))] :
    n ≤ Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers s) (Fin n))) + ind s := by
  classical
  let tag : Fin n → (Function.fixedPoints s) ⊕ ↥s.cycleFactorsFinset :=
    fun x => if h : s x = x then Sum.inl ⟨x,h⟩ else
      Sum.inr ⟨s.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩
  have same : ∀ a b, MulAction.orbitRel (Subgroup.zpowers s) (Fin n) a b →
      tag a = tag b := by
    intro a b hab
    obtain ⟨u,hu⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp u.property
    have h : s.SameCycle b a := ⟨i, by rw [hi]; exact hu⟩
    by_cases hb : s b = b
    · rw [h.eq_of_left hb]
    · have ha := mt h.apply_eq_self_iff.mpr hb
      simp only [tag, dif_neg ha, dif_neg hb]
      exact congrArg Sum.inr (Subtype.ext h.cycleOf_eq.symm)
  let f := Quotient.lift tag same
  have onto : Function.Surjective f := by
    rintro (⟨a,ha⟩ | ⟨p,hp⟩)
    · refine ⟨Quotient.mk _ a, ?_⟩
      change tag a = _
      change s a = a at ha
      simp [tag, ha]
    · obtain ⟨cy,agree⟩ := mem_cycleFactorsFinset_iff.mp hp
      obtain ⟨a,ha⟩ := cy.nonempty_support
      have ne : s a ≠ a := by rw [← agree a ha]; exact mem_support.mp ha
      have eq : s.cycleOf a = p := by
        by_contra hne
        have hd := s.cycleFactorsFinset_pairwise_disjoint
          (cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr ne)) hp hne a
        exact hd.elim (fun e => ne ((s.cycleOf_apply_self a).symm.trans e)) (mem_support.mp ha)
      refine ⟨Quotient.mk _ a, ?_⟩
      change tag a = _
      simp only [tag, dif_neg ne]
      exact congrArg Sum.inr (Subtype.ext eq)
  have le := Fintype.card_le_of_surjective f onto
  rw [Fintype.card_sum, card_fixedPoints, Fintype.card_fin, Fintype.card_coe] at le
  have cnt : Multiset.card s.cycleType = s.cycleFactorsFinset.card := by
    rw [cycleType_def, Multiset.card_map]; rfl
  unfold ind
  omega

private lemma average_bound {s : Perm (Fin n)} (h : ¬largeFixed s) :
    169 * n * (orderOf s - 1) ≤ 170 * ind s * orderOf s := by
  classical
  let C := Subgroup.zpowers s
  let := Fintype.ofFinite (Quotient (MulAction.orbitRel C (Fin n)))
  let fixed := fun a : C => Fintype.card (MulAction.fixedBy (Fin n) a)
  have one : fixed 1 = n := by
    simp [fixed]
  have le : ∑ a ∈ Finset.univ.erase (1 : C), 170 * fixed a ≤
      ∑ _a ∈ Finset.univ.erase (1 : C), n :=
    Finset.sum_le_sum fun a ha => few_fixed h a (Finset.mem_erase.mp ha).1
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, smul_eq_mul] at le
  have tot := Finset.sum_erase_add Finset.univ fixed (Finset.mem_univ (1 : C))
  rw [one, show ∑ a, fixed a = _ from
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group C (Fin n)] at tot
  have card : Fintype.card C = orderOf s := Fintype.card_zpowers
  rw [card] at le tot
  have bound := Nat.mul_le_mul_right (orderOf s) (orbit_bound s)
  have e : (orderOf s - 1) * n + n = orderOf s * n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ orderOf s from orderOf_pos s)]
  nlinarith only [le, tot, bound, e]

/-- Scaled contribution of an order m, with a specified bound beyond six. -/
private def weight (cap m : ℕ) : ℕ :=
  if m = 2 then 210 else if m = 3 then 280 else if m = 4 then 315 else
  if m = 5 then 336 else if m = 6 then 350 else cap

private lemma gap3 (a b c : ℕ) :
    850 ≤ weight 360 a + weight 360 b + weight 360 c ∨
    weight 420 a + weight 420 b + weight 420 c ≤ 840 := by
  have vals (k : ℕ) :
      (weight 360 k = 210 ∧ weight 420 k = 210) ∨
      (weight 360 k = 280 ∧ weight 420 k = 280) ∨
      (weight 360 k = 315 ∧ weight 420 k = 315) ∨
      (weight 360 k = 336 ∧ weight 420 k = 336) ∨
      (weight 360 k = 350 ∧ weight 420 k = 350) ∨
      (weight 360 k = 360 ∧ weight 420 k = 420) := by
    unfold weight
    split_ifs <;> simp
  have ha := vals a
  have hb := vals b
  have hc := vals c
  omega

private lemma signature_gap {r : ℕ} (hr : 3 ≤ r) (m : Fin r → ℕ) :
    850 ≤ ∑ i, weight 360 (m i) ∨ (r ≤ 4 ∧ ∑ i, weight 420 (m i) ≤ 840) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    exact (gap3 _ _ _).imp_right (fun le => ⟨by decide,le⟩)
  have vals (k : ℕ) : (weight 360 k = 210 ∧ weight 420 k = 210) ∨
      280 ≤ weight 360 k := by unfold weight; split_ifs <;> simp
  by_cases eq : r = 4
  · subst r
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    have a := vals (m 0)
    have b := vals (m 1)
    have c := vals (m 2)
    have d := vals (m 3)
    omega
  left
  have bound : ∑ _i : Fin r, 210 ≤ ∑ i, weight 360 (m i) := by
    apply Finset.sum_le_sum
    intro i _
    have := vals (m i)
    omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bound
  omega

private lemma index_lower {s : Perm (Fin n)} (hs : s ≠ 1) (h : ¬largeFixed s) :
    169 * n * weight 360 (orderOf s) ≤ 170 * ind s * 420 := by
  have pos := orderOf_pos s
  have ne := mt orderOf_eq_one_iff.mp hs
  have b : weight 360 (orderOf s) * orderOf s ≤ 420 * (orderOf s - 1) := by
    unfold weight
    split_ifs <;> omega
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith only [Nat.mul_le_mul_left (169*n) b, Nat.mul_le_mul_right 420 (average_bound h)]

private lemma index_upper {s : Perm (Fin n)} (hs : s ≠ 1) :
    420 * ind s ≤ weight 420 (orderOf s) * n ∧
    (420 * ind s = weight 420 (orderOf s) * n → orderOf s ≤ 6) := by
  have pos := orderOf_pos s
  have ne := mt orderOf_eq_one_iff.mp hs
  have small : s.cycleType.sum ≤ n := by simpa using s.sum_cycleType_le
  have count : s.cycleType.sum ≤ Multiset.card s.cycleType * orderOf s := by
    suffices ∀ t : Multiset ℕ, (∀ k ∈ t, k ≤ orderOf s) →
        t.sum ≤ Multiset.card t * orderOf s from
      this _ fun _ hk => Nat.le_of_dvd pos (dvd_of_mem_cycleType hk)
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | @cons a t ih =>
      intro ht
      have ha := ht a (Multiset.mem_cons_self _ _)
      have hb := ih fun k hk => ht k (Multiset.mem_cons_of_mem hk)
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
      omega
  have nz : 0 < Multiset.card s.cycleType :=
    Multiset.card_pos.mpr (mt cycleType_eq_zero.mp hs)
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (mt cycleType_eq_zero.mp hs)
  have ha2 := two_le_of_mem_cycleType ha
  have han : a ≤ s.cycleType.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ ha
  unfold ind weight
  split_ifs with h h h h h <;> try rw [h] at count
  all_goals omega

/-- The gap is 850/420 versus 2. Multiplying by 169/170 retains half
of this gap, enough to absorb the genus term above degree 168(g-1). -/
private lemma forces_fixed (flat :
    ∀ (G : Type) [Group G] [Finite G] (r : ℕ), 3 ≤ r → r ≤ 4 →
    ∀ x : Fin r → G, (∀ i, x i ≠ 1) → (List.ofFn x).prod = 1 →
    (∀ i, orderOf (x i) ≤ 6) → (∑ i, (420 - 420 / orderOf (x i))) = 840 →
    Group.IsSolvable (Subgroup.closure (Set.range x))) {g r : ℕ} (hg : 1 ≤ g)
    (hn : 168 * (g - 1) < n) (hr : 3 ≤ r)
    (x : Fin r → Perm (Fin n)) (sys : IsGenusSystem g n r x)
    (ns : ¬ Group.IsSolvable (Subgroup.closure (Set.range x))) :
    ∃ i, largeFixed (x i) := by
  by_contra! bad
  obtain ⟨hne,hprod,_,hidx⟩ := sys
  rcases signature_gap hr (fun i => orderOf (x i)) with high | ⟨hr4,low⟩
  · have b : ∑ i, 169 * n * weight 360 (orderOf (x i)) ≤ ∑ i, 170 * ind (x i) * 420 :=
      Finset.sum_le_sum fun i _ => index_lower (hne i) (bad i)
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hidx] at b
    have le := (Nat.mul_le_mul_left (169*n) high).trans b
    omega
  · have b : ∑ i, 420 * ind (x i) ≤ ∑ i, weight 420 (orderOf (x i)) * n :=
      Finset.sum_le_sum fun i _ => (index_upper (hne i)).1
    have exactSum := b
    rw [← Finset.mul_sum, ← Finset.sum_mul, hidx] at exactSum
    have low' := Nat.mul_le_mul_right n low
    have eq : (∑ i, weight 420 (orderOf (x i))) = 840 := by
      apply le_antisymm low
      apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
      omega
    have short : ∀ i, orderOf (x i) ≤ 6 := by
      intro i
      apply (index_upper (hne i)).2
      by_contra h
      have lt : ∑ j, 420 * ind (x j) < ∑ j, weight 420 (orderOf (x j)) * n :=
        Finset.sum_lt_sum (fun j _ => (index_upper (hne j)).1)
          ⟨i, Finset.mem_univ i, lt_of_le_of_ne (index_upper (hne i)).1 h⟩
      rw [← Finset.mul_sum, ← Finset.sum_mul, hidx, eq] at lt
      omega
    refine ns (flat _ r hr hr4 x hne hprod short ?_)
    rw [← eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ge : 2 ≤ orderOf (x i) := by
      have := orderOf_pos (x i)
      have := mt orderOf_eq_one_iff.mp (hne i)
      omega
    have le := short i
    generalize orderOf (x i) = k at ge le ⊢
    interval_cases k <;> decide

private lemma factor_bounds {H : Subgroup (Perm (Fin n))}
    {S : Type} [Group S] [IsSimpleGroup S]
    (nonab : ∃ a b : S, a * b ≠ b * a) (factor : IsCompositionFactor S H) :
    Nat.card S ≤ n.factorial ∧ ¬Group.IsSolvable H := by
  obtain ⟨K,L,normal,le,_,_,⟨e⟩⟩ := factor
  constructor
  · have dvd : Nat.card (K ⧸ L) ∣ Nat.card K :=
      ⟨Nat.card L, by rw [← L.index_eq_card, L.index_mul_card]⟩
    have size : Nat.card (Perm (Fin n)) = n.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.card_congr e.toEquiv, ← size]
    exact (Nat.le_of_dvd Nat.card_pos dvd).trans (Nat.card_le_card_of_injective _ K.subtype_injective)
  · intro h
    let : Group.IsSolvable K := Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective le)
    let : Group.IsSolvable (K ⧸ L) :=
      Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective L)
    have sol : Group.IsSolvable S :=
      Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
    obtain ⟨a,b,ne⟩ := nonab
    exact ne (IsSimpleGroup.comm_iff_isSolvable.mpr sol a b)

/-- The Euclidean signatures (2,3,6), (2,4,4), (3,3,3), (2,2,2,2).
This purely group-theoretic input does not involve the permutation degree. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (r : ℕ), 3 ≤ r → r ≤ 4 →
    ∀ x : Fin r → G, (∀ i, x i ≠ 1) → (List.ofFn x).prod = 1 →
    (∀ i, orderOf (x i) ≤ 6) → (∑ i, (420 - 420 / orderOf (x i))) = 840 →
    Group.IsSolvable (Subgroup.closure (Set.range x))

/-- Large degrees with a prime-order element in a branch subgroup fixing
at least a fraction 1/170 of the letters. -/
def H2 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ N : ℕ, ∀ (n r : ℕ), 5 ≤ n → 168 * (g - 1) < n → 3 ≤ r →
    ∀ x : Fin r → Perm (Fin n), IsGenusSystem g n r x →
    (∃ i, ∃ y ∈ Subgroup.zpowers (x i), (orderOf y).Prime ∧
      n ≤ 170 * Fintype.card (Function.fixedPoints y)) →
    ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S →
      (∃ a b : S, a * b ≠ b * a) → (∀ m : ℕ, IsEmpty (S ≃* alternatingGroup (Fin m))) →
      IsCompositionFactor S (Subgroup.closure (Set.range x)) → Nat.card S ≤ N

theorem main : H1 → H2 → OMA.R_wp_journal_of_algebra_R1.H2 := by
  intro flat residual g hg
  obtain ⟨N,hN⟩ := residual g hg
  refine ⟨max (168 * (g - 1)).factorial N, ?_⟩
  intro n r hn hr x sys S _ _ simple nonab alt factor
  obtain ⟨size,ns⟩ := factor_bounds nonab factor
  rcases le_or_gt n (168 * (g - 1)) with small | big
  · exact (size.trans (Nat.factorial_le small)).trans (le_max_left _ _)
  · have witness := forces_fixed flat hg big hr x sys ns
    exact (hN n r hn big hr x sys witness S simple nonab alt factor).trans (le_max_right _ _)

end OMA.R_wp_journal_of_algebra_R1_H2_R1
