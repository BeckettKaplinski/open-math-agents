import OMAReductions.R_mo_472145_R1

/-!
For a subgroup of prime-power index, a Sylow subgroup acts transitively on the
cosets. Inside that Sylow subgroup, enlarge the stabilizer to a maximal subgroup.
It is normal, so every element outside it moves every coset.
-/

private theorem split_cosets {G : Type} [Group G] [Finite G] (P M : Subgroup G)
    (hc : P.index.Coprime M.index) (y : G) :
    ∃ a : P, ∃ b : G, b ∈ M ∧ y = (a : G) * b := by
  let f : G ⧸ (P ⊓ M) → (G ⧸ P) × (G ⧸ M) :=
    fun z => (Subgroup.quotientMapOfLE inf_le_left z, Subgroup.quotientMapOfLE inf_le_right z)
  have hinj : Function.Injective f := by
    intro u v he
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective v
    change ((u : G ⧸ P), (u : G ⧸ M)) = ((v : G ⧸ P), (v : G ⧸ M)) at he
    apply QuotientGroup.eq.mpr
    exact ⟨QuotientGroup.eq.mp (Prod.mk.inj he).1, QuotientGroup.eq.mp (Prod.mk.inj he).2⟩
  have hs : Function.Surjective f := by
    suffices h : Nat.card ((G ⧸ P) × (G ⧸ M)) ≤ Nat.card (G ⧸ (P ⊓ M)) from
      (hinj.bijective_of_nat_card_le h).2
    rw [Nat.card_prod]
    exact Nat.le_of_dvd Nat.card_pos (hc.mul_dvd_of_dvd_of_dvd
      (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right))
  obtain ⟨z, hz⟩ := hs (((1 : G) : G ⧸ P), (y : G ⧸ M))
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
  change ((a : G ⧸ P), (a : G ⧸ M)) = (((1 : G) : G ⧸ P), (y : G ⧸ M)) at hz
  obtain ⟨ha, hb⟩ := Prod.mk.inj hz
  have ha' : a ∈ P := by simpa using QuotientGroup.eq.mp ha.symm
  exact ⟨⟨a, ha'⟩, a⁻¹ * y, QuotientGroup.eq.mp hb, (mul_inv_cancel_left a y).symm⟩

theorem OMA.solution : OMA.R_mo_472145_R1.H1 := by
  classical
  rintro L _ _ M hM ⟨p, j, hp, _, hj⟩
  have : Fact p.Prime := ⟨hp⟩
  let S : Sylow p L := Classical.arbitrary _
  let P : Subgroup L := S
  have hP : IsPGroup p P := S.isPGroup'
  have hc : P.index.Coprime M.index := by
    rw [hj]
    exact hp.coprime_pow_of_not_dvd S.not_dvd_index
  have hK : M.subgroupOf P ≠ ⊤ := by
    intro he
    apply hM.1
    apply (Subgroup.eq_top_iff' M).mpr
    intro y
    obtain ⟨a, b, hb, rfl⟩ := split_cosets P M hc y
    exact M.mul_mem (Subgroup.mem_subgroupOf.mp ((Subgroup.eq_top_iff' _).mp he a)) hb
  let : Finite (Subgroup P) :=
    Finite.of_injective (fun U : Subgroup P => (U : Set P)) SetLike.coe_injective
  obtain ⟨N, hN, hKN⟩ := (eq_top_or_exists_le_coatom (M.subgroupOf P)).resolve_left hK
  have : Group.IsNilpotent P := hP.isNilpotent
  have hn : N.Normal := Subgroup.NormalizerCondition.normal_of_coatom N
    Group.normalizerCondition_of_isNilpotent hN
  obtain ⟨x, _, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hN.1)
  obtain ⟨k, hk⟩ := hP.exists_orderOf_eq_pow x
  have hkpos : 0 < k := by
    by_contra! hz
    rw [show k = 0 by omega, pow_zero, orderOf_eq_one_iff] at hk
    apply hx
    rw [hk]
    exact N.one_mem
  refine ⟨x, p, k, hp, hkpos, (Subgroup.orderOf_coe x).trans hk, ?_⟩
  intro y hy
  obtain ⟨a, b, hb, rfl⟩ := split_cosets P M hc y
  have hm : a⁻¹ * x * a ∈ M.subgroupOf P := by
    apply Subgroup.mem_subgroupOf.mpr
    change (a : L)⁻¹ * (x : L) * (a : L) ∈ M
    have hh := M.mul_mem (M.mul_mem hb hy) (M.inv_mem hb)
    simpa [mul_assoc] using hh
  apply hx
  simpa [mul_assoc] using hn.conj_mem _ (hKN hm) a
