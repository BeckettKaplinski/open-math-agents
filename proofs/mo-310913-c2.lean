import OMAStatements.S_mo_310913_c2

open Matrix OMA.S_mo_310913_c2
namespace OMA.S_mo_310913_c2
variable {n : ℕ} {ν : Fin n → ℝ} {p : Edge n → ℝ}

private lemma recover (S : Finset (Edge n)) (hp : constraints S p = rhs ν)
    (hi : Function.Injective (constraints S)) : candidate ν S = p := by
  let A := LinearMap.toMatrix' (constraints S)
  have ha (v) : A *ᵥ v = constraints S v := LinearMap.toMatrix'_mulVec _ _
  have hg : Function.Injective (Aᴴ * A).mulVec := by
    intro a b h
    have hz : (Aᴴ * A) *ᵥ (a - b) = 0 := by rw [mulVec_sub, h, sub_self]
    rw [conjTranspose_mul_self_mulVec_eq_zero, ha, map_sub, sub_eq_zero] at hz
    exact hi hz
  have hu := (isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hg)
  change (Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ rhs ν) = p
  rw [← hp, ← ha, mulVec_mulVec p, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

private noncomputable def supp (p : Edge n → ℝ) :=
  Finset.univ.filter (fun e => 0 < p e)

private lemma mem_supp {e : Edge n} : e ∈ supp p ↔ 0 < p e := by simp [supp]

private lemma equations (hp : Coupling ν p) : constraints (supp p) p = rhs ν := by
  funext k
  rcases k with i | j | e
  · exact hp.2.1 i
  · exact hp.2.2 j
  · change (if e ∈ supp p then 0 else p e) = 0
    split
    · rfl
    · rename_i h
      exact le_antisymm (le_of_not_gt (mt mem_supp.mpr h)) (hp.1 e)

private lemma direction (S : Finset (Edge n)) (w : Edge n → ℝ)
    (hi : ¬ Function.Injective (constraints S)) :
    ∃ v, constraints S v = 0 ∧ v ≠ 0 ∧ 0 ≤ w ⬝ᵥ v := by
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨a,b,hab,hne⟩ := hi
  have hz : constraints S (a - b) = 0 := by rw [map_sub, hab, sub_self]
  rcases le_total 0 (w ⬝ᵥ (a - b)) with h | h
  · exact ⟨_, hz, sub_ne_zero.mpr hne, h⟩
  · exact ⟨-(a - b), by rw [map_neg, hz, neg_zero],
      neg_ne_zero.mpr (sub_ne_zero.mpr hne), by rw [dotProduct_neg]; exact neg_nonneg.mpr h⟩

private lemma shrink (w : Edge n → ℝ) (hp : Coupling ν p)
    (hi : ¬ Function.Injective (constraints (supp p))) :
    ∃ q, Coupling ν q ∧ w ⬝ᵥ q ≤ w ⬝ᵥ p ∧ (supp q).card < (supp p).card := by
  obtain ⟨v,hv,hne,hw⟩ := direction _ w hi
  have hr (i : Fin n) : ∑ j, v (i,j) = 0 := congrFun hv (.inl i)
  have hout (e) (he : e ∉ supp p) : v e = 0 := by
    have h : (if e ∈ supp p then 0 else v e) = 0 := congrFun hv (.inr (.inr e))
    rwa [if_neg he] at h
  let T := Finset.univ.filter (fun e => 0 < v e)
  have ht (e) : e ∈ T ↔ 0 < v e := by simp [T]
  have hex : T.Nonempty := by
    by_contra h
    have hn (e) : v e ≤ 0 := le_of_not_gt fun he => h ⟨e, (ht e).mpr he⟩
    apply hne
    funext e
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hn (e.1,j))).mp
      (hr e.1) e.2 (Finset.mem_univ _)
  obtain ⟨k,hk,hm⟩ := Finset.exists_min_image T (fun e => p e / v e) hex
  have hvk := (ht k).mp hk
  have hkp : k ∈ supp p := by
    by_contra h
    exact hvk.ne' (hout k h)
  let t := p k / v k
  have ht0 : 0 ≤ t := div_nonneg (hp.1 k) hvk.le
  let q := p - t • v
  have hq (e) : q e = p e - t * v e := rfl
  have hq0 (e) : 0 ≤ q e := by
    rw [hq, sub_nonneg]
    rcases lt_or_ge 0 (v e) with h | h
    · exact (le_div_iff₀ h).mp (hm e ((ht e).mpr h))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht0 h).trans (hp.1 e)
  have heq : constraints (supp p) q = rhs ν := by
    dsimp [q]
    rw [map_sub, map_smul, hv, smul_zero, sub_zero, equations hp]
  refine ⟨q, ⟨hq0, fun i => congrFun heq (.inl i), fun j => congrFun heq (.inr (.inl j))⟩,
    ?_, Finset.card_lt_card ⟨?_, ?_⟩⟩
  · change w ⬝ᵥ (p - t • v) ≤ _
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    exact sub_le_self _ (mul_nonneg ht0 hw)
  · intro e he
    by_contra h
    apply h
    rw [mem_supp, hq, hout e h, mul_zero, sub_zero] at he
    exact mem_supp.mpr he
  · intro h
    have hpos := mem_supp.mp (h hkp)
    rw [hq, show t = p k / v k from rfl, div_mul_cancel₀ _ hvk.ne', sub_self] at hpos
    exact lt_irrefl _ hpos

private lemma reduceCost (w : Edge n → ℝ) (p : Edge n → ℝ) (hp : Coupling ν p) :
    ∃ r ∈ costs ν w, r ≤ w ⬝ᵥ p := by
  classical
  by_cases hi : Function.Injective (constraints (supp p))
  · have h := recover _ (equations hp) hi
    refine ⟨_, Finset.mem_image.mpr ⟨supp p, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩, rfl⟩, ?_⟩
    · rwa [h]
    · simp [h]
  · obtain ⟨q,hq,hc,hs⟩ := shrink w hp hi
    obtain ⟨r,hr,hle⟩ := reduceCost w q hq
    exact ⟨r,hr,hle.trans hc⟩
termination_by (supp p).card

end OMA.S_mo_310913_c2

theorem OMA.solution : type_of% @OMA.S_mo_310913_c2.main := by
  classical
  intro n d hn x _ ν hν hsum c _ _ _ _
  let w : Edge n → ℝ := fun e => c (x e.1) (x e.2)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hp : Coupling ν (fun e => ν e.2 / n) := by
    refine ⟨fun e => div_nonneg (hν _) (Nat.cast_nonneg _), fun i => ?_, fun j => ?_⟩
    · rw [← Finset.sum_div, hsum]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  obtain ⟨r,hr,_⟩ := reduceCost w _ hp
  have h : (costs ν w).Nonempty := ⟨r,hr⟩
  refine ⟨h, ?_, ?_⟩
  · obtain ⟨S,hS,he⟩ := Finset.mem_image.mp ((costs ν w).min'_mem h)
    exact ⟨candidate ν S, (Finset.mem_filter.mp hS).2, he⟩
  · rintro _ ⟨p,hp',rfl⟩
    obtain ⟨a,ha,hle⟩ := reduceCost w p hp'
    exact ((costs ν w).min'_le a ha).trans hle
