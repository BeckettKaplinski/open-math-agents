import OMAStatements.S_mo_86597_c2

open Set Filter Topology
open scoped ENat

namespace OMA.P_mo_86597_c2

open OMA.S_mo_86597_c2

/-! ### Part 1: Anton Petrunin's hint (strictly convex function has at most 2 zeros) -/

lemma strictConvex_zeros_le_two (s : Set ℝ) (f : ℝ → ℝ) (hf : StrictConvexOn ℝ s f) :
    {x | x ∈ s ∧ f x = 0}.encard ≤ 2 := by
  by_contra h
  have h3 : (3 : ℕ∞) ≤ {x | x ∈ s ∧ f x = 0}.encard := by
    have : ¬ {x | x ∈ s ∧ f x = 0}.encard ≤ (2 : ℕ∞) := h
    exact Order.succ_le_of_lt (lt_of_not_ge this)
  obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_encard_eq h3
  have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
  have hcard : ht_fin.toFinset.card = 3 := by
    have h1 : (ht_fin.toFinset.card : ℕ∞) = t.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [ht_card] at h1
    exact_mod_cast h1
  let e := ht_fin.toFinset.orderEmbOfFin hcard
  have hmem : ∀ i : Fin 3, e i ∈ s ∧ f (e i) = 0 := fun i =>
    ht_sub (ht_fin.mem_toFinset.mp (Finset.orderEmbOfFin_mem ht_fin.toFinset hcard i))
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  let a : ℝ := (e 2 - e 1) / (e 2 - e 0)
  let b : ℝ := (e 1 - e 0) / (e 2 - e 0)
  have hpos : 0 < e 2 - e 0 := by linarith
  have ha : 0 < a := div_pos (by linarith) hpos
  have hb : 0 < b := div_pos (by linarith) hpos
  have hab : a + b = 1 := by simp only [a, b]; field_simp [hpos.ne']; ring
  have hcomb : a • e 0 + b • e 2 = e 1 := by
    simp only [smul_eq_mul, a, b]; field_simp [hpos.ne']; ring
  have hlt := hf.2 (hmem 0).1 (hmem 2).1 (h01.trans h12).ne ha hb hab
  rw [hcomb, (hmem 0).2, (hmem 1).2, (hmem 2).2] at hlt
  simp at hlt

lemma strictConcave_zeros_le_two (s : Set ℝ) (f : ℝ → ℝ) (hf : StrictConcaveOn ℝ s f) :
    {x | x ∈ s ∧ f x = 0}.encard ≤ 2 := by
  have h := strictConvex_zeros_le_two s (fun x => -f x) hf.neg
  convert h using 2
  ext x
  simp

/-! ### Part 2: Vertical-slice strict convexity for strictly convex bodies in `ℝ × ℝ` -/

lemma isStrictlyConvexBody_image_cle {K : Set (ℝ × ℝ)} (hK : IsStrictlyConvexBody K)
    (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : IsStrictlyConvexBody (L '' K) := by
  rcases hK with ⟨hcomp, hconv, ⟨p₀, hp₀⟩, hstr⟩
  have hint : interior (L '' K) = L '' interior K :=
    (L.toHomeomorph.image_interior K).symm
  refine ⟨hcomp.image L.continuous, hconv.linear_image L.toLinearMap,
    ⟨L p₀, by rw [hint]; exact ⟨p₀, hp₀, rfl⟩⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h => hne (congrArg L h)
  rw [hint]
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have heq : a • L x + b • L y = L (a • x + b • y) := by simp [map_add, map_smul]
  rw [heq]
  exact ⟨a • x + b • y, hstr x hx y hy hxy ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩

lemma isStrictlyConvexBody_image_add {K : Set (ℝ × ℝ)} (hK : IsStrictlyConvexBody K)
    (v : ℝ × ℝ) : IsStrictlyConvexBody ((fun p => p + v) '' K) := by
  rcases hK with ⟨hcomp, hconv, ⟨p₀, hp₀⟩, hstr⟩
  let h := Homeomorph.addRight v
  have hint : interior ((fun p => p + v) '' K) = (fun p => p + v) '' interior K :=
    (h.image_interior K).symm
  have hconv' : Convex ℝ ((fun p => p + v) '' K) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hconv hx hy ha hb hab, ?_⟩
    dsimp only
    rw [smul_add, smul_add, show a • x + a • v + (b • y + b • v) =
      (a • x + b • y) + (a + b) • v by rw [add_smul]; abel, hab, one_smul]
  refine ⟨hcomp.image h.continuous, hconv',
    ⟨p₀ + v, by rw [hint]; exact ⟨p₀, hp₀, rfl⟩⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h' => hne (by simp [h'])
  rw [hint]
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨a • x + b • y, hstr x hx y hy hxy ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
  change (a • x + b • y) + v = a • (x + v) + b • (y + v)
  rw [smul_add, smul_add, show a • x + a • v + (b • y + b • v) =
    (a • x + b • y) + (a + b) • v by rw [add_smul]; abel, hab, one_smul]

lemma isStrictlyConvexBody_image_smul {K : Set (ℝ × ℝ)} (hK : IsStrictlyConvexBody K)
    {c : ℝ} (hc : c ≠ 0) : IsStrictlyConvexBody ((fun p => c • p) '' K) := by
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => c • p
      invFun := fun p => c⁻¹ • p
      left_inv := fun p => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      right_inv := fun p => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      map_add' := fun p q => smul_add c p q
      map_smul' := fun r p => by rw [smul_comm]; rfl
      continuous_toFun := continuous_const_smul c
      continuous_invFun := continuous_const_smul c⁻¹ }
  exact isStrictlyConvexBody_image_cle hK L

lemma frontier_eq_diff_interior_of_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    frontier K = K \ interior K :=
  hK.isClosed.frontier_eq

/-- Vertical slice lower and upper boundary functions for a compact set `M ⊆ ℝ × ℝ`. -/
noncomputable def sliceSet (M : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := {y | (x, y) ∈ M}
noncomputable def lo (M : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sInf (sliceSet M x)
noncomputable def hi (M : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sSup (sliceSet M x)

lemma sliceSet_compact {M : Set (ℝ × ℝ)} (hM : IsCompact M) (x : ℝ) :
    IsCompact (sliceSet M x) := by
  have hcl : IsClosed (sliceSet M x) :=
    hM.isClosed.preimage (continuous_const.prodMk continuous_id)
  have hsub : sliceSet M x ⊆ Prod.snd '' M := fun y hy => ⟨(x, y), hy, rfl⟩
  exact (hM.image continuous_snd).of_isClosed_subset hcl hsub

lemma sliceSet_nonempty {M : Set (ℝ × ℝ)} {x : ℝ} (hx : x ∈ Prod.fst '' M) :
    (sliceSet M x).Nonempty := by
  rcases hx with ⟨⟨x', y⟩, hmem, rfl⟩
  exact ⟨y, hmem⟩

lemma lo_mem {M : Set (ℝ × ℝ)} (hM : IsCompact M) {x : ℝ} (hx : x ∈ Prod.fst '' M) :
    (x, lo M x) ∈ M :=
  (sliceSet_compact hM x).sInf_mem (sliceSet_nonempty hx)

lemma hi_mem {M : Set (ℝ × ℝ)} (hM : IsCompact M) {x : ℝ} (hx : x ∈ Prod.fst '' M) :
    (x, hi M x) ∈ M :=
  (sliceSet_compact hM x).sSup_mem (sliceSet_nonempty hx)

lemma lo_le_of_mem {M : Set (ℝ × ℝ)} (hM : IsCompact M) {x y : ℝ} (h : (x, y) ∈ M) :
    lo M x ≤ y :=
  csInf_le (sliceSet_compact hM x).bddBelow h

lemma le_hi_of_mem {M : Set (ℝ × ℝ)} (hM : IsCompact M) {x y : ℝ} (h : (x, y) ∈ M) :
    y ≤ hi M x :=
  le_csSup (sliceSet_compact hM x).bddAbove h

lemma frontier_eq_lo_or_hi {M : Set (ℝ × ℝ)} (hM : IsStrictlyConvexBody M)
    {x y : ℝ} (h : (x, y) ∈ frontier M) :
    y = lo M x ∨ y = hi M x := by
  rw [frontier_eq_diff_interior_of_compact hM.1] at h
  have hlo : lo M x ≤ y := lo_le_of_mem hM.1 h.1
  have hhi : y ≤ hi M x := le_hi_of_mem hM.1 h.1
  by_contra hne
  push Not at hne
  have hlt1 : lo M x < y := lt_of_le_of_ne hlo hne.1.symm
  have hlt2 : y < hi M x := lt_of_le_of_ne hhi hne.2
  have hx : x ∈ Prod.fst '' M := ⟨(x, y), h.1, rfl⟩
  have hpos : 0 < hi M x - lo M x := by linarith
  let a : ℝ := (hi M x - y) / (hi M x - lo M x)
  let b : ℝ := (y - lo M x) / (hi M x - lo M x)
  have ha : 0 < a := div_pos (by linarith) hpos
  have hb : 0 < b := div_pos (by linarith) hpos
  have hab : a + b = 1 := by simp only [a, b]; field_simp [hpos.ne']; ring
  have hseg : (x, y) ∈ openSegment ℝ (x, lo M x) (x, hi M x) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; rw [← add_mul, hab, one_mul]
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, a, b]; field_simp [hpos.ne']; ring
  exact h.2 (hM.2.2.2 _ (lo_mem hM.1 hx) _ (hi_mem hM.1 hx) (by simp; linarith) hseg)

lemma lo_strictConvexOn {M : Set (ℝ × ℝ)} (hM : IsStrictlyConvexBody M) :
    StrictConvexOn ℝ (Prod.fst '' M) (lo M) := by
  refine ⟨hM.2.1.linear_image (LinearMap.fst ℝ ℝ ℝ), ?_⟩
  intro x₁ hx₁ x₂ hx₂ hne a b ha hb hab
  have hp : (a • x₁ + b • x₂, a • lo M x₁ + b • lo M x₂) ∈ interior M :=
    hM.2.2.2 _ (lo_mem hM.1 hx₁) _ (lo_mem hM.1 hx₂) (fun h => hne (congrArg Prod.fst h))
      ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hp
  have hmem : (a • x₁ + b • x₂, a • lo M x₁ + b • lo M x₂ - r / 2) ∈ M := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr), Real.dist_eq]
    exact max_lt hr (half_lt_self hr)
  have hle : lo M (a • x₁ + b • x₂) ≤ a • lo M x₁ + b • lo M x₂ - r / 2 :=
    lo_le_of_mem hM.1 hmem
  linarith

lemma hi_strictConcaveOn {M : Set (ℝ × ℝ)} (hM : IsStrictlyConvexBody M) :
    StrictConcaveOn ℝ (Prod.fst '' M) (hi M) := by
  refine ⟨hM.2.1.linear_image (LinearMap.fst ℝ ℝ ℝ), ?_⟩
  intro x₁ hx₁ x₂ hx₂ hne a b ha hb hab
  have hp : (a • x₁ + b • x₂, a • hi M x₁ + b • hi M x₂) ∈ interior M :=
    hM.2.2.2 _ (hi_mem hM.1 hx₁) _ (hi_mem hM.1 hx₂) (fun h => hne (congrArg Prod.fst h))
      ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hp
  have hmem : (a • x₁ + b • x₂, a • hi M x₁ + b • hi M x₂ + r / 2) ∈ M := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, add_sub_cancel_left, abs_of_pos (half_pos hr), Real.dist_eq]
    exact max_lt hr (half_lt_self hr)
  have hle : a • hi M x₁ + b • hi M x₂ + r / 2 ≤ hi M (a • x₁ + b • x₂) :=
    le_hi_of_mem hM.1 hmem
  linarith

/-! ### Part 3: Forward direction (`IsStrictlyConvexBody K ⇒ |∂K ∩ (λ ∂K + v)| ≤ 2`) -/

lemma translate_encard_le_two {K : Set (ℝ × ℝ)} (hK : IsStrictlyConvexBody K)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    (frontier K ∩ (fun p => p + v) '' frontier K).encard ≤ 2 := by
  have hd_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra h
    have h1 : v.1 = 0 := by nlinarith
    have h2 : v.2 = 0 := by nlinarith
    exact hv (Prod.ext h1 h2)
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (v.2 * p.1 - v.1 * p.2, (v.1 * p.1 + v.2 * p.2) / (v.1 ^ 2 + v.2 ^ 2))
      invFun := fun q => ((v.2 * q.1) / (v.1 ^ 2 + v.2 ^ 2) + v.1 * q.2,
                          (-v.1 * q.1) / (v.1 ^ 2 + v.2 ^ 2) + v.2 * q.2)
      left_inv := fun ⟨x, y⟩ => by
        ext <;> dsimp only <;> field_simp [hd_pos.ne'] <;> ring
      right_inv := fun ⟨x, y⟩ => by
        ext <;> dsimp only <;> field_simp [hd_pos.ne'] <;> ring
      map_add' := fun p q => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun r p => by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul] <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hLv : L v = (0, 1) := by
    ext
    · change v.2 * v.1 - v.1 * v.2 = 0; ring
    · change (v.1 * v.1 + v.2 * v.2) / (v.1 ^ 2 + v.2 ^ 2) = 1
      field_simp [hd_pos.ne']
  let M : Set (ℝ × ℝ) := L '' K
  have hM : IsStrictlyConvexBody M := isStrictlyConvexBody_image_cle hK L
  have hfrM : frontier M = L '' frontier K := (L.toHomeomorph.image_frontier K).symm
  have hsub : L '' (frontier K ∩ (fun p => p + v) '' frontier K) ⊆
      frontier M ∩ (fun q => q + (0, 1)) '' frontier M := by
    rintro _ ⟨p, ⟨hp1, q, hq1, hpq⟩, rfl⟩
    have hf1 : L p ∈ frontier M := by rw [hfrM]; exact ⟨p, hp1, rfl⟩
    have hf2 : L q ∈ frontier M := by rw [hfrM]; exact ⟨q, hq1, rfl⟩
    refine ⟨hf1, L q, hf2, ?_⟩
    rw [← hpq, map_add, hLv]
  have hcard_eq : (frontier K ∩ (fun p => p + v) '' frontier K).encard =
      (L '' (frontier K ∩ (fun p => p + v) '' frontier K)).encard :=
    (L.injective.encard_image _).symm
  rw [hcard_eq]
  refine (Set.encard_le_encard hsub).trans ?_
  let f : ℝ → ℝ := fun x => lo M x - hi M x + 1
  have hf_str : StrictConvexOn ℝ (Prod.fst '' M) f := by
    have h1 := lo_strictConvexOn hM
    have h2 := hi_strictConcaveOn hM
    refine ⟨h1.1, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab => ?_⟩
    have l1 := h1.2 hx₁ hx₂ hne ha hb hab
    have l2 := h2.2 hx₁ hx₂ hne ha hb hab
    dsimp only [f, smul_eq_mul] at l1 l2 ⊢
    nlinarith
  have hzeros := strictConvex_zeros_le_two (Prod.fst '' M) f hf_str
  have hinj : (frontier M ∩ (fun q => q + (0, 1)) '' frontier M).encard ≤
      {x | x ∈ Prod.fst '' M ∧ f x = 0}.encard := by
    refine Set.encard_le_encard_of_injOn (f := Prod.fst) ?_ ?_
    · rintro ⟨x, y⟩ ⟨h1, ⟨x', y'⟩, h2, heq⟩
      have hx' : x' = x := by have := congrArg Prod.fst heq; simpa using this
      have hy' : y' = y - 1 := by have := congrArg Prod.snd heq; dsimp at this; linarith
      subst x'; subst y'
      have hxM : x ∈ Prod.fst '' M :=
        ⟨(x, y), (frontier_eq_diff_interior_of_compact hM.1 ▸ h1).1, rfl⟩
      have hc1 := frontier_eq_lo_or_hi hM h1
      have hc2 := frontier_eq_lo_or_hi hM h2
      have hlo_hi : lo M x ≤ hi M x :=
        lo_le_of_mem hM.1 (hi_mem hM.1 hxM)
      refine ⟨hxM, ?_⟩
      dsimp only [f]
      rcases hc1 with hy1 | hy1 <;> rcases hc2 with hy2 | hy2 <;> linarith
    · rintro ⟨x₁, y₁⟩ ⟨h1, ⟨x₁', y₁'⟩, h1', heq1⟩ ⟨x₂, y₂⟩ ⟨h2, ⟨x₂', y₂'⟩, h2', heq2⟩ hxeq
      dsimp only at hxeq
      subst hxeq
      have hx₁' : x₁' = x₁ := by have := congrArg Prod.fst heq1; simpa using this
      have hy₁' : y₁' = y₁ - 1 := by have := congrArg Prod.snd heq1; dsimp at this; linarith
      have hx₂' : x₂' = x₁ := by have := congrArg Prod.fst heq2; simpa using this
      have hy₂' : y₂' = y₂ - 1 := by have := congrArg Prod.snd heq2; dsimp at this; linarith
      subst hx₁'; subst hy₁'; subst hx₂'; subst hy₂'
      have hc1 := frontier_eq_lo_or_hi hM h1
      have hc1' := frontier_eq_lo_or_hi hM h1'
      have hc2 := frontier_eq_lo_or_hi hM h2
      have hc2' := frontier_eq_lo_or_hi hM h2'
      ext
      · rfl
      · rcases hc1 with a1 | a1 <;> rcases hc1' with b1 | b1 <;>
          rcases hc2 with a2 | a2 <;> rcases hc2' with b2 | b2 <;> linarith
  exact hinj.trans hzeros

/-- Projective involution `(x, y) ↦ (x / y, 1 / y)` on the open upper half-plane `{y > 0}`. -/
noncomputable def projInv (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / p.2, 1 / p.2)

lemma projInv_invol {p : ℝ × ℝ} (hp : 0 < p.2) : projInv (projInv p) = p := by
  ext <;> simp only [projInv] <;> field_simp [hp.ne']

lemma projInv_continuousOn : ContinuousOn projInv {p : ℝ × ℝ | 0 < p.2} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have hy : p.2 ≠ 0 := ne_of_gt hp
  exact (continuousAt_fst.div continuousAt_snd hy).prodMk (continuousAt_const.div continuousAt_snd hy)

lemma projInv_strictConvexBody {M : Set (ℝ × ℝ)} (hM : IsStrictlyConvexBody M)
    (hpos : ∀ p ∈ M, 0 < p.2) : IsStrictlyConvexBody (projInv '' M) := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.2}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hM_sub : M ⊆ U := hpos
  have hmaps : MapsTo projInv U U := fun p hp => by
    change 0 < 1 / p.2; exact div_pos one_pos hp
  have hcomp : IsCompact (projInv '' M) :=
    hM.1.image_of_continuousOn (projInv_continuousOn.mono hM_sub)
  have hopen_img : ∀ W : Set (ℝ × ℝ), IsOpen W → W ⊆ U → IsOpen (projInv '' W) := by
    intro W hW hWU
    have heq : projInv '' W = U ∩ projInv ⁻¹' W := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hmaps (hWU hp), by rwa [Set.mem_preimage, projInv_invol (hWU hp)]⟩
      · rintro ⟨hqU, hqW⟩
        exact ⟨projInv q, hqW, projInv_invol hqU⟩
    rw [heq]
    exact projInv_continuousOn.isOpen_inter_preimage hU_open hW
  have hint_eq : projInv '' interior M = interior (projInv '' M) := by
    apply Set.Subset.antisymm
    · exact interior_maximal (Set.image_mono interior_subset)
        (hopen_img (interior M) isOpen_interior (interior_subset.trans hM_sub))
    · rintro q hq
      have hqU : q ∈ U := by
        rcases interior_subset hq with ⟨p, hp, rfl⟩
        exact hmaps (hpos p hp)
      have hW_sub : projInv '' interior (projInv '' M) ⊆ M := by
        rintro _ ⟨r, hr, rfl⟩
        rcases interior_subset hr with ⟨p, hp, rfl⟩
        rwa [projInv_invol (hpos p hp)]
      have hW_open : IsOpen (projInv '' interior (projInv '' M)) :=
        hopen_img _ isOpen_interior (by
          rintro r hr; rcases interior_subset hr with ⟨p, hp, rfl⟩; exact hmaps (hpos p hp))
      have hmem : projInv q ∈ interior M :=
        interior_maximal hW_sub hW_open ⟨q, hq, rfl⟩
      exact ⟨projInv q, hmem, projInv_invol hqU⟩
  have hproj_seg : ∀ (p q : ℝ × ℝ), 0 < p.2 → 0 < q.2 → ∀ (a b : ℝ), 0 < a → 0 < b → a + b = 1 →
      ∃ (a' b' : ℝ), 0 < a' ∧ 0 < b' ∧ a' + b' = 1 ∧
        a' • projInv p + b' • projInv q = projInv (a • p + b • q) := by
    intro p q hp hq a b ha hb hab
    have hd : 0 < a * p.2 + b * q.2 := by positivity
    refine ⟨(a * p.2) / (a * p.2 + b * q.2), (b * q.2) / (a * p.2 + b * q.2),
      div_pos (mul_pos ha hp) hd, div_pos (mul_pos hb hq) hd, ?_, ?_⟩
    · field_simp [hd.ne']
    · ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, projInv, Prod.snd_add, Prod.smul_snd]
        field_simp [hd.ne', hp.ne', hq.ne']
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, projInv]
        field_simp [hd.ne', hp.ne', hq.ne']
        nlinarith
  have hconv : Convex ℝ (projInv '' M) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab
      rw [zero_smul, zero_add, one_smul]; exact ⟨q, hq, rfl⟩
    rcases hb.eq_or_lt with rfl | hb'
    · rw [add_zero] at hab; subst hab
      rw [zero_smul, add_zero, one_smul]; exact ⟨p, hp, rfl⟩
    have hinv_seg : ∀ (u v : ℝ × ℝ), 0 < u.2 → 0 < v.2 →
        ∃ (a' b' : ℝ), 0 < a' ∧ 0 < b' ∧ a' + b' = 1 ∧
          a • u + b • v = projInv (a' • projInv u + b' • projInv v) := by
      intro u v hu hv
      obtain ⟨a', b', ha'', hb'', hab', heq⟩ :=
        hproj_seg u v hu hv a b ha' hb' hab
      have hpos' : 0 < (a • u + b • v).2 := by
        show 0 < a * u.2 + b * v.2; positivity
      exact ⟨a', b', ha'', hb'', hab', by
        have := congrArg projInv heq
        rw [projInv_invol hpos'] at this
        exact this.symm⟩
    obtain ⟨a', b', ha'', hb'', hab', heq⟩ :=
      hinv_seg (projInv p) (projInv q) (hmaps (hpos p hp)) (hmaps (hpos q hq))
    rw [projInv_invol (hpos p hp), projInv_invol (hpos q hq)] at heq
    rw [heq]
    exact ⟨a' • p + b' • q, hM.2.1 hp hq ha''.le hb''.le hab', rfl⟩
  have hne : (interior (projInv '' M)).Nonempty := by
    rw [← hint_eq]
    exact hM.2.2.1.image projInv
  have hstr : ∀ x ∈ projInv '' M, ∀ y ∈ projInv '' M, x ≠ y →
      openSegment ℝ x y ⊆ interior (projInv '' M) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne'
    have hpq : p ≠ q := fun h => hne' (congrArg projInv h)
    rw [← hint_eq]
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have hp2 : 0 < (projInv p).2 := hmaps (hpos p hp)
    have hq2 : 0 < (projInv q).2 := hmaps (hpos q hq)
    obtain ⟨s, t, hs, ht, hst, heq'⟩ := hproj_seg (projInv p) (projInv q) hp2 hq2 a b ha hb hab
    rw [projInv_invol (hpos p hp), projInv_invol (hpos q hq)] at heq'
    have hpos_ab : 0 < (a • projInv p + b • projInv q).2 := by
      show 0 < a * (projInv p).2 + b * (projInv q).2; positivity
    refine ⟨s • p + t • q, hM.2.2.2 p hp q hq hpq ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
    rw [heq', projInv_invol hpos_ab]
  exact ⟨hcomp, hconv, hne, hstr⟩

lemma scale_gt_one_encard_le_two {M : Set (ℝ × ℝ)} (hM : IsStrictlyConvexBody M)
    {lam : ℝ} (hlam : 1 < lam) :
    (frontier M ∩ (fun p => lam • p) '' frontier M).encard ≤ 2 := by
  have hlam_pos : 0 < lam := by linarith
  by_cases h0 : (0 : ℝ × ℝ) ∈ M
  · have hsub : frontier M ∩ (fun p => lam • p) '' frontier M ⊆ {0} := by
      rintro p ⟨hp, q, hq, rfl⟩
      by_contra hne
      have hq_ne : q ≠ 0 := by rintro rfl; simp at hne
      have hp_int : q ∈ interior M := by
        have hq_seg : q ∈ openSegment ℝ (0 : ℝ × ℝ) (lam • q) := by
          refine ⟨1 - lam⁻¹, lam⁻¹, by
            have : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam; linarith,
            inv_pos.mpr hlam_pos, by ring, ?_⟩
          simp [smul_smul, hlam_pos.ne']
        exact hM.2.2.2 0 h0 (lam • q) (frontier_eq_diff_interior_of_compact hM.1 ▸ hp).1
          (by intro h; apply hq_ne; have := congrArg (fun z : ℝ × ℝ => lam⁻¹ • z) h; simp [smul_smul, hlam_pos.ne'] at this; exact this.symm)
          hq_seg
      exact (frontier_eq_diff_interior_of_compact hM.1 ▸ hq).2 hp_int
    exact (Set.encard_le_encard hsub).trans (by simp)
  · -- Separate `0` from the compact convex set `M` by Hahn–Banach
    obtain ⟨f, u, hfu, hfM⟩ :=
      geometric_hahn_banach_point_closed hM.2.1 hM.1.isClosed h0
    have hf_zero : f 0 = 0 := map_zero f
    have hu_pos : 0 < u := by linarith
    have hpos_M : ∀ p ∈ M, 0 < f p := fun p hp => by linarith [hfM p hp]
    let a : ℝ := f (1, 0)
    let b : ℝ := f (0, 1)
    have hf_eq : ∀ p : ℝ × ℝ, f p = a * p.1 + b * p.2 := fun ⟨x, y⟩ => by
      have : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
      calc f (x, y) = f (x • (1, 0) + y • (0, 1)) := by rw [← this]
        _ = a * x + b * y := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp only [a, b]; ring
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by
      rcases hM.2.2.1 with ⟨p₀, hp₀⟩
      have hfp := hpos_M p₀ (interior_subset hp₀)
      rw [hf_eq] at hfp
      by_contra h
      have ha0 : a = 0 := by nlinarith
      have hb0 : b = 0 := by nlinarith
      rw [ha0, hb0] at hfp
      linarith
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun p => (b * p.1 - a * p.2, a * p.1 + b * p.2)
        invFun := fun q => ((b * q.1 + a * q.2) / (a ^ 2 + b ^ 2),
                            (-a * q.1 + b * q.2) / (a ^ 2 + b ^ 2))
        left_inv := fun ⟨x, y⟩ => by ext <;> dsimp only <;> field_simp [hab_pos.ne'] <;> ring
        right_inv := fun ⟨x, y⟩ => by ext <;> dsimp only <;> field_simp [hab_pos.ne'] <;> ring
        map_add' := fun p q => by
          ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
        map_smul' := fun r p => by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul] <;> ring
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let M₁ : Set (ℝ × ℝ) := L '' M
    have hM₁ : IsStrictlyConvexBody M₁ := isStrictlyConvexBody_image_cle hM L
    have hpos_M₁ : ∀ p ∈ M₁, 0 < p.2 := by
      rintro _ ⟨p, hp, rfl⟩
      have hfp := hpos_M p hp
      rw [hf_eq] at hfp
      exact hfp
    have hfrM₁ : frontier M₁ = L '' frontier M := (L.toHomeomorph.image_frontier M).symm
    have hcard_L : (frontier M ∩ (fun p => lam • p) '' frontier M).encard ≤
        (frontier M₁ ∩ (fun p => lam • p) '' frontier M₁).encard := by
      rw [← L.injective.encard_image (frontier M ∩ (fun p => lam • p) '' frontier M)]
      refine Set.encard_le_encard ?_
      rintro _ ⟨p, ⟨hp, q, hq, rfl⟩, rfl⟩
      refine ⟨by rw [hfrM₁]; exact ⟨lam • q, hp, rfl⟩,
        L q, by rw [hfrM₁]; exact ⟨q, hq, rfl⟩, (map_smul L lam q).symm⟩
    refine hcard_L.trans ?_
    let M₂ : Set (ℝ × ℝ) := projInv '' M₁
    have hM₂ : IsStrictlyConvexBody M₂ := projInv_strictConvexBody hM₁ hpos_M₁
    let U : Set (ℝ × ℝ) := {p | 0 < p.2}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_snd
    have hmaps : MapsTo projInv U U := fun p hp => by
      change 0 < 1 / p.2; exact div_pos one_pos hp
    have hopen_img : ∀ W : Set (ℝ × ℝ), IsOpen W → W ⊆ U → IsOpen (projInv '' W) := by
      intro W hW hWU
      have heq : projInv '' W = U ∩ projInv ⁻¹' W := by
        ext q
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨hmaps (hWU hp), by rwa [Set.mem_preimage, projInv_invol (hWU hp)]⟩
        · rintro ⟨hqU, hqW⟩
          exact ⟨projInv q, hqW, projInv_invol hqU⟩
      rw [heq]
      exact projInv_continuousOn.isOpen_inter_preimage hU_open hW
    have hfront_img : ∀ p ∈ frontier M₁, projInv p ∈ frontier M₂ := by
      intro p hp
      rw [frontier_eq_diff_interior_of_compact hM₁.1] at hp
      rw [frontier_eq_diff_interior_of_compact hM₂.1]
      refine ⟨⟨p, hp.1, rfl⟩, fun hint => hp.2 ?_⟩
      have hW_sub : projInv '' interior M₂ ⊆ M₁ := by
        rintro _ ⟨r, hr, rfl⟩
        rcases interior_subset hr with ⟨q, hq, rfl⟩
        rwa [projInv_invol (hpos_M₁ q hq)]
      have hW_open : IsOpen (projInv '' interior M₂) :=
        hopen_img _ isOpen_interior (by
          rintro r hr; rcases interior_subset hr with ⟨q, hq, rfl⟩; exact hmaps (hpos_M₁ q hq))
      have hmem : projInv (projInv p) ∈ interior M₁ :=
        interior_maximal hW_sub hW_open ⟨projInv p, hint, rfl⟩
      rwa [projInv_invol (hpos_M₁ p hp.1)] at hmem
    let g : ℝ → ℝ := fun s => lam * lo M₂ s - hi M₂ s
    have hg_str : StrictConvexOn ℝ (Prod.fst '' M₂) g := by
      have h1 := lo_strictConvexOn hM₂
      have h2 := hi_strictConcaveOn hM₂
      refine ⟨h1.1, fun s₁ hs₁ s₂ hs₂ hne a b ha hb hab => ?_⟩
      have l1 := h1.2 hs₁ hs₂ hne ha hb hab
      have l2 := h2.2 hs₁ hs₂ hne ha hb hab
      dsimp only [g, smul_eq_mul] at l1 l2 ⊢
      nlinarith
    have hzeros := strictConvex_zeros_le_two (Prod.fst '' M₂) g hg_str
    have hcard_proj : (frontier M₁ ∩ (fun p => lam • p) '' frontier M₁).encard ≤
        {s | s ∈ Prod.fst '' M₂ ∧ g s = 0}.encard := by
      refine Set.encard_le_encard_of_injOn (f := fun p => (projInv p).1) ?_ ?_
      · rintro p ⟨hp, q, hq, rfl⟩
        have hq_pos : 0 < q.2 := hpos_M₁ q (frontier_eq_diff_interior_of_compact hM₁.1 ▸ hq).1
        have hfp : projInv (lam • q) ∈ frontier M₂ := hfront_img (lam • q) hp
        have hfq : projInv q ∈ frontier M₂ := hfront_img q hq
        have hrel : projInv (lam • q) = ((projInv q).1, lam⁻¹ * (projInv q).2) := by
          ext <;> simp only [projInv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hlam_pos.ne', hq_pos.ne']
        rw [hrel] at hfp
        have hsM : (projInv q).1 ∈ Prod.fst '' M₂ :=
          ⟨projInv q, (frontier_eq_diff_interior_of_compact hM₂.1 ▸ hfq).1, rfl⟩
        have hc1 := frontier_eq_lo_or_hi hM₂ hfp
        have hc2 : (projInv q).2 = lo M₂ (projInv q).1 ∨ (projInv q).2 = hi M₂ (projInv q).1 :=
          frontier_eq_lo_or_hi hM₂ hfq
        have hw_pos : 0 < (projInv q).2 := by show 0 < 1 / q.2; positivity
        have hlt_w : lam⁻¹ * (projInv q).2 < (projInv q).2 := by
          have : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
          nlinarith
        have hlo_hi : lo M₂ (projInv q).1 ≤ hi M₂ (projInv q).1 :=
          lo_le_of_mem hM₂.1 (hi_mem hM₂.1 hsM)
        have hfst_eq : (projInv (lam • q)).1 = (projInv q).1 := by rw [hrel]
        dsimp only
        rw [hfst_eq]
        refine ⟨hsM, ?_⟩
        dsimp only [g]
        rcases hc1 with a1 | a1 <;> rcases hc2 with b1 | b1
        · linarith
        · have : lam * (lam⁻¹ * (projInv q).2) = (projInv q).2 := by
            field_simp [hlam_pos.ne']
          rw [← a1, ← b1, this, sub_self]
        · linarith
        · linarith
      · rintro p₁ ⟨hp₁, q₁, hq₁, rfl⟩ p₂ ⟨hp₂, q₂, hq₂, rfl⟩ hseq
        dsimp only at hseq
        have hq₁_pos : 0 < q₁.2 := hpos_M₁ q₁ (frontier_eq_diff_interior_of_compact hM₁.1 ▸ hq₁).1
        have hq₂_pos : 0 < q₂.2 := hpos_M₁ q₂ (frontier_eq_diff_interior_of_compact hM₁.1 ▸ hq₂).1
        have hrel₁ : projInv (lam • q₁) = ((projInv q₁).1, lam⁻¹ * (projInv q₁).2) := by
          ext <;> simp only [projInv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hlam_pos.ne', hq₁_pos.ne']
        have hrel₂ : projInv (lam • q₂) = ((projInv q₂).1, lam⁻¹ * (projInv q₂).2) := by
          ext <;> simp only [projInv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hlam_pos.ne', hq₂_pos.ne']
        have hfst₁ : (projInv q₁).1 = (projInv q₂).1 := by rw [hrel₁, hrel₂] at hseq; exact hseq
        have hfp₁ := hfront_img (lam • q₁) hp₁; rw [hrel₁] at hfp₁
        have hfq₁ := hfront_img q₁ hq₁
        have hfp₂ := hfront_img (lam • q₂) hp₂; rw [hrel₂] at hfp₂
        have hfq₂ := hfront_img q₂ hq₂
        have hw₁ : (projInv q₁).2 = hi M₂ (projInv q₁).1 := by
          have hs₁ : (projInv q₁).1 ∈ Prod.fst '' M₂ :=
            ⟨projInv q₁, (frontier_eq_diff_interior_of_compact hM₂.1 ▸ hfq₁).1, rfl⟩
          have hlo_hi₁ : lo M₂ (projInv q₁).1 ≤ hi M₂ (projInv q₁).1 :=
            lo_le_of_mem hM₂.1 (hi_mem hM₂.1 hs₁)
          have hc1 := frontier_eq_lo_or_hi hM₂ hfp₁
          have hc2 : (projInv q₁).2 = lo M₂ (projInv q₁).1 ∨ (projInv q₁).2 = hi M₂ (projInv q₁).1 :=
            frontier_eq_lo_or_hi hM₂ hfq₁
          have hw_pos : 0 < (projInv q₁).2 := by show 0 < 1 / q₁.2; positivity
          have : lam⁻¹ * (projInv q₁).2 < (projInv q₁).2 := by
            have := inv_lt_one_of_one_lt₀ hlam; nlinarith
          rcases hc1 with a1 | a1 <;> rcases hc2 with b1 | b1
          · linarith
          · exact b1
          · linarith
          · linarith
        have hw₂ : (projInv q₂).2 = hi M₂ (projInv q₂).1 := by
          have hs₂ : (projInv q₂).1 ∈ Prod.fst '' M₂ :=
            ⟨projInv q₂, (frontier_eq_diff_interior_of_compact hM₂.1 ▸ hfq₂).1, rfl⟩
          have hlo_hi₂ : lo M₂ (projInv q₂).1 ≤ hi M₂ (projInv q₂).1 :=
            lo_le_of_mem hM₂.1 (hi_mem hM₂.1 hs₂)
          have hc1 := frontier_eq_lo_or_hi hM₂ hfp₂
          have hc2 : (projInv q₂).2 = lo M₂ (projInv q₂).1 ∨ (projInv q₂).2 = hi M₂ (projInv q₂).1 :=
            frontier_eq_lo_or_hi hM₂ hfq₂
          have hw_pos : 0 < (projInv q₂).2 := by show 0 < 1 / q₂.2; positivity
          have : lam⁻¹ * (projInv q₂).2 < (projInv q₂).2 := by
            have := inv_lt_one_of_one_lt₀ hlam; nlinarith
          rcases hc1 with a1 | a1 <;> rcases hc2 with b1 | b1
          · linarith
          · exact b1
          · linarith
          · linarith
        have hq_eq_proj : projInv q₁ = projInv q₂ := Prod.ext hfst₁ (by rw [hw₁, hw₂, hfst₁])
        have hq_eq : q₁ = q₂ := by
          rw [← projInv_invol hq₁_pos, hq_eq_proj, projInv_invol hq₂_pos]
        rw [hq_eq]
    exact hcard_proj.trans hzeros

lemma homothet_encard_le_two {K : Set (ℝ × ℝ)} (hK : IsStrictlyConvexBody K)
    (lam : ℝ) (v : ℝ × ℝ) (hlam : 0 < lam) (hne : (lam, v) ≠ (1, (0 : ℝ × ℝ))) :
    (frontier K ∩ (fun p => lam • p + v) '' frontier K).encard ≤ 2 := by
  by_cases h1 : lam = 1
  · subst h1
    have hv : v ≠ 0 := fun h => hne (by simp [h])
    simpa only [one_smul] using translate_encard_le_two hK hv
  · let O : ℝ × ℝ := (1 - lam)⁻¹ • v
    let M : Set (ℝ × ℝ) := (fun p => p + (-O)) '' K
    have hM : IsStrictlyConvexBody M := isStrictlyConvexBody_image_add hK (-O)
    have hshift : (frontier K ∩ (fun p => lam • p + v) '' frontier K).encard =
        (frontier M ∩ (fun p => lam • p) '' frontier M).encard := by
      let h := Homeomorph.addRight (-O)
      have hinj : Function.Injective (fun p : ℝ × ℝ => p + (-O)) := h.injective
      have hfrM : frontier M = (fun p => p + (-O)) '' frontier K := (h.image_frontier K).symm
      rw [← hinj.encard_image]
      congr 1
      ext r
      constructor
      · rintro ⟨p, ⟨hp, q, hq, rfl⟩, rfl⟩
        refine ⟨by rw [hfrM]; exact ⟨lam • q + v, hp, rfl⟩,
          q + (-O), by rw [hfrM]; exact ⟨q, hq, rfl⟩, ?_⟩
        dsimp only [O]
        have hne1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> field_simp [hne1] <;> ring
      · rintro ⟨hr, s, hs, rfl⟩
        rw [hfrM] at hr hs
        rcases hr with ⟨p, hp, hpr⟩
        rcases hs with ⟨q, hq, rfl⟩
        refine ⟨lam • q + v, ⟨?_, q, hq, rfl⟩, ?_⟩
        · have heq : lam • q + v = p := by
            have hne1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
            have h0 : lam • (q + -O) = p + -O := hpr.symm
            dsimp only [O] at h0
            ext
            · have := congrArg Prod.fst h0
              simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg, smul_eq_mul] at this ⊢
              field_simp [hne1] at this
              exact mul_left_cancel₀ hne1 (by linarith)
            · have := congrArg Prod.snd h0
              simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_eq_mul] at this ⊢
              field_simp [hne1] at this
              exact mul_left_cancel₀ hne1 (by linarith)
          rwa [heq]
        · have hne1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
          dsimp only [O]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> field_simp [hne1] <;> ring
    rw [hshift]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hinv : 1 < lam⁻¹ := one_lt_inv₀ hlam |>.mpr hlt
      let M' : Set (ℝ × ℝ) := (fun p => lam • p) '' M
      have hM' : IsStrictlyConvexBody M' := isStrictlyConvexBody_image_smul hM hlam.ne'
      have heq_set : frontier M ∩ (fun p => lam • p) '' frontier M =
          frontier M' ∩ (fun p => lam⁻¹ • p) '' frontier M' := by
        let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
          { toFun := fun p => lam • p
            invFun := fun p => lam⁻¹ • p
            left_inv := fun p => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
            right_inv := fun p => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
            map_add' := fun p q => smul_add lam p q
            map_smul' := fun r p => by rw [smul_comm]; rfl
            continuous_toFun := continuous_const_smul lam
            continuous_invFun := continuous_const_smul lam⁻¹ }
        have hfr : frontier M' = (fun p => lam • p) '' frontier M :=
          (L.toHomeomorph.image_frontier M).symm
        have himg_inv : (fun p => lam⁻¹ • p) '' frontier M' = frontier M := by
          rw [hfr]
          ext p
          constructor
          · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
            dsimp only
            have : lam⁻¹ • lam • q = q := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
            rwa [this]
          · intro hp
            refine ⟨lam • p, ⟨p, hp, rfl⟩, ?_⟩
            dsimp only
            rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
        rw [himg_inv, hfr, Set.inter_comm]
      rw [heq_set]
      exact scale_gt_one_encard_le_two hM' hinv
    · exact scale_gt_one_encard_le_two hM hgt

/-! ### Part 4: Converse for compact convex bodies -/

lemma strictlyConvex_of_translate_le_two {K : Set (ℝ × ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hle : ∀ (lam : ℝ) (v : ℝ × ℝ), 0 < lam → (lam, v) ≠ (1, (0 : ℝ × ℝ)) →
      (frontier K ∩ (fun p => lam • p + v) '' frontier K).encard ≤ 2) :
    IsStrictlyConvexBody K := by
  refine ⟨hcomp, hconv, hint, ?_⟩
  intro x hx y hy hxy z hz
  by_contra hnot
  obtain ⟨f, hfu⟩ :=
    geometric_hahn_banach_open_point hconv.interior isOpen_interior hnot
  let u : ℝ := f z
  have hfK : ∀ p ∈ K, f p ≤ u := by
    intro p hp
    have hcl : p ∈ closure (interior K) := by
      have := hconv.closure_interior_eq_closure_of_nonempty_interior hint
      rw [this]
      exact subset_closure hp
    exact closure_minimal (fun q hq => (hfu q hq).le)
      (isClosed_le f.continuous continuous_const) hcl
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have hfx_le : f x ≤ u := hfK x hx
  have hfy_le : f y ≤ u := hfK y hy
  have hfab : a * f x + b * f y = f (a • x + b • y) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hab_u : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
  have hfx : f x = u := by nlinarith
  have hfy : f y = u := by nlinarith
  have hseg_fr : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • x + t • y ∈ frontier K := by
    intro t ht0 ht1
    rw [frontier_eq_diff_interior_of_compact hcomp]
    refine ⟨hconv hx hy (by linarith) ht0 (by ring), fun hi => ?_⟩
    have hlt := hfu _ hi
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfx, hfy] at hlt
    linarith
  let v : ℝ × ℝ := (1 / 2 : ℝ) • (y - x)
  have hv_ne : v ≠ 0 := by
    intro h
    apply hxy
    have h1 := congrArg (fun p : ℝ × ℝ => (2 : ℝ) • p) h
    simp [v, smul_smul, sub_eq_zero] at h1
    exact h1.symm
  have hbound := hle 1 v one_pos (by simp [hv_ne])
  let g : ℕ → ℝ × ℝ := fun n => (1 - (1 / 2 + 1 / ((n : ℝ) + 3))) • x +
      (1 / 2 + 1 / ((n : ℝ) + 3)) • y
  have hg_mem : ∀ n : ℕ, g n ∈ frontier K ∩ (fun p => (1 : ℝ) • p + v) '' frontier K := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have ht_lt : 1 / ((n : ℝ) + 3) < 1 / 2 := by
      rw [one_div_lt_one_div hn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have ht_pos : 0 < 1 / ((n : ℝ) + 3) := by positivity
    refine ⟨hseg_fr (1 / 2 + 1 / ((n : ℝ) + 3)) (by linarith) (by linarith),
      (1 - 1 / ((n : ℝ) + 3)) • x + (1 / ((n : ℝ) + 3)) • y,
      hseg_fr (1 / ((n : ℝ) + 3)) ht_pos.le (by linarith), ?_⟩
    simp only [one_smul, g, v]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
  have hg_inj : Function.Injective g := by
    intro m n hmn
    have hx_eq := congrArg Prod.fst hmn
    have hy_eq := congrArg Prod.snd hmn
    have hcoeff : 1 / ((m : ℝ) + 3) = 1 / ((n : ℝ) + 3) := by
      by_cases h1 : y.1 - x.1 = 0
      · have h2 : y.2 - x.2 ≠ 0 := fun h => hxy (Prod.ext (by linarith) (by linarith))
        dsimp only [g] at hy_eq
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hy_eq
        have hsub : (1 / ((m : ℝ) + 3) - 1 / ((n : ℝ) + 3)) * (y.2 - x.2) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right h2)
      · dsimp only [g] at hx_eq
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hx_eq
        have hsub : (1 / ((m : ℝ) + 3) - 1 / ((n : ℝ) + 3)) * (y.1 - x.1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right h1)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have : (m : ℝ) + 3 = (n : ℝ) + 3 := by
      field_simp [hm_pos.ne', hn_pos.ne'] at hcoeff; linarith
    exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
  have hinf : (frontier K ∩ (fun p => (1 : ℝ) • p + v) '' frontier K).Infinite :=
    Set.infinite_of_injective_forall_mem hg_inj hg_mem
  rw [hinf.encard_eq] at hbound
  exact absurd hbound (by norm_num)

/-! ### Part 5: Counterexample for negative dilation (`λ = -1`) -/

noncomputable def cubicF (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2 ^ 2 + (1 / 10 : ℝ) * (p.1 ^ 3 - 3 * p.1 * p.2 ^ 2)

lemma cubicF_strict_chord {p q : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 2) (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 2) (hne : p ≠ q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    cubicF (a • p + b • q) < a * cubicF p + b * cubicF q := by
  let d : ℝ × ℝ := q - p
  have hd_pos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    by_contra h
    have h1 : d.1 = 0 := by nlinarith
    have h2 : d.2 = 0 := by nlinarith
    dsimp only [d] at h1 h2
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    exact hne (Prod.ext (by linarith) (by linarith))
  let s : ℝ := (1 + b) / 3
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  let m : ℝ × ℝ := (1 - s) • p + s • q
  have hm_norm : m.1 ^ 2 + m.2 ^ 2 ≤ 2 := by
    have : (1 - s) * (p.1 ^ 2 + p.2 ^ 2) + s * (q.1 ^ 2 + q.2 ^ 2) - (m.1 ^ 2 + m.2 ^ 2) =
        s * (1 - s) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
      dsimp only [m]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1), sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have hcs : (m.1 * (d.1 ^ 2 - d.2 ^ 2) - 2 * m.2 * d.1 * d.2) ^ 2 ≤
      2 * (d.1 ^ 2 + d.2 ^ 2) ^ 2 := by
    have hident : (m.1 ^ 2 + m.2 ^ 2) * (d.1 ^ 2 + d.2 ^ 2) ^ 2 -
        (m.1 * (d.1 ^ 2 - d.2 ^ 2) - 2 * m.2 * d.1 * d.2) ^ 2 =
        (m.2 * (d.1 ^ 2 - d.2 ^ 2) + 2 * m.1 * d.1 * d.2) ^ 2 := by ring
    nlinarith [sq_nonneg (m.2 * (d.1 ^ 2 - d.2 ^ 2) + 2 * m.1 * d.1 * d.2),
      sq_nonneg (d.1 ^ 2 + d.2 ^ 2)]
  have hA_pos : 0 < (d.1 ^ 2 + d.2 ^ 2) +
      (3 / 10 : ℝ) * (m.1 * (d.1 ^ 2 - d.2 ^ 2) - 2 * m.2 * d.1 * d.2) := by
    nlinarith
  have hdiff : a * cubicF p + b * cubicF q - cubicF (a • p + b • q) =
      a * b * ((d.1 ^ 2 + d.2 ^ 2) +
        (3 / 10 : ℝ) * (m.1 * (d.1 ^ 2 - d.2 ^ 2) - 2 * m.2 * d.1 * d.2)) := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    dsimp only [cubicF, d, m, s]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  nlinarith [mul_pos ha hb]

lemma cubicDisk_isStrictlyConvexBody : IsStrictlyConvexBody cubicDisk := by
  have hcont_norm : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have hcont_cubic : Continuous cubicF := by unfold cubicF; fun_prop
  have hclosed : IsClosed cubicDisk :=
    (isClosed_le hcont_norm continuous_const).inter
      (isClosed_le hcont_cubic continuous_const)
  have hcomp : IsCompact cubicDisk := by
    refine (isCompact_closedBall (0 : ℝ × ℝ) 2).of_isClosed_subset hclosed ?_
    rintro ⟨x, y⟩ ⟨h1, _⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    exact max_le (by rw [abs_le]; constructor <;> nlinarith)
      (by rw [abs_le]; constructor <;> nlinarith)
  have hconv : Convex ℝ cubicDisk := by
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using ⟨hq1, hq2⟩
    rcases hb.eq_or_lt with rfl | hb'
    · rw [add_zero] at hab; subst hab; simpa using ⟨hp1, hp2⟩
    by_cases hpq : p = q
    · subst hpq; simpa [← add_smul, hab] using ⟨hp1, hp2⟩
    refine ⟨?_, ?_⟩
    · have : (a • p + b • q).1 ^ 2 + (a • p + b • q).2 ^ 2 =
          a * (p.1 ^ 2 + p.2 ^ 2) + b * (q.1 ^ 2 + q.2 ^ 2) -
            a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      nlinarith [mul_pos ha' hb', sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    · have hlt := cubicF_strict_chord hp1 hq1 hpq ha' hb' hab
      have hf1 : cubicF p ≤ 1 := hp2
      have hf2 : cubicF q ≤ 1 := hq2
      change cubicF (a • p + b • q) ≤ 1
      nlinarith
  have hopen_sub : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2 ∧ cubicF p < 1} ⊆ interior cubicDisk :=
    interior_maximal (fun _ ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩)
      ((isOpen_lt hcont_norm continuous_const).inter
        (isOpen_lt hcont_cubic continuous_const))
  have hint : (interior cubicDisk).Nonempty :=
    ⟨(0, 0), hopen_sub ⟨by norm_num, by simp [cubicF]⟩⟩
  have hstr : ∀ p ∈ cubicDisk, ∀ q ∈ cubicDisk, p ≠ q → openSegment ℝ p q ⊆ interior cubicDisk := by
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ hpq _ ⟨a, b, ha, hb, hab, rfl⟩
    apply hopen_sub
    refine ⟨?_, ?_⟩
    · have hd : 0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
        by_contra h
        exact hpq (Prod.ext (by nlinarith) (by nlinarith))
      have : (a • p + b • q).1 ^ 2 + (a • p + b • q).2 ^ 2 =
          a * (p.1 ^ 2 + p.2 ^ 2) + b * (q.1 ^ 2 + q.2 ^ 2) -
            a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      nlinarith [mul_pos ha hb]
    · have hlt := cubicF_strict_chord hp1 hq1 hpq ha hb hab
      have hf1 : cubicF p ≤ 1 := hp2
      have hf2 : cubicF q ≤ 1 := hq2
      nlinarith
  exact ⟨hcomp, hconv, hint, hstr⟩

lemma mem_frontier_cubicDisk_of_eq_one {p : ℝ × ℝ}
    (hr : p.1 ^ 2 + p.2 ^ 2 = 1) (hc : p.1 ^ 3 - 3 * p.1 * p.2 ^ 2 = 0) :
    p ∈ frontier cubicDisk := by
  rw [frontier_eq_diff_interior_of_compact cubicDisk_isStrictlyConvexBody.1]
  refine ⟨⟨by linarith, by rw [show p.1 ^ 2 + p.2 ^ 2 + (1 / 10 : ℝ) * (p.1 ^ 3 - 3 * p.1 * p.2 ^ 2) = 1 by linarith]⟩, ?_⟩
  intro hi
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hi
  let t : ℝ := 1 + r / 2
  have htp : t • p ∈ cubicDisk := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    have habs1 : |p.1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have habs2 : |p.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    simp only [Real.dist_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, t]
    have h1 : |(1 + r / 2) * p.1 - p.1| = (r / 2) * |p.1| := by
      rw [show (1 + r / 2) * p.1 - p.1 = (r / 2) * p.1 by ring, abs_mul, abs_of_pos (half_pos hr_pos)]
    have h2 : |(1 + r / 2) * p.2 - p.2| = (r / 2) * |p.2| := by
      rw [show (1 + r / 2) * p.2 - p.2 = (r / 2) * p.2 by ring, abs_mul, abs_of_pos (half_pos hr_pos)]
    rw [h1, h2]
    exact max_lt (by nlinarith) (by nlinarith)
  have hval : (t • p).1 ^ 2 + (t • p).2 ^ 2 +
      (1 / 10 : ℝ) * ((t • p).1 ^ 3 - 3 * (t • p).1 * (t • p).2 ^ 2) = t ^ 2 := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination t ^ 2 * hr + (1 / 10 : ℝ) * t ^ 3 * hc
  have hle1 : t ^ 2 ≤ 1 := hval ▸ htp.2
  have hgt1 : 1 < t := by dsimp only [t]; linarith
  nlinarith

lemma cubicDisk_neg_ge_six :
    6 ≤ (frontier cubicDisk ∩ (fun p => (-1 : ℝ) • p) '' frontier cubicDisk).encard := by
  let s3 : ℝ := Real.sqrt 3 / 2
  have hs3_sq : s3 ^ 2 = 3 / 4 := by
    dsimp only [s3]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hs3_pos : 0 < s3 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  let pts : Finset (ℝ × ℝ) :=
    {(0, 1), (0, -1), (s3, 1 / 2), (s3, -1 / 2), (-s3, 1 / 2), (-s3, -1 / 2)}
  have hcard : pts.card = 6 := by
    have h1 : s3 ≠ 0 := hs3_pos.ne'
    have h2 : (0 : ℝ) ≠ s3 := hs3_pos.ne
    have h3 : s3 ≠ -s3 := by linarith
    simp only [pts]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [Prod.ext_iff, h1, h2, h3] <;> norm_num
  have hsub : (pts : Set (ℝ × ℝ)) ⊆
      frontier cubicDisk ∩ (fun p => (-1 : ℝ) • p) '' frontier cubicDisk := by
    intro p hp
    simp only [pts, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    have hcheck : p.1 ^ 2 + p.2 ^ 2 = 1 ∧ p.1 ^ 3 - 3 * p.1 * p.2 ^ 2 = 0 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by nlinarith [hs3_sq], by nlinarith [hs3_sq]⟩
    have hfr := mem_frontier_cubicDisk_of_eq_one hcheck.1 hcheck.2
    have hfr_neg := mem_frontier_cubicDisk_of_eq_one
      (p := (-1 : ℝ) • p)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith [hcheck.1])
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith [hcheck.2])
    exact ⟨hfr, (-1 : ℝ) • p, hfr_neg, by simp⟩
  calc (6 : ℕ∞) = (pts.card : ℕ∞) := by simp [hcard]
    _ = (pts : Set (ℝ × ℝ)).encard := (Set.encard_coe_eq_coe_finsetCard pts).symm
    _ ≤ _ := Set.encard_le_encard hsub

end OMA.P_mo_86597_c2

theorem OMA.solution : type_of% @OMA.S_mo_86597_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun K hK lam v hlam hne =>
      OMA.P_mo_86597_c2.homothet_encard_le_two hK lam v hlam hne
  · intro K hcomp hconv hint
    exact ⟨fun hK lam v hlam hne =>
        OMA.P_mo_86597_c2.homothet_encard_le_two hK lam v hlam hne,
      OMA.P_mo_86597_c2.strictlyConvex_of_translate_le_two hcomp hconv hint⟩
  · exact ⟨OMA.P_mo_86597_c2.cubicDisk_isStrictlyConvexBody,
      OMA.P_mo_86597_c2.cubicDisk_neg_ge_six⟩
  · exact OMA.P_mo_86597_c2.strictConvex_zeros_le_two
