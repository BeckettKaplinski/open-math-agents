import OMAStatements.S_mo_368605_c2
open MeasureTheory ProbabilityTheory Finset OMA.S_mo_368605_c2
noncomputable section
namespace Band

private lemma weights (r : ℕ) (c : ℝ) :
    (∑ d ∈ range (r+1), (if d = 0 then (1 : ℝ) else 2) * c) =
      (1 + 2 * (r : ℝ)) * c := by
  rw [sum_range_succ']
  simp
  ring

private lemma upper {n r : ℕ} {A : ℕ × ℕ → ℝ} {z B : ℝ}
    (ht : Top n r A z) (ha : ∀ j, 0 ≤ A j) (hb : 0 ≤ B)
    (h : ∀ j ∈ range n ×ˢ range (r+1), A j ≤ B) :
    z ≤ (1 + 2 * (r : ℝ)) * B := by
  obtain ⟨x,hx,he⟩ := ht.2
  rw [← he, energy, ← weights]
  apply sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (by split <;> norm_num)
  have h1 : (∑ i ∈ range (n-d), (x i)^2) ≤ 1 :=
    hx ▸ (show (∑ i ∈ range (n-d), (x i)^2) ≤ ∑ i ∈ range n, (x i)^2 from
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n d)) (by intros; positivity))
  have h2 : (∑ i ∈ range (n-d), (x (i+d))^2) ≤ 1 := by
    rw [← hx, ← sum_image (g := fun i => i+d) (f := fun i => (x i)^2) (by exact (add_left_injective d).injOn)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      simp only [mem_range] at *
      omega
    · intros; positivity
  calc
    _ ≤ ∑ i ∈ range (n-d), B / 2 * ((x i)^2 + (x (i+d))^2) := by
      apply sum_le_sum
      intro i hi
      have hi' := h (i,d) (mem_product.mpr ⟨range_mono (Nat.sub_le n d) hi, hd⟩)
      nlinarith [mul_nonneg (ha (i,d)) (sq_nonneg (x i - x (i+d))),
        mul_nonneg (sub_nonneg.mpr hi') (add_nonneg (sq_nonneg (x i)) (sq_nonneg (x (i+d))))]
    _ ≤ B := by
      rw [← mul_sum, sum_add_distrib]
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hb]

private def block (k r u : ℕ) := Ico u (u+k) ×ˢ range (r+1)

private lemma lower {n r k u : ℕ} {A : ℕ × ℕ → ℝ} {z a : ℝ}
    (ht : Top n r A z) (ha : ∀ j, 0 ≤ A j) (hk : 0 < k)
    (hu : u+k+r ≤ n) (h : ∀ j ∈ block k r u, a ≤ A j) :
    (1 + 2 * (r : ℝ)) * a * k / (k + (r : ℝ)) ≤ z := by
  let s := Ico u (u+k+r)
  let x : ℕ → ℝ := fun i => if i ∈ s then 1 else 0
  have hx : (∑ i ∈ range n, (x i)^2) = k + (r : ℝ) := by
    have hf : (range n).filter (· ∈ s) = s := by
      ext i
      simp only [mem_filter, mem_range, s, mem_Ico]
      omega
    simp only [x, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), sum_boole, hf]
    unfold s
    rw [Nat.card_Ico, show u+k+r-u = k+r by omega, Nat.cast_add]
  apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + r)).2
  rw [← hx]
  refine le_trans ?_ (ht.1 x)
  rw [mul_assoc, mul_comm a, ← weights, energy]
  apply sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (by split <;> norm_num)
  have hd' := mem_range.mp hd
  have xp : ∀ i, 0 ≤ x i := by intro i; unfold x; split <;> norm_num
  calc
    _ = ∑ _i ∈ Ico u (u+k), a := by simp
    _ ≤ ∑ i ∈ Ico u (u+k), A (i,d) * x i * x (i+d) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_Ico.mp hi
      have h1 : i ∈ s := mem_Ico.mpr (by omega)
      have h2 : i+d ∈ s := mem_Ico.mpr (by omega)
      simpa [x,h1,h2] using h (i,d) (mem_product.mpr ⟨hi,hd⟩)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        have := mem_Ico.mp hi
        exact mem_range.mpr (by omega)
      · exact fun i _ _ => mul_nonneg (mul_nonneg (ha _) (xp i)) (xp _)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ × ℕ → Ω → ℝ}

private def good (X : ℕ × ℕ → Ω → ℝ) (a : ℝ) (S : Finset (ℕ × ℕ)) :=
  ⋂ j ∈ S, {ω | a ≤ X j ω}

private def miss (X : ℕ × ℕ → Ω → ℝ) (a : ℝ) (k r m : ℕ) :=
  ⋂ l ∈ range m, (good X a (block k r (l*(k+r))))ᶜ

private lemma failure (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X μ)
    (a p : ℝ) (hp : 0 ≤ p) (_hp' : p ≤ 1)
    (hl : ∀ j, p ≤ μ.real {ω | a ≤ X j ω}) (k r m : ℕ) :
    μ.real (miss X a k r m) ≤ (1 - p ^ (k*(r+1))) ^ m := by
  let B := fun l => block k r (l*(k+r))
  let G := good X a
  let F := miss X a k r
  have gm : ∀ S, MeasurableSet (G S) := by
    intro S
    exact MeasurableSet.biInter S.countable_toSet
      fun j _ => measurableSet_le measurable_const (hm j)
  have fm : ∀ l, MeasurableSet (F l) := by
    intro l
    exact MeasurableSet.biInter (range l).countable_toSet fun i _ => (gm _).compl
  have gp (S : Finset (ℕ × ℕ)) :
      μ.real (G S) = ∏ j ∈ S, μ.real {ω | a ≤ X j ω} := by
    unfold G good
    simp only [measureReal_def]
    rw [hi.meas_biInter (s := fun j => {ω | a ≤ X j ω})
      (S := S) (fun j _ => ⟨Set.Ici a, measurableSet_Ici, rfl⟩), ENNReal.toReal_prod]
  have fact (l : ℕ) (S : Finset (ℕ × ℕ)) (hs : ∀ j ∈ S, l*(k+r) ≤ j.1) :
      μ.real (F l ∩ G S) = (∏ i ∈ range l, (1 - μ.real (G (B i)))) * μ.real (G S) := by
    induction l generalizing S with
    | zero => simp [F, miss]
    | succ l ih =>
      have hsub (j) (hj : j ∈ B l) : l*(k+r) ≤ j.1 ∧ j.1 < (l+1)*(k+r) := by
        have hj' := mem_Ico.mp (mem_product.mp hj).1
        rw [Nat.succ_mul]
        omega
      have dis : Disjoint S (B l) := disjoint_left.mpr fun j hj hj' =>
        (not_lt_of_ge (hs j hj)) (hsub j hj').2
      have hu : G (S ∪ B l) = G S ∩ G (B l) := by
        ext ω
        simp [G, good, or_imp, forall_and]
      have step : F (l+1) ∩ G S = (F l ∩ G S) \ (F l ∩ G (S ∪ B l)) := by
        rw [hu]
        have fs : F (l+1) = (G (B l))ᶜ ∩ F l := by
          simp [F, miss, G, B, range_add_one]
        rw [fs]
        exact Set.ext fun ω => by simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      have hS : ∀ j ∈ S, l*(k+r) ≤ j.1 :=
        fun j hj => le_trans (Nat.mul_le_mul_right _ (Nat.le_succ l)) (hs j hj)
      have hU : ∀ j ∈ S ∪ B l, l*(k+r) ≤ j.1 := by
        intro j hj
        exact (mem_union.mp hj).elim (hS j) (fun h => (hsub j h).1)
      have hmul : μ.real (G (S ∪ B l)) = μ.real (G S) * μ.real (G (B l)) := by
        rw [gp, gp, gp, prod_union dis]
      have sub : F l ∩ G (S ∪ B l) ⊆ F l ∩ G S := by rw [hu]; exact fun _ h => ⟨h.1,h.2.1⟩
      rw [step, measureReal_sdiff sub ((fm _).inter (gm _)), ih S hS,
        ih _ hU, hmul, prod_range_succ]
      ring
  have e := fact m ∅ (by simp)
  have ge : G ∅ = Set.univ := by simp [G, good]
  rw [ge, Set.inter_univ, probReal_univ, mul_one] at e
  change μ.real (F m) ≤ _
  rw [e, ← card_range m, ← prod_const, card_range]
  apply prod_le_prod
  · intro i _
    exact sub_nonneg.mpr measureReal_le_one
  · intro i _
    apply sub_le_sub_left
    rw [gp]
    have hc : (B i).card = k*(r+1) := by simp [B,block]
    rw [← hc, ← prod_const]
    exact prod_le_prod (fun _ _ => hp) (fun j _ => hl j)

private lemma centered {f Z : Ω → ℝ} {L U R : ℝ}
    (hf : Integrable f μ) (hz : Integrable Z μ) (hn : 0 ≤ᵐ[μ] Z)
    (he : (∫ ω, Z ω ∂μ) ≤ R)
    (h : ∀ᵐ ω ∂μ, L - Z ω ≤ f ω ∧ f ω ≤ U + Z ω) :
    L - R ≤ μ[f] ∧ μ[f] ≤ U + R ∧
    ∀ t : ℝ, U - L < t →
      μ.real {ω | t ≤ |f ω - μ[f]|} ≤ 2*R / (t - (U - L)) := by
  have h1 := integral_mono_ae ((integrable_const L).sub hz) hf (h.mono fun _ hx => hx.1)
  have h2 := integral_mono_ae hf ((integrable_const U).add hz) (h.mono fun _ hx => hx.2)
  simp only [Pi.sub_apply, Pi.add_apply, integral_sub (integrable_const L) hz,
    integral_add (integrable_const U) hz, integral_const, probReal_univ, one_smul] at h1 h2
  have hR : 0 ≤ R := (integral_nonneg_of_ae hn).trans he
  refine ⟨by linarith, by linarith, ?_⟩
  intro t ht
  have sub : {ω | t ≤ |f ω - μ[f]|} ≤ᵐ[μ] {ω | t - (U-L) ≤ Z ω + R} := by
    filter_upwards [h] with ω hw
    change t ≤ |f ω - μ[f]| → t - (U-L) ≤ Z ω + R
    rw [le_abs]
    rintro (hp|hp) <;> linarith [hw.1,hw.2]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)) ?_
  apply (le_div_iff₀' (sub_pos.mpr ht)).2
  have hm := mul_meas_ge_le_integral_of_nonneg
    (f := fun ω => Z ω + R) (hn.mono fun _ hw => add_nonneg hw hR)
    (hz.add (integrable_const R)) (t - (U-L))
  rw [integral_add hz (integrable_const R), integral_const, probReal_univ, one_smul] at hm
  exact hm.trans (by linarith)

private lemma nonneg {n r : ℕ} {A : ℕ × ℕ → ℝ} {z : ℝ}
    (hn : 0 < n) (ht : Top n r A z) (ha : ∀ j, 0 ≤ A j) : 0 ≤ z := by
  have h := ht.1 (fun _ => 1)
  have h0 : 0 ≤ energy n r A (fun _ => 1) := by
    apply sum_nonneg
    intro d _
    apply mul_nonneg (by split <;> norm_num)
    exact sum_nonneg fun i _ => by simpa using ha (i,d)
  have hz := h0.trans h
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hz
  exact nonneg_of_mul_nonneg_left hz (by positivity)

end Band
open Band

theorem OMA.solution : type_of% @OMA.S_mo_368605_c2.main := by
  classical
  intro Ω _ μ _ n r hn _hr X lam hm h2 hp hi hme ht k m hk hfit a b p ha hab
    hp0 hp1 hl D L q R
  have hpos : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ X j ω :=
    ae_all_iff.mpr fun j => (hp j).mono fun _ hj => hj.le
  have hnz : ∀ᵐ ω ∂μ, 0 ≤ lam ω := by
    filter_upwards [ht,hpos] with ω h h'
    exact Band.nonneg hn h h'
  let E := {ω | lam ω < L}
  have hE : MeasurableSet E := measurableSet_lt hme measurable_const
  have hlow : μ.real E ≤ q := by
    have sub : E ≤ᵐ[μ] miss X a k r m := by
      filter_upwards [ht,hpos] with ω h h' hω
      refine Set.mem_iInter₂.mpr fun l hmem hg => ?_
      have hlen := Nat.mul_le_mul_right (k+r) (mem_range.mp hmem : l+1 ≤ m)
      rw [Nat.succ_mul] at hlen
      exact (not_le.mpr (show lam ω < L from hω))
        (lower (u := l*(k+r)) (k := k) h h' hk (by omega) (Set.mem_iInter₂.mp hg))
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)).trans
      (failure hm hi a p hp0 hp1 hl k r m)
  let S := range n ×ˢ range (r+1)
  let Y := fun j ω => max (X j ω - b) 0
  let T := fun ω => ∑ j ∈ S, Y j ω
  have hY (j) : Integrable (Y j) μ :=
    (((h2 j).integrable (by norm_num)).sub (integrable_const b)).pos_part
  have hT : Integrable T μ := integrable_finsetSum S fun j _ => hY j
  have hT0 (ω) : 0 ≤ T ω := sum_nonneg fun _ _ => le_max_right _ _
  have hD : 0 ≤ D := by unfold D; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hb := ha.trans hab
  have hup : ∀ᵐ ω ∂μ, lam ω ≤ D * (b + T ω) := by
    filter_upwards [ht,hpos] with ω h h'
    apply upper h h' (add_nonneg hb (hT0 ω))
    intro j hj
    have hle : X j ω - b ≤ T ω :=
      (le_max_left _ _).trans (single_le_sum (f := fun i => Y i ω)
        (fun _ _ => le_max_right _ _) hj)
    linarith
  have il : Integrable lam μ := by
    apply (((integrable_const b).add hT).const_mul D).mono' hme.aestronglyMeasurable
    filter_upwards [hup,hnz] with ω hw hw'
    rw [Real.norm_eq_abs, abs_of_nonneg hw']
    exact hw
  let I := E.indicator (fun _ => L)
  let Z := fun ω => I ω + D * T ω
  have iI : Integrable I μ := (integrable_const L).indicator hE
  have iZ : Integrable Z μ := iI.add (hT.const_mul D)
  have i0 (ω) : 0 ≤ I ω := Set.indicator_nonneg (fun _ _ => hL) _
  have z0 : 0 ≤ᵐ[μ] Z := Filter.Eventually.of_forall fun ω =>
    add_nonneg (i0 ω) (mul_nonneg hD (hT0 ω))
  have ez : (∫ ω, Z ω ∂μ) ≤ R := by
    unfold Z I T
    rw [integral_add iI (hT.const_mul D), integral_indicator_const L hE,
      smul_eq_mul, mul_comm _ L, integral_const_mul,
      integral_finsetSum S (fun j _ => hY j)]
    exact add_le_add (mul_le_mul_of_nonneg_left hlow hL) le_rfl
  refine ⟨il, hlow, centered il iZ z0 ez ?_⟩
  filter_upwards [hup,hnz] with ω hu hn'
  have hd := mul_nonneg hD (hT0 ω)
  unfold Z
  constructor
  · by_cases he : ω ∈ E
    · rw [show I ω = L from Set.indicator_of_mem he _]
      linarith
    · have he' : L ≤ lam ω := le_of_not_gt he
      linarith [i0 ω]
  · linarith [i0 ω]

