import OMAReductions.R_arxiv_2509_12902_R1

/-! Local finiteness of bounded-invariant double cosets in discrete SL(2, R) surface groups. -/

-- Credit: @Qwert-ly

open OMA.S_arxiv_2509_12902

private lemma entry_mul (g h : SLTwo) (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j :=
  Fin.sum_univ_two (fun k => g i k * h k j)

private noncomputable def stretch (u : ℝ) : SLTwo :=
  ⟨!![Real.exp u, 0; 0, Real.exp (-u)], by
    rw [Matrix.det_fin_two_of, zero_mul, sub_zero, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]⟩

private lemma stretch_mem {Γ : Subgroup SLTwo} {H : Subgroup ↥Γ} {L : ℝ}
    (hH : IsGeodesicStabilizer Γ H L) (j : ℤ) :
    ∃ h : Γ, h ∈ H ∧ h.val = stretch ((j : ℝ) * L / 2) := by
  let u := (j : ℝ) * L / 2
  have hd : IsDiagonal (stretch u) := ⟨rfl, rfl⟩
  have he : |stretch u 0 0| = Real.exp u := abs_of_pos (Real.exp_pos u)
  have hm := ((hH.2.2 (stretch u)).mpr ⟨hd, j, he⟩).1
  exact ⟨⟨stretch u, hm⟩, (hH.2.1 _).mpr hd, rfl⟩

-- The extra positive summand keeps the logarithm defined even when y vanishes.
private lemma balance_pair {L X x y : ℝ} (hL : 0 < L) (hX : 1 ≤ X) (hxy : |x * y| ≤ X) :
    ∃ m : ℤ, |Real.exp ((m : ℝ) * L) * x| ≤ Real.exp L * (X + 1) ∧
      |Real.exp (-((m : ℝ) * L)) * y| ≤ Real.exp L * (X + 1) := by
  let r := |y| + (|x| + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hy : |y| ≤ r := le_add_of_nonneg_right (by positivity)
  have hx : r * |x| ≤ X + 1 := by
    unfold r
    rw [add_mul, mul_comm |y|, ← abs_mul]
    exact add_le_add hxy ((inv_mul_le_one₀ (by positivity : 0 < |x| + 1)).mpr
      (le_add_of_nonneg_right zero_le_one))
  let m := ⌈Real.log r / L⌉
  have lo : Real.log r ≤ (m : ℝ) * L := (div_le_iff₀ hL).mp (Int.le_ceil _)
  have hi : (m : ℝ) * L ≤ Real.log r + L := by
    have h := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one (Real.log r / L)).le hL.le
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h
    exact h
  refine ⟨m, ?_, ?_⟩
  · have hu := Real.exp_le_exp.mpr hi
    rw [Real.exp_add, Real.exp_log hr, mul_comm r (Real.exp L)] at hu
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp L * r * |x| := mul_le_mul_of_nonneg_right hu (abs_nonneg x)
      _ = Real.exp L * (r * |x|) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (Real.exp_pos L).le
  · have hl := Real.exp_le_exp.mpr lo
    rw [Real.exp_log hr] at hl
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
    exact ((inv_mul_le_one₀ (Real.exp_pos _)).mpr (hy.trans hl)).trans
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hL.le) (by linarith only [hX]))

-- Left and right shifts m + n and m - n scale the two opposite pairs independently.
private lemma stretch_bounds (g : SLTwo) (u v p q M : ℝ)
    (hp : u + v = p) (hq : u - v = q)
    (ha : |Real.exp p * g 0 0| ≤ M) (hd : |Real.exp (-p) * g 1 1| ≤ M)
    (hb : |Real.exp q * g 0 1| ≤ M) (hc : |Real.exp (-q) * g 1 0| ≤ M) :
    ∀ i j : Fin 2, |(stretch u * g * stretch v) i j| ≤ M := by
  have e00 (s : ℝ) : stretch s 0 0 = Real.exp s := rfl
  have e01 (s : ℝ) : stretch s 0 1 = 0 := rfl
  have e10 (s : ℝ) : stretch s 1 0 = 0 := rfl
  have e11 (s : ℝ) : stretch s 1 1 = Real.exp (-s) := rfl
  have scale (s t z : ℝ) : Real.exp s * z * Real.exp t = Real.exp (s + t) * z := by
    rw [Real.exp_add]
    ring
  simp only [Fin.forall_fin_two, entry_mul, e00, e01, e10, e11, zero_mul, mul_zero,
    zero_add, add_zero, scale]
  rw [hp, show u + -v = q by linarith only [hq], show -u + v = -q by linarith only [hq],
    show -u + -v = -p by linarith only [hp]]
  exact ⟨⟨ha, hb⟩, hc, hd⟩

private lemma bounded_rep {Γ : Subgroup SLTwo} {H : Subgroup ↥Γ} {L X : ℝ}
    (hH : IsGeodesicStabilizer Γ H L) (hX : 1 ≤ X) (g : Γ) (hg : arcInvariant g.val < X) :
    ∃ f : Γ, (∀ i j : Fin 2, |f.val i j| ≤ Real.exp L * (X + 1)) ∧
      DoubleCoset.mk H H f = DoubleCoset.mk H H g := by
  have det : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 :=
    (Matrix.det_fin_two g.val.val).symm.trans g.val.prop
  unfold arcInvariant at hg
  obtain ⟨low, high⟩ := abs_lt.mp hg
  have ad : |g.val 0 0 * g.val 1 1| ≤ X := by
    rw [abs_le]
    constructor <;> linarith only [low, high, det, hX]
  have bc : |g.val 0 1 * g.val 1 0| ≤ X := by
    rw [abs_le]
    constructor <;> linarith only [low, high, det, hX]
  obtain ⟨m, ha, hd⟩ := balance_pair hH.1 hX ad
  obtain ⟨n, hb, hc⟩ := balance_pair hH.1 hX bc
  obtain ⟨h, hh, eh⟩ := stretch_mem hH (m + n)
  obtain ⟨k, hk, ek⟩ := stretch_mem hH (m - n)
  refine ⟨h * g * k, ?_, ((DoubleCoset.eq H H g _).mpr ⟨h, hh, k, hk, rfl⟩).symm⟩
  change ∀ i j : Fin 2, |(h.val * g.val * k.val) i j| ≤ Real.exp L * (X + 1)
  rw [eh, ek, Int.cast_add, Int.cast_sub]
  exact stretch_bounds g.val _ _ ((m : ℝ) * L) ((n : ℝ) * L) _ (by ring) (by ring) ha hd hb hc

private lemma near_identity (g f : SLTwo) {M δ : ℝ} (hM : 0 < M)
    (hg : ∀ i j : Fin 2, |g i j| ≤ M)
    (close : ∀ i j : Fin 2, |f i j - g i j| < δ / 2 / M) :
    ∀ i j : Fin 2, |(g⁻¹ * f) i j - (1 : SLTwo) i j| < δ := by
  have hinv : ∀ i j : Fin 2, |(g⁻¹) i j| ≤ M := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp only [Fin.forall_fin_two]
    exact ⟨⟨hg 1 1, (abs_neg (g 0 1)).le.trans (hg 0 1)⟩,
      (abs_neg (g 1 0)).le.trans (hg 1 0), hg 0 0⟩
  intro i j
  have term (k : Fin 2) : |(g⁻¹) i k * (f k j - g k j)| < δ / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hinv i k) (abs_nonneg _)).trans_lt
      ((lt_div_iff₀' hM).mp (close k j))
  rw [← inv_mul_cancel g, entry_mul, entry_mul, add_sub_add_comm, ← mul_sub, ← mul_sub]
  exact ((abs_add_le _ _).trans_lt (add_lt_add (term 0) (term 1))).trans_eq (add_halves δ)

private lemma finite_box {Γ : Subgroup SLTwo} (hΓ : IsSurfaceGroup Γ) (M : ℝ) (hM : 0 < M) :
    {g : Γ | ∀ i j : Fin 2, |g.val i j| ≤ M}.Finite := by
  obtain ⟨δ, hδ, isolated⟩ := hΓ.2.1
  let η := δ / 2 / M
  have hη : 0 < η := by unfold η; positivity
  let B := {g : Γ | ∀ i j : Fin 2, |g.val i j| ≤ M}
  let cell : ↥B → Fin 2 → Fin 2 → Set.Icc ⌊-M / η⌋ ⌊M / η⌋ := fun g i j =>
    ⟨⌊g.val.val i j / η⌋, by
      obtain ⟨lo, hi⟩ := abs_le.mp (g.property i j)
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right lo hη.le),
        Int.floor_mono (div_le_div_of_nonneg_right hi hη.le)⟩⟩
  change Finite ↥B
  refine Finite.of_injective cell ?_
  intro g f he
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply isolated
  change ∀ i j : Fin 2, |(g.val.val⁻¹ * f.val.val) i j - (1 : SLTwo) i j| < δ
  refine near_identity g.val.val f.val.val hM g.property ?_
  intro i j
  have h : ⌊f.val.val i j / η⌋ = ⌊g.val.val i j / η⌋ :=
    congrArg Subtype.val (congrFun (congrFun he.symm i) j)
  have hlt := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hη, div_lt_one₀ hη] at hlt
  exact hlt

theorem OMA.solution : OMA.R_arxiv_2509_12902_R1.H1 := by
  intro Γ H L hΓ hH X hX
  have hM : 0 < Real.exp L * (X + 1) := mul_pos (Real.exp_pos _) (by linarith)
  have hf := (finite_box hΓ _ hM).image (DoubleCoset.mk H H)
  change Set.Finite {q : DoubleCoset.Quotient (H : Set ↥Γ) (H : Set ↥Γ) |
    ∃ g ∈ DoubleCoset.quotToDoubleCoset H H q, arcInvariant g.val < X}
  apply hf.subset
  rintro q ⟨g, hq, hg⟩
  obtain ⟨f, hb, he⟩ := bounded_rep hH hX g hg
  exact ⟨f, hb, he.trans ((DoubleCoset.mem_quotToDoubleCoset_iff q g).mp hq)⟩
