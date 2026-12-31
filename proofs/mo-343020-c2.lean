import OMAStatements.S_mo_343020_c2

open OMA.S_mo_343020_c2 Filter Topology

/-! ### Part 1: parent affine `C¹` claim -/

private lemma part1 (a b : ℝ) (ha : 0 ≤ a) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ ∀ x, f (f x) = a * x + b := by
  refine ⟨fun x => Real.sqrt a * x + b / (Real.sqrt a + 1), ?_, ?_⟩
  · exact (contDiff_const.mul contDiff_id).add contDiff_const
  · intro x
    have hden : Real.sqrt a + 1 ≠ 0 := by linarith [Real.sqrt_nonneg a]
    have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
    field_simp [hden]
    have h2 : Real.sqrt a ^ 2 = a := by rw [pow_two, hsq]
    have h3 : Real.sqrt a ^ 3 = Real.sqrt a * a := by rw [pow_succ, h2]; ring
    ring_nf; rw [h3, h2]; ring

/-! ### Part 9: fixed-point derivative necessary condition -/

private lemma part9 (g f : ℝ → ℝ) (hfg : ∀ x, f (f x) = g x) (hf : Differentiable ℝ f)
    (p : ℝ) (hp : f p = p) : 0 ≤ deriv g p := by
  have hg_eq : g = f ∘ f := funext fun x => (hfg x).symm
  rw [hg_eq, deriv_comp p (hf (f p)) (hf p), hp]
  exact mul_self_nonneg _

/-! ### Part 7: no strictly decreasing continuous square root -/

private lemma strictMono_or_strictAnti_of_continuous_injective {f : ℝ → ℝ}
    (hc : Continuous f) (hi : Function.Injective f) : StrictMono f ∨ StrictAnti f := by
  by_cases h01 : f 0 < f 1
  · left
    intro a b hab
    by_contra hge
    push Not at hge
    have hne : f b ≠ f a := fun h => hab.ne (hi h.symm)
    have hlt : f b < f a := lt_of_le_of_ne hge hne
    -- Consider g(t) = f((1-t)*0 + t*a) - f((1-t)*1 + t*b) on [0, 1]
    let φ : ℝ → ℝ := fun t => f ((1 - t) * 0 + t * a) - f ((1 - t) * 1 + t * b)
    have hφc : Continuous φ := by
      exact (hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))
    have hφ0 : φ 0 < 0 := by simp [φ]; linarith
    have hφ1 : 0 < φ 1 := by simp [φ]; linarith
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      hφc.continuousOn ⟨hφ0.le, hφ1.le⟩
    have heq : (1 - t) * 0 + t * a = (1 - t) * 1 + t * b := hi (sub_eq_zero.mp hφt)
    have : 0 < (1 - t) * 1 + t * (b - a) := by
      rcases ht with ⟨ht0, ht1⟩
      by_cases h1 : t = 1
      · subst h1; linarith
      · have hpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 h1)
        nlinarith
    linarith
  · right
    have h10 : f 1 < f 0 := lt_of_le_of_ne (not_lt.mp h01) (fun h => by linarith [hi h])
    intro a b hab
    by_contra hle
    push Not at hle
    have hne : f a ≠ f b := fun h => hab.ne (hi h)
    have hlt : f a < f b := lt_of_le_of_ne hle hne
    let φ : ℝ → ℝ := fun t => f ((1 - t) * 0 + t * a) - f ((1 - t) * 1 + t * b)
    have hφc : Continuous φ := by
      exact (hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))
    have hφ0 : 0 < φ 0 := by simp [φ]; linarith
    have hφ1 : φ 1 < 0 := by simp [φ]; linarith
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      hφc.continuousOn ⟨hφ1.le, hφ0.le⟩
    have heq : (1 - t) * 0 + t * a = (1 - t) * 1 + t * b := hi (sub_eq_zero.mp hφt)
    have : 0 < (1 - t) * 1 + t * (b - a) := by
      rcases ht with ⟨ht0, ht1⟩
      by_cases h1 : t = 1
      · subst h1; linarith
      · have hpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 h1)
        nlinarith
    linarith

private lemma part7 (g : ℝ → ℝ) (_hg : Continuous g) (hanti : StrictAnti g) :
    ¬ ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, f (f x) = g x := by
  rintro ⟨f, hfc, hfg⟩
  have hfi : Function.Injective f := fun x y h =>
    hanti.injective (by rw [← hfg x, ← hfg y, h])
  have hmono : StrictMono (fun x => f (f x)) := by
    rcases strictMono_or_strictAnti_of_continuous_injective hfc hfi with hm | ha
    · exact hm.comp hm
    · exact ha.comp ha
  have h1 : f (f 0) < f (f 1) := hmono (by norm_num : (0 : ℝ) < 1)
  have h2 : g 1 < g 0 := hanti (by norm_num : (0 : ℝ) < 1)
  rw [hfg 0, hfg 1] at h1
  linarith

/-! ### Part 2: complete characterization for nonconstant real affine maps -/

private lemma affine_neg_one_sqrt : ∃ h : ℝ → ℝ, ∀ x, h (h x) = -x := by
  let φ : ℝ → ℝ := fun t =>
    let k : ℕ := Nat.ceil t - 1
    if k % 2 = 0 then t + 1 else t - 1
  have hφ_pos : ∀ t : ℝ, 0 < t → 0 < φ t := by
    intro t ht
    have hceil_pos : 1 ≤ Nat.ceil t := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
    dsimp only [φ]
    split_ifs with he
    · linarith
    · have hk1 : 1 ≤ Nat.ceil t - 1 := by omega
      have hceil_gt : (Nat.ceil t - 1 : ℝ) < t := by
        have := Nat.lt_ceil.mp (show Nat.ceil t - 1 < Nat.ceil t by omega)
        exact_mod_cast this
      have : (1 : ℝ) ≤ (Nat.ceil t - 1 : ℝ) := by exact_mod_cast hk1
      linarith
  have hφ_inv : ∀ t : ℝ, 0 < t → φ (φ t) = t := by
    intro t ht
    have hceil_pos : 1 ≤ Nat.ceil t := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
    have hceil_add : Nat.ceil (t + 1) = Nat.ceil t + 1 := by
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Nat.ceil_add_natCast ht.le]
    have hceil_sub : 1 ≤ Nat.ceil t - 1 → Nat.ceil (t - 1) = Nat.ceil t - 1 := by
      intro hk1
      have hge1 : 1 ≤ t := by
        have hlt : (Nat.ceil t - 1 : ℝ) < t := by
          exact_mod_cast Nat.lt_ceil.mp (show Nat.ceil t - 1 < Nat.ceil t by omega)
        have : (1 : ℝ) ≤ (Nat.ceil t - 1 : ℝ) := by exact_mod_cast hk1
        linarith
      have := Nat.ceil_add_natCast (show 0 ≤ t - 1 by linarith) 1
      simp only [Nat.cast_one, sub_add_cancel] at this
      omega
    dsimp only [φ]
    split_ifs with h1 h2 h3
    · rw [hceil_add] at h2; omega
    · ring
    · ring
    · rw [hceil_sub (by omega)] at h3; omega
  let S : Set ℝ := {t : ℝ | 0 < t ∧ (Nat.ceil t - 1) % 2 = 0}
  refine ⟨fun x =>
    if x = 0 then 0
    else if 0 < x then
      if (Nat.ceil x - 1) % 2 = 0 then φ x else -(φ x)
    else
      if (Nat.ceil (-x) - 1) % 2 = 0 then -(φ (-x)) else φ (-x), ?_⟩
  have hφ_flip : ∀ t : ℝ, 0 < t →
      (Nat.ceil (φ t) - 1) % 2 ≠ (Nat.ceil t - 1) % 2 := by
    intro t ht
    have hceil_pos : 1 ≤ Nat.ceil t := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
    dsimp only [φ]
    split_ifs with he
    · have hca : Nat.ceil (t + 1) = Nat.ceil t + 1 := by
        rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Nat.ceil_add_natCast ht.le]
      rw [hca]; omega
    · have hk1 : 1 ≤ Nat.ceil t - 1 := by omega
      have hge1 : 1 ≤ t := by
        have hlt : (Nat.ceil t - 1 : ℝ) < t := by
          exact_mod_cast Nat.lt_ceil.mp (show Nat.ceil t - 1 < Nat.ceil t by omega)
        have : (1 : ℝ) ≤ (Nat.ceil t - 1 : ℝ) := by exact_mod_cast hk1
        linarith
      have hcs := Nat.ceil_add_natCast (show 0 ≤ t - 1 by linarith) 1
      simp only [Nat.cast_one, sub_add_cancel] at hcs
      omega
  intro x
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hxp : 0 < x
    · have hp := hφ_pos x hxp
      have hi := hφ_inv x hxp
      have hf := hφ_flip x hxp
      by_cases he : (Nat.ceil x - 1) % 2 = 0
      · have he' : (Nat.ceil (φ x) - 1) % 2 ≠ 0 := by omega
        simp [hx0, hxp, he, hp, hp.ne', he', hi]
      · have he' : (Nat.ceil (φ x) - 1) % 2 = 0 := by omega
        simp [hx0, hxp, he, hp.ne', not_lt.mpr hp.le, he', hi]
    · have hxn : 0 < -x := by linarith [lt_of_le_of_ne (not_lt.mp hxp) hx0]
      have hp := hφ_pos (-x) hxn
      have hi := hφ_inv (-x) hxn
      have hf := hφ_flip (-x) hxn
      by_cases he : (Nat.ceil (-x) - 1) % 2 = 0
      · have he' : (Nat.ceil (φ (-x)) - 1) % 2 ≠ 0 := by omega
        simp [hx0, hxp, he, hp.ne', not_lt.mpr hp.le, he', hi]
      · have he' : (Nat.ceil (φ (-x)) - 1) % 2 = 0 := by omega
        simp [hx0, hxp, he, hp, hp.ne', he', hi]

private lemma affine_neg_ne_one_sqrt (a : ℝ) (ha : a < 0) (ha1 : a ≠ -1) :
    ∃ h : ℝ → ℝ, ∀ x, h (h x) = a * x := by
  -- Use r = max (-a) (-a)⁻¹ > 1 so log r > 0; split ℝ \ {0} via n = ⌊log |x| / log (-a)⌋
  let r : ℝ := -a
  have hr_pos : 0 < r := by linarith
  have hr_ne1 : r ≠ 1 := by intro h; apply ha1; linarith
  have hlog_ne : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr_pos hr_ne1
  let logR : ℝ → ℝ := fun x => Real.log |x| / Real.log r
  -- Map t ↦ (if idx t even then r * t? No: split idx into (2k, 2k+1)!)
  -- For any t ≠ 0, send:
  --   t > 0, idx t even  ↦ -t      (wait: that gives t ↦ -t ↦ t, no)
  -- Instead pair the two half-lines by fixing sign!
  --   t > 0:  send (s = idx t even) ↦ a * t? No, use s = logR t ∈ [n, n+1)!
  --   Decompose x = (sgn, n, u) where u = logR x - n ∈ [0, 1).
  --   Action of g(x) = a * x: (sgn, n, u) ↦ (-sgn, n + 1, u)!
  --   Square root h:
  --     u ∈ [0, 1/2): (sgn, n, u) ↦ (sgn, n, u + 1/2)
  --     u ∈ [1/2, 1): (sgn, n, u) ↦ (-sgn, n + 1, u - 1/2)
  --   Check h²:
  --     u < 1/2: (sgn, n, u) ↦ (sgn, n, u + 1/2) ↦ (-sgn, n + 1, u) = g(x) !!
  --     u ≥ 1/2: (sgn, n, u) ↦ (-sgn, n + 1, u - 1/2) ↦ (-sgn, n + 1, u) = g(x) !!
  --   OH MY GOD THAT IS 3 LINES:
  --     if frac (logR x) < 1/2 then √r * x  else  a / √r * x  -- WAIT: logR(√r * x) = logR x + 1/2!
  let sr : ℝ := Real.sqrt r
  have hsr_pos : 0 < sr := Real.sqrt_pos.mpr hr_pos
  have hsr_sq : sr * sr = r := Real.mul_self_sqrt hr_pos.le
  have hlog_sr : Real.log sr = Real.log r / 2 := by
    rw [Real.log_sqrt hr_pos.le]
  let h : ℝ → ℝ := fun x =>
    if x = 0 then 0
    else if Int.fract (logR x) < (1 : ℝ) / 2 then sr * x
    else (-sr) * x
  refine ⟨h, fun x => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp [h]
  · have hlog_mul : ∀ c : ℝ, |c| = sr → logR (c * x) = logR x + (1 : ℝ) / 2 := by
      intro c hc
      dsimp only [logR]
      rw [abs_mul, hc, Real.log_mul hsr_pos.ne' (abs_ne_zero.mpr hx0), hlog_sr]
      field_simp [hlog_ne]; ring
    have hfr_pos : 0 ≤ Int.fract (logR x) := Int.fract_nonneg _
    have hfr_lt1 : Int.fract (logR x) < 1 := Int.fract_lt_one _
    by_cases hhalf : Int.fract (logR x) < (1 : ℝ) / 2
    · have h1 : h x = sr * x := by simp only [h, if_neg hx0, if_pos hhalf]
      have hne1 : sr * x ≠ 0 := mul_ne_zero hsr_pos.ne' hx0
      have hfr1 : Int.fract (logR (sr * x)) = Int.fract (logR x) + 1 / 2 := by
        rw [hlog_mul sr (abs_of_pos hsr_pos), Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, Int.floor (logR x), ?_⟩
        rw [Int.fract]; ring
      have hnhalf : ¬ Int.fract (logR (sr * x)) < (1 : ℝ) / 2 := by linarith
      rw [h1]
      have h2 : h (sr * x) = (-sr) * (sr * x) := by
        simp only [h, if_neg hne1, if_neg hnhalf]
      rw [h2]; linear_combination -x * hsr_sq
    · have h1 : h x = (-sr) * x := by simp only [h, if_neg hx0, if_neg hhalf]
      have hne1 : (-sr) * x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hsr_pos.ne') hx0
      have hfr1 : Int.fract (logR ((-sr) * x)) = Int.fract (logR x) - 1 / 2 := by
        rw [hlog_mul (-sr) (by rw [abs_neg, abs_of_pos hsr_pos])]
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, Int.floor (logR x) + 1, ?_⟩
        rw [Int.fract]; push_cast; ring
      have hhalf1 : Int.fract (logR ((-sr) * x)) < (1 : ℝ) / 2 := by linarith
      rw [h1]
      have h2 : h ((-sr) * x) = sr * ((-sr) * x) := by
        simp only [h, if_neg hne1, if_pos hhalf1]
      rw [h2]; linear_combination -x * hsr_sq

private lemma part2 (a b : ℝ) (ha : a ≠ 0) :
    ((∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, f (f x) = a * x + b) ↔ 0 < a) ∧
    ((∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ ∀ x, f (f x) = a * x + b) ↔ 0 < a) ∧
    (∃ f : ℝ → ℝ, ∀ x, f (f x) = a * x + b) := by
  have h0_imp_c0 : (∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, f (f x) = a * x + b) → 0 < a := by
    intro h
    by_contra hle
    have hlt : a < 0 := lt_of_le_of_ne (not_lt.mp hle) ha
    exact part7 (fun x => a * x + b) (by fun_prop) (fun x y hxy => by nlinarith) h
  have hc1_to_c0 : (∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ ∀ x, f (f x) = a * x + b) →
      ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, f (f x) = a * x + b :=
    fun ⟨f, hf, hfg⟩ => ⟨f, hf.continuous, hfg⟩
  refine ⟨⟨h0_imp_c0, fun hpos => hc1_to_c0 (part1 a b hpos.le)⟩,
          ⟨fun h => h0_imp_c0 (hc1_to_c0 h), fun hpos => part1 a b hpos.le⟩, ?_⟩
  by_cases hpos : 0 < a
  · obtain ⟨f, _, hfg⟩ := part1 a b hpos.le
    exact ⟨f, hfg⟩
  · have hlt : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
    have hlin : ∃ h : ℝ → ℝ, ∀ x, h (h x) = a * x := by
      by_cases ha1 : a = -1
      · subst ha1; simpa using affine_neg_one_sqrt
      · exact affine_neg_ne_one_sqrt a hlt ha1
    obtain ⟨h, hh⟩ := hlin
    let p : ℝ := b / (1 - a)
    have h1a : 1 - a ≠ 0 := by linarith
    refine ⟨fun x => h (x - p) + p, fun x => ?_⟩
    simp only [add_sub_cancel_right, hh]
    dsimp only [p]; field_simp [h1a]; ring

/-! ### Parts 3, 4, 5, 6: discrete orbit criteria -/

private lemma fpf_imp_even_card {β : Type} [Fintype β] (h : HasFpfInvolution β) :
    Even (Fintype.card β) := by
  classical
  have aux : ∀ n : ℕ, ∀ (γ : Type) [Fintype γ], Fintype.card γ = n →
      HasFpfInvolution γ → Even n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro γ _ hcard ⟨τ, hinv, hne⟩
      by_cases h0 : n = 0
      · subst h0; exact Even.zero
      · have hne_g : Nonempty γ := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨b⟩ := hne_g
        let S : Finset γ := (Finset.univ.erase b).erase (τ b)
        have hmem_b : τ b ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hne b, Finset.mem_univ _⟩
        have hScard : Fintype.card {x : γ // x ∈ S} = n - 2 := by
          rw [Fintype.card_coe]
          simp only [S, Finset.card_erase_of_mem hmem_b, Finset.card_erase_of_mem (Finset.mem_univ b),
                     Finset.card_univ, hcard]; omega
        have hSinv : HasFpfInvolution {x : γ // x ∈ S} := by
          have hmem : ∀ x ∈ S, τ x ∈ S := by
            intro x hx
            have hx1 : x ≠ τ b := (Finset.mem_erase.mp hx).1
            have hx2 : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            refine Finset.mem_erase.mpr ⟨fun h => hx2 (by rw [← hinv x, h, hinv]),
              Finset.mem_erase.mpr ⟨fun h => hx1 (by rw [← hinv x, h]), Finset.mem_univ _⟩⟩
          exact ⟨fun x => ⟨τ x.1, hmem x.1 x.2⟩,
                 fun x => Subtype.ext (hinv x.1),
                 fun x h => hne x.1 (congrArg Subtype.val h)⟩
        have hge2 : 2 ≤ n := by
          have : 2 ≤ Fintype.card γ :=
            Fintype.one_lt_card_iff.mpr ⟨b, τ b, (hne b).symm⟩
          omega
        have hev := ih (n - 2) (by omega) {x : γ // x ∈ S} hScard hSinv
        obtain ⟨m, hm⟩ := hev
        exact ⟨m + 1, by omega⟩
  exact aux (Fintype.card β) β rfl h

private lemma even_card_imp_fpf {β : Type} [Fintype β] (hev : Even (Fintype.card β)) :
    HasFpfInvolution β := by
  obtain ⟨m, hm⟩ := hev
  have hcard : Fintype.card β = Fintype.card (Fin (2 * m)) := by
    rw [Fintype.card_fin, hm, two_mul]
  let e : β ≃ Fin (2 * m) := Fintype.equivOfCardEq hcard
  let sw : Fin (2 * m) → Fin (2 * m) := fun i =>
    if hi : i.val % 2 = 0 then ⟨i.val + 1, by have := i.isLt; omega⟩
    else ⟨i.val - 1, by have := i.isLt; omega⟩
  refine ⟨fun b => e.symm (sw (e b)), fun b => ?_, fun b h => ?_⟩
  · simp only [Equiv.apply_symm_apply]
    suffices sw (sw (e b)) = e b by rw [this, Equiv.symm_apply_apply]
    apply Fin.ext
    set v := (e b).val
    have hvlt := (e b).isLt
    by_cases h1 : v % 2 = 0
    · have hsw1 : sw (e b) = ⟨v + 1, by omega⟩ := dif_pos h1
      have h2 : ¬ ((v + 1) % 2 = 0) := by omega
      rw [hsw1]; dsimp only [sw]; rw [dif_neg h2]; dsimp only; omega
    · have hsw1 : sw (e b) = ⟨v - 1, by omega⟩ := dif_neg h1
      have h2 : (v - 1) % 2 = 0 := by omega
      rw [hsw1]; dsimp only [sw]; rw [dif_pos h2]; dsimp only; omega
  · have hsw : sw (e b) = e b := by
      have := congrArg e h; simpa using this
    have hv := congrArg Fin.val hsw
    set v := (e b).val
    by_cases h1 : v % 2 = 0
    · rw [show sw (e b) = ⟨v + 1, by have := (e b).isLt; omega⟩ from dif_pos h1] at hv
      dsimp only at hv; omega
    · rw [show sw (e b) = ⟨v - 1, by have := (e b).isLt; omega⟩ from dif_neg h1] at hv
      dsimp only at hv; omega

private lemma fpf_selector {β : Type} (h : HasFpfInvolution β) :
    ∃ (τ : β → β) (sel : β → Prop),
      (∀ b, τ (τ b) = b) ∧ (∀ b, τ b ≠ b) ∧ (∀ b, sel (τ b) ↔ ¬ sel b) := by
  obtain ⟨τ, hinv, hne⟩ := h
  let s : Setoid β :=
    { r := fun x y => x = y ∨ x = τ y
      iseqv :=
        { refl := fun x => Or.inl rfl
          symm := fun hx => hx.elim (fun h => Or.inl h.symm)
            (fun h => Or.inr (by rw [h, hinv]))
          trans := fun {x y z} hxy hyz => by
            rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (hinv z) } }
  let sel : β → Prop := fun b => Quotient.out (Quotient.mk s b) = b
  refine ⟨τ, sel, hinv, hne, fun b => ?_⟩
  have hmk : Quotient.mk s (τ b) = Quotient.mk s b := Quotient.sound (Or.inr rfl)
  have hout : Quotient.out (Quotient.mk s b) = b ∨ Quotient.out (Quotient.mk s b) = τ b :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s b))
  constructor
  · intro h1 h2
    dsimp only [sel] at h1 h2
    rw [hmk] at h1
    exact hne b (h1.symm.trans h2)
  · intro hnb
    dsimp only [sel] at hnb ⊢
    rw [hmk]
    exact hout.resolve_left hnb

private lemma f_comm_iter {α : Type} {f g : α → α} (hfg : ∀ x, f (f x) = g x) :
    ∀ n x, f (g^[n] x) = g^[n] (f x)
  | 0, _ => rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : f (g (g^[n] x)) = g (f (g^[n] x)) := by
      rw [← hfg (g^[n] x), ← hfg (f (g^[n] x))]
    rw [h1, f_comm_iter hfg n x]

private lemma minPeriod_mod_eq {α : Type} {g : α → α} {k : ℕ} {x : α}
    (hx : IsMinPeriod g k x) : ∀ a b : ℕ, g^[a] x = g^[b] x → a % k = b % k := by
  have hred : ∀ n : ℕ, g^[n] x = g^[n % k] x := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n k]
    rw [Function.iterate_add_apply]
    have hmul : ∀ q : ℕ, g^[k * q] x = x := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hx.2.1, ih]
    rw [show g^[k * (n / k)] (g^[n % k] x) = g^[n % k] (g^[k * (n / k)] x) by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply], hmul]
  intro a b hab
  rw [hred a, hred b] at hab
  set ra := a % k
  set rb := b % k
  have hra : ra < k := Nat.mod_lt a hx.1
  have hrb : rb < k := Nat.mod_lt b hx.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : g^[k - ra] (g^[ra] x) = g^[k - ra] (g^[rb] x) := congrArg (g^[k - ra]) hab
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hra.le, hx.2.1] at this
    rw [show k - ra + rb = (rb - ra) + k by omega, Function.iterate_add_apply, hx.2.1] at this
    exact hx.2.2 (rb - ra) (by omega) (by omega) this.symm
  · have : g^[k - rb] (g^[rb] x) = g^[k - rb] (g^[ra] x) := congrArg (g^[k - rb]) hab.symm
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hrb.le, hx.2.1] at this
    rw [show k - rb + ra = (ra - rb) + k by omega, Function.iterate_add_apply, hx.2.1] at this
    exact hx.2.2 (ra - rb) (by omega) (by omega) this.symm

private lemma minPeriod_iter {α : Type} {g : α → α} {k : ℕ} {x : α}
    (hx : IsMinPeriod g k x) (n : ℕ) : IsMinPeriod g k (g^[n] x) := by
  refine ⟨hx.1, ?_, ?_⟩
  · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hx.2.1]
  · intro m hm hmk heq
    rw [← Function.iterate_add_apply] at heq
    have := minPeriod_mod_eq hx (m + n) n heq
    have hmod : (m % k + n % k) % k = n % k := by rwa [Nat.add_mod] at this
    have hm1 := Nat.mod_lt m hx.1
    have hn1 := Nat.mod_lt n hx.1
    by_cases hsum : m % k + n % k < k
    · rw [Nat.mod_eq_of_lt hsum] at hmod
      have hm0 : m % k = 0 := by omega
      have hmk' : m % k = m := Nat.mod_eq_of_lt hmk
      omega
    · have hsub : (m % k + n % k) % k = m % k + n % k - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hmod; omega

private lemma f_pres_minPeriod {α : Type} {f g : α → α} (hfg : ∀ x, f (f x) = g x)
    {k : ℕ} {x : α} (hx : IsMinPeriod g k x) : IsMinPeriod g k (f x) := by
  refine ⟨hx.1, by rw [← f_comm_iter hfg k x, hx.2.1], ?_⟩
  intro m hm hmk heq
  have h1 : g^[m] (g x) = g x := by
    have := congrArg f heq
    rw [f_comm_iter hfg m (f x), hfg x] at this
    exact this
  have h2 : g^[k - 1] (g^[m] (g x)) = g^[k - 1] (g x) := congrArg (g^[k - 1]) h1
  have h2' : g^[k - 1 + m + 1] x = g^[k] x := by
    calc g^[k - 1 + m + 1] x = g^[k - 1 + m] (g x) := Function.iterate_succ_apply g (k - 1 + m) x
      _ = g^[k - 1] (g^[m] (g x)) := Function.iterate_add_apply g (k - 1) m (g x)
      _ = g^[k - 1] (g x) := h2
      _ = g^[(k - 1).succ] x := (Function.iterate_succ_apply g (k - 1) x).symm
      _ = g^[k] x := by congr 1; omega
  rw [show k - 1 + m + 1 = m + k by omega, Function.iterate_add_apply, hx.2.1] at h2'
  exact hx.2.2 m hm hmk h2'

private lemma part3 (α : Type) (g : α → α) (h : ∃ f : α → α, ∀ x, f (f x) = g x)
    (k : ℕ) (_hk : 0 < k) (hev : Even k) : HasFpfInvolution (CycleOrbits g k) := by
  obtain ⟨f, hfg⟩ := h
  let S := Setoid.comap (Subtype.val : {x : α // IsMinPeriod g k x} → α) (orbitSetoid g)
  let step : {x : α // IsMinPeriod g k x} → CycleOrbits g k :=
    fun x => Quotient.mk S ⟨f x.1, f_pres_minPeriod hfg x.2⟩
  let τ : CycleOrbits g k → CycleOrbits g k :=
    Quotient.lift step fun x y ⟨m, n, hxy⟩ =>
      Quotient.sound ⟨m, n, by
        rw [← f_comm_iter hfg m x.1, ← f_comm_iter hfg n y.1, hxy]⟩
  refine ⟨τ, ?_, ?_⟩
  · intro q
    refine Quotient.inductionOn q fun x => ?_
    exact Quotient.sound ⟨0, 1, hfg x.1⟩
  · intro q hq
    refine Quotient.inductionOn q (fun x hx => ?_) hq
    obtain ⟨m, n, hmn⟩ := Quotient.exact hx
    -- hmn : g^[m] (f x) = g^[n] x
    have h1 : g^[m + 1] x.1 = g^[n] (f x.1) := by
      have := congrArg f hmn
      rw [f_comm_iter hfg m (f x.1), f_comm_iter hfg n x.1, hfg x.1] at this
      simpa [Function.iterate_succ_apply] using this
    have h2 : g^[2 * m + 1] x.1 = g^[2 * n] x.1 := by
      calc g^[2 * m + 1] x.1 = g^[m] (g^[m + 1] x.1) := by
            rw [← Function.iterate_add_apply]; congr 1; omega
        _ = g^[m] (g^[n] (f x.1)) := by rw [h1]
        _ = g^[n] (g^[m] (f x.1)) := by
            rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
        _ = g^[n] (g^[n] x.1) := by rw [hmn]
        _ = g^[2 * n] x.1 := by rw [← Function.iterate_add_apply]; congr 1; omega
    have hmod := minPeriod_mod_eq x.2 (2 * m + 1) (2 * n) h2
    obtain ⟨t, ht⟩ := hev
    have h2dvd : 2 ∣ k := ⟨t, by omega⟩
    have := congrArg (· % 2) hmod
    rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mod_mod_of_dvd _ h2dvd] at this
    omega

private lemma iter_injective {α : Type} {g : α → α} (hg : Function.Injective g) (n : ℕ) :
    Function.Injective (g^[n]) := hg.iterate n

private lemma sameOrbit_minPeriod_iff {α : Type} {g : α → α} {k : ℕ} {x y : α}
    (hx : IsMinPeriod g k x) (hy : IsMinPeriod g k y) :
    SameOrbit g x y ↔ ∃ r : Fin k, g^[r.val] x = y := by
  constructor
  · rintro ⟨m, n, hmn⟩
    have hkn : g^[k * n] y = y := by
      induction n with
      | zero => simp
      | succ n ih =>
        have : ∀ q, g^[k * q] y = y := fun q => by
          induction q with
          | zero => simp
          | succ q ihq => rw [Nat.mul_succ, Function.iterate_add_apply, hy.2.1, ihq]
        exact this (n + 1)
    have h1 : g^[m + (k * n - n)] x = y := by
      have hle : n ≤ k * n := Nat.le_mul_of_pos_left n hx.1
      calc g^[m + (k * n - n)] x = g^[k * n - n] (g^[m] x) := by
            rw [Nat.add_comm, Function.iterate_add_apply]
        _ = g^[k * n - n] (g^[n] y) := by rw [hmn]
        _ = g^[k * n] y := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        _ = y := hkn
    refine ⟨⟨(m + (k * n - n)) % k, Nat.mod_lt _ hx.1⟩, ?_⟩
    have hred : g^[m + (k * n - n)] x = g^[(m + (k * n - n)) % k] x := by
      conv_lhs => rw [← Nat.div_add_mod (m + (k * n - n)) k]
      rw [Function.iterate_add_apply]
      have hmul : ∀ q, g^[k * q] x = x := fun q => by
        induction q with
        | zero => simp
        | succ q ihq => rw [Nat.mul_succ, Function.iterate_add_apply, hx.2.1, ihq]
      rw [show g^[k * ((m + (k * n - n)) / k)] (g^[(m + (k * n - n)) % k] x) =
            g^[(m + (k * n - n)) % k] (g^[k * ((m + (k * n - n)) / k)] x) by
            rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply], hmul]
    rw [← hred, h1]
  · rintro ⟨r, hr⟩; exact ⟨r.val, 0, hr⟩

private lemma zStep_exists {α : Type} {g : α → α} (_hg : Function.Injective g)
    {x : α} (hx : IsZChain g x) (m : ℤ) : ∃ y : α,
    if 0 ≤ m then y = g^[m.toNat] x else g^[(-m).toNat] y = x := by
  by_cases hm : 0 ≤ m
  · exact ⟨g^[m.toNat] x, by simp [hm]⟩
  · obtain ⟨y, hy⟩ := hx.2 (-m).toNat
    exact ⟨y, by simp [hm, hy]⟩

private noncomputable def zStep {α : Type} {g : α → α} (hg : Function.Injective g)
    {x : α} (hx : IsZChain g x) (m : ℤ) : α :=
  Classical.choose (zStep_exists hg hx m)

private lemma zStep_nonneg {α : Type} {g : α → α} (hg : Function.Injective g)
    {x : α} (hx : IsZChain g x) (n : ℕ) : zStep hg hx (n : ℤ) = g^[n] x := by
  have h := Classical.choose_spec (zStep_exists hg hx (n : ℤ))
  rw [if_pos (Int.natCast_nonneg n)] at h
  exact h.trans (by rw [Int.toNat_natCast])

private lemma zStep_neg_spec {α : Type} {g : α → α} (hg : Function.Injective g)
    {x : α} (hx : IsZChain g x) (n : ℕ) : g^[n] (zStep hg hx (-(n : ℤ))) = x := by
  by_cases hn : n = 0
  · subst hn; simpa using zStep_nonneg hg hx 0
  · have h := Classical.choose_spec (zStep_exists hg hx (-(n : ℤ)))
    have hlt : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
    rw [if_neg hlt] at h
    unfold zStep
    have hgen : ∀ (m : ℕ), m = n → g^[m] (Classical.choose (zStep_exists hg hx (-(n : ℤ)))) = x →
        g^[n] (Classical.choose (zStep_exists hg hx (-(n : ℤ)))) = x := by
      rintro _ rfl h'; exact h'
    exact hgen (-(-(n : ℤ))).toNat (by omega) h

private lemma zStep_succ {α : Type} {g : α → α} (hg : Function.Injective g)
    {x : α} (hx : IsZChain g x) (m : ℤ) : g (zStep hg hx m) = zStep hg hx (m + 1) := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [zStep_nonneg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, zStep_nonneg,
        Function.iterate_succ_apply']
  · have hpos : 0 < (-m).toNat := by omega
    set k := (-m).toNat
    have hm_eq : m = -(k : ℤ) := by omega
    have hm1_eq : m + 1 = -((k - 1 : ℕ) : ℤ) := by omega
    have h1 : g^[k] (zStep hg hx m) = x := by rw [hm_eq]; exact zStep_neg_spec hg hx k
    have h2 : g^[k - 1] (zStep hg hx (m + 1)) = x := by rw [hm1_eq]; exact zStep_neg_spec hg hx (k - 1)
    rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply] at h1
    exact iter_injective hg (k - 1) (h1.trans h2.symm)

private lemma zStep_add_nat {α : Type} {g : α → α} (hg : Function.Injective g)
    {x : α} (hx : IsZChain g x) (m : ℤ) : ∀ n : ℕ, g^[n] (zStep hg hx m) = zStep hg hx (m + n)
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', zStep_add_nat hg hx m n, zStep_succ hg hx]
    congr 1; omega

private lemma zStep_inj {α : Type} {g : α → α} (hg : Function.Injective g)
    {x : α} (hx : IsZChain g x) : Function.Injective (zStep hg hx) := by
  intro m₁ m₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set d := (m₂ - m₁).toNat
    have hd : 0 < d := by omega
    have h1 : g^[d] (zStep hg hx m₁) = zStep hg hx m₁ := by
      rw [zStep_add_nat hg hx m₁ d, show m₁ + d = m₂ by omega, heq]
    by_cases hm : 0 ≤ m₁
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [zStep_nonneg, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply] at h1
      exact hx.1 d hd (iter_injective hg n h1)
    · set n := (-m₁).toNat
      have h2 := congrArg (g^[n]) h1
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
          show m₁ = -(n : ℤ) by omega, zStep_neg_spec hg hx n] at h2
      exact hx.1 d hd h2
  · set d := (m₁ - m₂).toNat
    have hd : 0 < d := by omega
    have h1 : g^[d] (zStep hg hx m₂) = zStep hg hx m₂ := by
      rw [zStep_add_nat hg hx m₂ d, show m₂ + d = m₁ by omega, heq.symm]
    by_cases hm : 0 ≤ m₂
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [zStep_nonneg, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply] at h1
      exact hx.1 d hd (iter_injective hg n h1)
    · set n := (-m₂).toNat
      have h2 := congrArg (g^[n]) h1
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
          show m₂ = -(n : ℤ) by omega, zStep_neg_spec hg hx n] at h2
      exact hx.1 d hd h2

private lemma sameOrbit_zStep {α : Type} {g : α → α} (hg : Function.Injective g)
    {x y : α} (hx : IsZChain g x) (hy : SameOrbit g x y) :
    ∃ m : ℤ, zStep hg hx m = y := by
  obtain ⟨a, b, hab⟩ := hy
  have h1 : g^[a] x = g^[b] y := hab
  have h2 : g^[b] (zStep hg hx ((a : ℤ) - (b : ℤ))) = g^[b] y := by
    rw [zStep_add_nat hg hx _ b, show (a : ℤ) - (b : ℤ) + (b : ℤ) = (a : ℤ) by omega,
        zStep_nonneg, h1]
  exact ⟨(a : ℤ) - (b : ℤ), iter_injective hg b h2⟩

private lemma part4 (α : Type) (g : α → α) (hg : Function.Injective g) :
    (∃ f : α → α, ∀ x, f (f x) = g x) ↔
      (∀ k : ℕ, 0 < k → Even k → HasFpfInvolution (CycleOrbits g k)) ∧
      HasFpfInvolution (ZChainOrbits g) ∧
      HasFpfInvolution {r : α // r ∉ Set.range g} := by
  classical
  constructor
  · intro h
    refine ⟨part3 α g h, ?_, ?_⟩
    · obtain ⟨f, hfg⟩ := h
      have hfi : Function.Injective f := fun x y hxy =>
        hg (by rw [← hfg x, ← hfg y, hxy])
      have hf_z : ∀ x, IsZChain g x → IsZChain g (f x) := by
        intro x hx
        refine ⟨fun k hk heq => ?_, fun n => ?_⟩
        · have h1 : g^[k] (g x) = g x := by
            have := congrArg f heq
            rw [f_comm_iter hfg k (f x), hfg x] at this; exact this
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h1
          exact hx.1 k hk (hg h1)
        · obtain ⟨y, hy⟩ := hx.2 n
          exact ⟨f y, by rw [← f_comm_iter hfg n y, hy]⟩
      let S := Setoid.comap (Subtype.val : {x : α // IsZChain g x} → α) (orbitSetoid g)
      let τ : ZChainOrbits g → ZChainOrbits g :=
        Quotient.lift (fun x => Quotient.mk S ⟨f x.1, hf_z x.1 x.2⟩) fun x y ⟨m, n, hxy⟩ =>
          Quotient.sound ⟨m, n, by rw [← f_comm_iter hfg m x.1, ← f_comm_iter hfg n y.1, hxy]⟩
      refine ⟨τ, fun q => Quotient.inductionOn q fun x => Quotient.sound ⟨0, 1, hfg x.1⟩, ?_⟩
      intro q hq
      refine Quotient.inductionOn q (fun x hx => ?_) hq
      obtain ⟨m, n, hmn⟩ := Quotient.exact hx
      have h1 : g^[m + 1] x.1 = g^[n] (f x.1) := by
        have := congrArg f hmn
        rw [f_comm_iter hfg m (f x.1), f_comm_iter hfg n x.1, hfg x.1] at this
        simpa [Function.iterate_succ_apply] using this
      have h2 : g^[2 * m + 1] x.1 = g^[2 * n] x.1 := by
        calc g^[2 * m + 1] x.1 = g^[m] (g^[m + 1] x.1) := by
              rw [← Function.iterate_add_apply]; congr 1; omega
          _ = g^[m] (g^[n] (f x.1)) := by rw [h1]
          _ = g^[n] (g^[m] (f x.1)) := by
              rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
          _ = g^[n] (g^[n] x.1) := by rw [hmn]
          _ = g^[2 * n] x.1 := by rw [← Function.iterate_add_apply]; congr 1; omega
      rcases lt_or_gt_of_ne (by omega : 2 * m + 1 ≠ 2 * n) with hlt | hgt
      · have : g^[2 * m + 1] (g^[2 * n - (2 * m + 1)] x.1) = g^[2 * m + 1] x.1 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, h2]
        exact x.2.1 (2 * n - (2 * m + 1)) (by omega) (iter_injective hg (2 * m + 1) this)
      · have : g^[2 * n] (g^[2 * m + 1 - 2 * n] x.1) = g^[2 * n] x.1 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, h2.symm]
        exact x.2.1 (2 * m + 1 - 2 * n) (by omega) (iter_injective hg (2 * n) this)
    · obtain ⟨f, hfg⟩ := h
      have hfi : Function.Injective f := fun x y hxy =>
        hg (by rw [← hfg x, ← hfg y, hxy])
      have hpre : ∀ r : α, r ∉ Set.range g → f r ∈ Set.range g →
          ∃ z : α, z ∉ Set.range g ∧ f z = r := by
        intro r hr ⟨w, hw⟩
        have hfw : f w = r := hg (by
          calc g (f w) = f (g w) := by rw [← hfg (f w), ← hfg w]
            _ = f (f r) := by rw [hw]
            _ = g r := hfg r)
        refine ⟨w, fun ⟨u, hu⟩ => hr ⟨f u, ?_⟩, hfw⟩
        rw [← hfw, ← hu, ← hfg u, ← hfg (f u)]
      let τ : {r : α // r ∉ Set.range g} → {r : α // r ∉ Set.range g} := fun r =>
        if hf : f r.1 ∉ Set.range g then ⟨f r.1, hf⟩
        else
          let z := Classical.choose (hpre r.1 r.2 (not_not.mp hf))
          ⟨z, (Classical.choose_spec (hpre r.1 r.2 (not_not.mp hf))).1⟩
      refine ⟨τ, ?_, ?_⟩
      · intro r
        by_cases hf : f r.1 ∉ Set.range g
        · have hτ : τ r = ⟨f r.1, hf⟩ := dif_pos hf
          rw [hτ]
          have hff : ¬ f (f r.1) ∉ Set.range g := not_not.mpr ⟨r.1, (hfg r.1).symm⟩
          have hτ2 : (τ ⟨f r.1, hf⟩).1 =
              Classical.choose (hpre (f r.1) hf (not_not.mp hff)) := by
            simp only [τ, dif_neg hff]
          apply Subtype.ext
          rw [hτ2]
          exact hfi (Classical.choose_spec (hpre (f r.1) hf (not_not.mp hff))).2
        · have hτ : τ r = ⟨Classical.choose (hpre r.1 r.2 (not_not.mp hf)),
              (Classical.choose_spec (hpre r.1 r.2 (not_not.mp hf))).1⟩ := dif_neg hf
          have hfz : f (τ r).1 = r.1 := by
            rw [hτ]; exact (Classical.choose_spec (hpre r.1 r.2 (not_not.mp hf))).2
          have hf2 : f (τ r).1 ∉ Set.range g := by rw [hfz]; exact r.2
          apply Subtype.ext
          simp only [τ, dif_pos hf2, hfz]
      · intro r heq
        by_cases hf : f r.1 ∉ Set.range g
        · have hfr : f r.1 = r.1 := by
            have := congrArg Subtype.val heq; simp only [τ, dif_pos hf] at this; exact this
          exact r.2 ⟨r.1, by rw [← hfg r.1, hfr, hfr]⟩
        · have hfr : f r.1 = r.1 := by
            have hspec := (Classical.choose_spec (hpre r.1 r.2 (not_not.mp hf))).2
            have hv : Classical.choose (hpre r.1 r.2 (not_not.mp hf)) = r.1 := by
              have := congrArg Subtype.val heq; simp only [τ, dif_neg hf] at this; exact this
            rwa [hv] at hspec
          exact r.2 ⟨r.1, by rw [← hfg r.1, hfr, hfr]⟩
  · rintro ⟨hcyc, hz_fpf, hr_fpf⟩
    -- Build f on the 3 disjoint g-invariant pieces: periodic, Z-chain, N-ray.
    obtain ⟨τz, selz, hτz_inv, hτz_ne, hτz_sel⟩ := fpf_selector hz_fpf
    obtain ⟨τr, selr, hτr_inv, hτr_ne, hτr_sel⟩ := fpf_selector hr_fpf
    let τc_data : ∀ k : ℕ, 0 < k → Even k →
        ∃ (τ : CycleOrbits g k → CycleOrbits g k) (sel : CycleOrbits g k → Prop),
          (∀ b, τ (τ b) = b) ∧ (∀ b, τ b ≠ b) ∧ (∀ b, sel (τ b) ↔ ¬ sel b) :=
      fun k hk hev => fpf_selector (hcyc k hk hev)
    let τc (k : ℕ) (hk : 0 < k) (hev : Even k) := Classical.choose (τc_data k hk hev)
    let selc (k : ℕ) (hk : 0 < k) (hev : Even k) := Classical.choose (Classical.choose_spec (τc_data k hk hev))
    have hτc_spec (k : ℕ) (hk : 0 < k) (hev : Even k) :
        (∀ b, τc k hk hev (τc k hk hev b) = b) ∧
        (∀ b, τc k hk hev b ≠ b) ∧
        (∀ b, selc k hk hev (τc k hk hev b) ↔ ¬ selc k hk hev b) :=
      Classical.choose_spec (Classical.choose_spec (τc_data k hk hev))
    -- Helper for even cycles: given x with IsMinPeriod g k x, define f x
    let fEven (k : ℕ) (hk : 0 < k) (hev : Even k) (x : {u : α // IsMinPeriod g k u}) : α :=
      let S := Setoid.comap (Subtype.val : {u : α // IsMinPeriod g k u} → α) (orbitSetoid g)
      let O : CycleOrbits g k := Quotient.mk S x
      let O' : CycleOrbits g k := τc k hk hev O
      if selc k hk hev O then
        let x₀ := Quotient.out O
        let y₀ := Quotient.out O'
        let r := Classical.choose ((sameOrbit_minPeriod_iff x₀.2 x.2).mp (Quotient.exact (Quotient.out_eq O)))
        g^[r.val] y₀.1
      else
        let y₀ := Quotient.out O
        let x₀ := Quotient.out O'
        let r := Classical.choose ((sameOrbit_minPeriod_iff y₀.2 x.2).mp (Quotient.exact (Quotient.out_eq O)))
        g^[r.val + 1] x₀.1
    have hfEven_pres : ∀ k hk hev x, IsMinPeriod g k (fEven k hk hev x) := by
      intro k hk hev x
      dsimp only [fEven]
      split_ifs
      · exact minPeriod_iter (Quotient.out (τc k hk hev _)).2 _
      · exact minPeriod_iter (Quotient.out (τc k hk hev _)).2 _
    have hfEven_sq : ∀ k hk hev x,
        fEven k hk hev ⟨fEven k hk hev x, hfEven_pres k hk hev x⟩ = g x.1 := by
      intro k hk hev x
      let S := Setoid.comap (Subtype.val : {u : α // IsMinPeriod g k u} → α) (orbitSetoid g)
      let O : CycleOrbits g k := Quotient.mk S x
      have hspec := hτc_spec k hk hev
      have hsame_out : ∀ (Q : CycleOrbits g k) (y : {u : α // IsMinPeriod g k u}),
          Quotient.mk S y = Q → SameOrbit g (Quotient.out Q).1 y.1 := fun Q y hy =>
        Quotient.exact ((Quotient.out_eq Q).trans hy.symm)
      set r := Classical.choose ((sameOrbit_minPeriod_iff (Quotient.out O).2 x.2).mp (hsame_out O x rfl))
      have hr : g^[r.val] (Quotient.out O).1 = x.1 :=
        Classical.choose_spec ((sameOrbit_minPeriod_iff (Quotient.out O).2 x.2).mp (hsame_out O x rfl))
      have hfEven_at : ∀ (y : {u : α // IsMinPeriod g k u}) (Q : CycleOrbits g k) (hQ : Quotient.mk S y = Q),
          fEven k hk hev y =
            if selc k hk hev Q then
              g^[(Classical.choose ((sameOrbit_minPeriod_iff (Quotient.out Q).2 y.2).mp (hsame_out Q y hQ))).val]
                (Quotient.out (τc k hk hev Q)).1
            else
              g^[(Classical.choose ((sameOrbit_minPeriod_iff (Quotient.out Q).2 y.2).mp (hsame_out Q y hQ))).val + 1]
                (Quotient.out (τc k hk hev Q)).1 := by
        intro y Q hQ; subst hQ; rfl
      by_cases hs : selc k hk hev O
      · have hfx : fEven k hk hev x = g^[r.val] (Quotient.out (τc k hk hev O)).1 := by
          rw [hfEven_at x O rfl, if_pos hs]
        let fx : {u : α // IsMinPeriod g k u} := ⟨fEven k hk hev x, hfEven_pres k hk hev x⟩
        have hOfx : Quotient.mk S fx = τc k hk hev O := by
          have : SameOrbit g fx.1 (Quotient.out (τc k hk hev O)).1 := ⟨0, r.val, hfx⟩
          exact (Quotient.sound this).trans (Quotient.out_eq (τc k hk hev O))
        have hnsel : ¬ selc k hk hev (τc k hk hev O) := fun h' => (hspec.2.2 O).mp h' hs
        have hfx2 : fEven k hk hev fx =
            g^[(Classical.choose ((sameOrbit_minPeriod_iff (Quotient.out (τc k hk hev O)).2 fx.2).mp
              (hsame_out (τc k hk hev O) fx hOfx))).val + 1]
              (Quotient.out (τc k hk hev (τc k hk hev O))).1 := by
          rw [hfEven_at fx (τc k hk hev O) hOfx, if_neg hnsel]
        rw [hfx2]
        have hr2 := Classical.choose_spec ((sameOrbit_minPeriod_iff (Quotient.out (τc k hk hev O)).2 fx.2).mp
          (hsame_out (τc k hk hev O) fx hOfx))
        have hmod : (Classical.choose ((sameOrbit_minPeriod_iff (Quotient.out (τc k hk hev O)).2 fx.2).mp
            (hsame_out (τc k hk hev O) fx hOfx))).val % k = r.val % k :=
          minPeriod_mod_eq (Quotient.out (τc k hk hev O)).2 _ _ (hr2.trans hfx)
        have heq_r : (Classical.choose ((sameOrbit_minPeriod_iff (Quotient.out (τc k hk hev O)).2 fx.2).mp
            (hsame_out (τc k hk hev O) fx hOfx))).val = r.val := by
          have h1 := (Classical.choose ((sameOrbit_minPeriod_iff (Quotient.out (τc k hk hev O)).2 fx.2).mp
            (hsame_out (τc k hk hev O) fx hOfx))).isLt
          have h2 := r.isLt
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; exact hmod
        rw [heq_r, hspec.1 O, Function.iterate_succ_apply', hr]
      · have hfx : fEven k hk hev x = g^[r.val + 1] (Quotient.out (τc k hk hev O)).1 := by
          rw [hfEven_at x O rfl, if_neg hs]
        let fx : {u : α // IsMinPeriod g k u} := ⟨fEven k hk hev x, hfEven_pres k hk hev x⟩
        have hOfx : Quotient.mk S fx = τc k hk hev O := by
          have : SameOrbit g fx.1 (Quotient.out (τc k hk hev O)).1 := ⟨0, r.val + 1, hfx⟩
          exact (Quotient.sound this).trans (Quotient.out_eq (τc k hk hev O))
        have hsel : selc k hk hev (τc k hk hev O) := (hspec.2.2 O).mpr hs
        have hfx2 : fEven k hk hev fx =
            g^[(Classical.choose ((sameOrbit_minPeriod_iff (Quotient.out (τc k hk hev O)).2 fx.2).mp
              (hsame_out (τc k hk hev O) fx hOfx))).val]
              (Quotient.out (τc k hk hev (τc k hk hev O))).1 := by
          rw [hfEven_at fx (τc k hk hev O) hOfx, if_pos hsel]
        rw [hfx2]
        have hr2 := Classical.choose_spec ((sameOrbit_minPeriod_iff (Quotient.out (τc k hk hev O)).2 fx.2).mp
          (hsame_out (τc k hk hev O) fx hOfx))
        have hmod := minPeriod_mod_eq (Quotient.out (τc k hk hev O)).2 _ _ (hr2.trans hfx)
        rw [hspec.1 O]
        have hred_eq : ∀ a b : ℕ, a % k = b % k →
            g^[a] (Quotient.out O).1 = g^[b] (Quotient.out O).1 := by
          intro a b hab
          have hred : ∀ n : ℕ, g^[n] (Quotient.out O).1 = g^[n % k] (Quotient.out O).1 := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n k]
            rw [Function.iterate_add_apply]
            have hmul : ∀ q, g^[k * q] (Quotient.out O).1 = (Quotient.out O).1 := fun q => by
              induction q with
              | zero => simp
              | succ q ihq => rw [Nat.mul_succ, Function.iterate_add_apply, (Quotient.out O).2.2.1, ihq]
            rw [show g^[k * (n / k)] (g^[n % k] (Quotient.out O).1) =
                  g^[n % k] (g^[k * (n / k)] (Quotient.out O).1) by
                  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply], hmul]
          rw [hred a, hred b, hab]
        rw [hred_eq _ (r.val + 1) hmod, Function.iterate_succ_apply', hr]
    -- Helper for Z-chains
    let fZ (x : {u : α // IsZChain g u}) : α :=
      let S := Setoid.comap (Subtype.val : {u : α // IsZChain g u} → α) (orbitSetoid g)
      let O : ZChainOrbits g := Quotient.mk S x
      let O' : ZChainOrbits g := τz O
      let m := Classical.choose (sameOrbit_zStep hg (Quotient.out O).2 (Quotient.exact (Quotient.out_eq O)))
      if selz O then zStep hg (Quotient.out O').2 m
      else zStep hg (Quotient.out O').2 (m + 1)
    have hfZ_pres : ∀ x, IsZChain g (fZ x) := by
      intro x
      dsimp only [fZ]
      have hzstep_z : ∀ (y : {u : α // IsZChain g u}) (m : ℤ), IsZChain g (zStep hg y.2 m) := by
        intro y m
        refine ⟨fun k hk heq => ?_, fun n => ⟨zStep hg y.2 (m - n), by
          rw [zStep_add_nat hg y.2 (m - n) n]; congr 1; omega⟩⟩
        rw [zStep_add_nat hg y.2 m k] at heq
        have := zStep_inj hg y.2 heq; omega
      split_ifs <;> exact hzstep_z _ _
    have hfZ_sq : ∀ x, fZ ⟨fZ x, hfZ_pres x⟩ = g x.1 := by
      intro x
      let S := Setoid.comap (Subtype.val : {u : α // IsZChain g u} → α) (orbitSetoid g)
      let O : ZChainOrbits g := Quotient.mk S x
      set m := Classical.choose (sameOrbit_zStep hg (Quotient.out O).2 (Quotient.exact (Quotient.out_eq O)))
      have hm : zStep hg (Quotient.out O).2 m = x.1 :=
        Classical.choose_spec (sameOrbit_zStep hg (Quotient.out O).2 (Quotient.exact (Quotient.out_eq O)))
      have hsame_zstep : ∀ (y : {u : α // IsZChain g u}) (t : ℤ),
          SameOrbit g (zStep hg y.2 t) y.1 := fun y t => by
        by_cases ht : 0 ≤ t
        · exact ⟨0, t.toNat, by
            have := zStep_nonneg hg y.2 t.toNat
            rw [Int.toNat_of_nonneg ht] at this; exact this⟩
        · exact ⟨(-t).toNat, 0, by rw [zStep_add_nat hg y.2 t (-t).toNat, show t + (-t).toNat = 0 by omega]; simpa using zStep_nonneg hg y.2 0⟩
      have hsame_outz : ∀ (Q : ZChainOrbits g) (y : {u : α // IsZChain g u}),
          Quotient.mk S y = Q → SameOrbit g (Quotient.out Q).1 y.1 := fun Q y hy =>
        Quotient.exact ((Quotient.out_eq Q).trans hy.symm)
      have hfZ_at : ∀ (y : {u : α // IsZChain g u}) (Q : ZChainOrbits g) (hQ : Quotient.mk S y = Q),
          fZ y =
            if selz Q then zStep hg (Quotient.out (τz Q)).2
              (Classical.choose (sameOrbit_zStep hg (Quotient.out Q).2 (hsame_outz Q y hQ)))
            else zStep hg (Quotient.out (τz Q)).2
              (Classical.choose (sameOrbit_zStep hg (Quotient.out Q).2 (hsame_outz Q y hQ)) + 1) := by
        intro y Q hQ; subst hQ; rfl
      by_cases hs : selz O
      · have hfx : fZ x = zStep hg (Quotient.out (τz O)).2 m := by rw [hfZ_at x O rfl, if_pos hs]
        let fx : {u : α // IsZChain g u} := ⟨fZ x, hfZ_pres x⟩
        have hOfx : Quotient.mk S fx = τz O := by
          have : SameOrbit g fx.1 (Quotient.out (τz O)).1 := by
            change SameOrbit g (fZ x) _; rw [hfx]; exact hsame_zstep _ m
          exact (Quotient.sound this).trans (Quotient.out_eq (τz O))
        have hnsel : ¬ selz (τz O) := fun h' => (hτz_sel O).mp h' hs
        have hfx2 : fZ fx = zStep hg (Quotient.out (τz (τz O))).2
            (Classical.choose (sameOrbit_zStep hg (Quotient.out (τz O)).2
              (hsame_outz (τz O) fx hOfx)) + 1) := by
          rw [hfZ_at fx (τz O) hOfx, if_neg hnsel]
        rw [hfx2]
        have hm2 := Classical.choose_spec (sameOrbit_zStep hg (Quotient.out (τz O)).2
          (hsame_outz (τz O) fx hOfx))
        have heqm : Classical.choose (sameOrbit_zStep hg (Quotient.out (τz O)).2
            (hsame_outz (τz O) fx hOfx)) = m :=
          zStep_inj hg (Quotient.out (τz O)).2 (hm2.trans hfx)
        rw [heqm, hτz_inv O, ← zStep_succ hg (Quotient.out O).2 m, hm]
      · have hfx : fZ x = zStep hg (Quotient.out (τz O)).2 (m + 1) := by rw [hfZ_at x O rfl, if_neg hs]
        let fx : {u : α // IsZChain g u} := ⟨fZ x, hfZ_pres x⟩
        have hOfx : Quotient.mk S fx = τz O := by
          have : SameOrbit g fx.1 (Quotient.out (τz O)).1 := by
            change SameOrbit g (fZ x) _; rw [hfx]; exact hsame_zstep _ (m + 1)
          exact (Quotient.sound this).trans (Quotient.out_eq (τz O))
        have hsel : selz (τz O) := (hτz_sel O).mpr hs
        have hfx2 : fZ fx = zStep hg (Quotient.out (τz (τz O))).2
            (Classical.choose (sameOrbit_zStep hg (Quotient.out (τz O)).2
              (hsame_outz (τz O) fx hOfx))) := by
          rw [hfZ_at fx (τz O) hOfx, if_pos hsel]
        rw [hfx2]
        have hm2 := Classical.choose_spec (sameOrbit_zStep hg (Quotient.out (τz O)).2
          (hsame_outz (τz O) fx hOfx))
        have heqm : Classical.choose (sameOrbit_zStep hg (Quotient.out (τz O)).2
            (hsame_outz (τz O) fx hOfx)) = m + 1 :=
          zStep_inj hg (Quotient.out (τz O)).2 (hm2.trans hfx)
        rw [heqm, hτz_inv O, ← zStep_succ hg (Quotient.out O).2 m, hm]
    -- Helper for N-rays
    have hray_uniq : ∀ (r₁ r₂ : {u : α // u ∉ Set.range g}) (n₁ n₂ : ℕ),
        g^[n₁] r₁.1 = g^[n₂] r₂.1 → r₁ = r₂ ∧ n₁ = n₂ := by
      intro r₁ r₂ n₁ n₂ h
      rcases le_or_gt n₁ n₂ with hle | hgt
      · have : g^[n₁] r₁.1 = g^[n₁] (g^[n₂ - n₁] r₂.1) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle, h]
        have h1 := iter_injective hg n₁ this
        by_cases he : n₂ - n₁ = 0
        · exact ⟨Subtype.ext (by simpa [he] using h1), by omega⟩
        · exfalso
          exact r₁.2 ⟨g^[n₂ - n₁ - 1] r₂.1, by
            rw [← Function.iterate_succ_apply' g (n₂ - n₁ - 1) r₂.1,
                show (n₂ - n₁ - 1).succ = n₂ - n₁ by omega, h1]⟩
      · have : g^[n₂] (g^[n₁ - n₂] r₁.1) = g^[n₂] r₂.1 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, h]
        have h1 := iter_injective hg n₂ this
        exfalso
        exact r₂.2 ⟨g^[n₁ - n₂ - 1] r₁.1, by
          rw [← Function.iterate_succ_apply' g (n₁ - n₂ - 1) r₁.1,
              show (n₁ - n₂ - 1).succ = n₁ - n₂ by omega, h1]⟩
    let isPer (x : α) : Prop := ∃ k : ℕ, IsMinPeriod g k x
    let isRay (x : α) : Prop := ∃ (r : {u : α // u ∉ Set.range g}) (n : ℕ), g^[n] r.1 = x
    have hdisj_pz : ∀ x, isPer x → ¬ IsZChain g x := fun x ⟨k, hk⟩ hz => hz.1 k hk.1 hk.2.1
    have hdisj_pr : ∀ x, isPer x → ¬ isRay x := by
      intro x ⟨k, hk⟩ ⟨r, n, hr⟩
      have h1 : g^[n] (g^[k] r.1) = g^[n] r.1 := by
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hr, hk.2.1]
      have h2 := iter_injective hg n h1
      have hkpos : 0 < k := hk.1
      exact r.2 ⟨g^[k - 1] r.1, by
        rw [← Function.iterate_succ_apply' g (k - 1) r.1,
            show (k - 1).succ = k by omega, h2]⟩
    have hdisj_zr : ∀ x, IsZChain g x → ¬ isRay x := by
      intro x hz ⟨r, n, hr⟩
      obtain ⟨y, hy⟩ := hz.2 (n + 1)
      rw [Function.iterate_succ_apply] at hy
      exact r.2 ⟨y, iter_injective hg n (hy.trans hr.symm)⟩
    have hcover : ∀ x, ¬ isPer x → ¬ IsZChain g x → isRay x := by
      intro x hnp hnz
      have hinf : ∀ k : ℕ, 0 < k → g^[k] x ≠ x := by
        intro k hk heq
        let m := Nat.find (⟨k, hk, heq⟩ : ∃ m, 0 < m ∧ g^[m] x = x)
        have hm := Nat.find_spec (⟨k, hk, heq⟩ : ∃ m, 0 < m ∧ g^[m] x = x)
        exact hnp ⟨m, hm.1, hm.2, fun j hj hjm hje => Nat.find_min _ hjm ⟨hj, hje⟩⟩
      have hex_n : ∃ n : ℕ, ¬ ∃ y : α, g^[n] y = x := by
        by_contra hall; push Not at hall; exact hnz ⟨hinf, hall⟩
      set n := Nat.find hex_n
      have hn_spec : ¬ ∃ y : α, g^[n] y = x := Nat.find_spec hex_n
      have hn_pos : 0 < n := by
        by_contra h0
        have : n = 0 := by omega
        exact hn_spec ⟨x, by simp [this]⟩
      obtain ⟨r, hr⟩ : ∃ y : α, g^[n - 1] y = x := by
        by_contra hno; exact Nat.find_min hex_n (by omega : n - 1 < n) hno
      have hr_not : r ∉ Set.range g := fun ⟨w, hw⟩ =>
        hn_spec ⟨w, by rw [show n = (n - 1) + 1 by omega, Function.iterate_succ_apply, hw, hr]⟩
      exact ⟨⟨r, hr_not⟩, n - 1, hr⟩
    have hmin_uniq : ∀ {k₁ k₂ : ℕ} {x : α}, IsMinPeriod g k₁ x → IsMinPeriod g k₂ x → k₁ = k₂ := by
      intro k₁ k₂ x h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h2.2.2 k₁ h1.1 hlt h1.2.1
      · exact h1.2.2 k₂ h2.1 hgt h2.2.1
    -- Define the global square root f
    let f : α → α := fun x =>
      if hp : isPer x then
        let k := Classical.choose hp
        have hk : IsMinPeriod g k x := Classical.choose_spec hp
        if hev : Even k then fEven k hk.1 hev ⟨x, hk⟩
        else g^[k / 2 + 1] x
      else if hz : IsZChain g x then
        fZ ⟨x, hz⟩
      else
        have hray := hcover x hp hz
        let r := Classical.choose hray
        let n := Classical.choose (Classical.choose_spec hray)
        if selr r then g^[n] (τr r).1 else g^[n + 1] (τr r).1
    refine ⟨f, fun x => ?_⟩
    have hf_per_eq : ∀ (y : α) (k : ℕ) (hy : IsMinPeriod g k y),
        f y = if hev : Even k then fEven k hy.1 hev ⟨y, hy⟩ else g^[k / 2 + 1] y := by
      intro y k hy
      have hpy : isPer y := ⟨k, hy⟩
      have hkeq : Classical.choose hpy = k := hmin_uniq (Classical.choose_spec hpy) hy
      dsimp only [f]; rw [dif_pos hpy]
      have hstep : ∀ (k₁ : ℕ) (hk₁ : IsMinPeriod g k₁ y), k₁ = k →
          (if hev : Even k₁ then fEven k₁ hk₁.1 hev ⟨y, hk₁⟩ else g^[k₁ / 2 + 1] y) =
          (if hev : Even k then fEven k hy.1 hev ⟨y, hy⟩ else g^[k / 2 + 1] y) := by
        intro k₁ hk₁ h1; subst h1; rfl
      exact hstep _ (Classical.choose_spec hpy) hkeq
    by_cases hp : isPer x
    · set k := Classical.choose hp
      have hk : IsMinPeriod g k x := Classical.choose_spec hp
      by_cases hev : Even k
      · have hfx : f x = fEven k hk.1 hev ⟨x, hk⟩ := by
          rw [hf_per_eq x k hk, dif_pos hev]
        have hfx_per : IsMinPeriod g k (f x) := by rw [hfx]; exact hfEven_pres k hk.1 hev ⟨x, hk⟩
        rw [hf_per_eq (f x) k hfx_per, dif_pos hev]
        have hpair : (⟨f x, hfx_per⟩ : {u : α // IsMinPeriod g k u}) =
            ⟨fEven k hk.1 hev ⟨x, hk⟩, hfEven_pres k hk.1 hev ⟨x, hk⟩⟩ := Subtype.ext hfx
        rw [hpair]; exact hfEven_sq k hk.1 hev ⟨x, hk⟩
      · have hfx : f x = g^[k / 2 + 1] x := by
          rw [hf_per_eq x k hk, dif_neg hev]
        have hfx_per : IsMinPeriod g k (f x) := by rw [hfx]; exact minPeriod_iter hk (k / 2 + 1)
        rw [hf_per_eq (f x) k hfx_per, dif_neg hev, hfx, ← Function.iterate_add_apply]
        have hodd : k % 2 = 1 := by
          obtain ⟨t, ht⟩ := (Nat.even_or_odd k).resolve_left hev; omega
        rw [show k / 2 + 1 + (k / 2 + 1) = 1 + k by omega, Function.iterate_add_apply,
            Function.iterate_one, hk.2.1]
    · by_cases hz : IsZChain g x
      · have hfx : f x = fZ ⟨x, hz⟩ := by simp only [f, dif_neg hp, dif_pos hz]
        have hfx_z : IsZChain g (f x) := hfx ▸ hfZ_pres ⟨x, hz⟩
        have hfx_np : ¬ isPer (f x) := fun h => hdisj_pz (f x) h hfx_z
        rw [show f (f x) = fZ ⟨f x, hfx_z⟩ by simp only [f, dif_neg hfx_np, dif_pos hfx_z]]
        have hpair : (⟨f x, hfx_z⟩ : {u : α // IsZChain g u}) = ⟨fZ ⟨x, hz⟩, hfZ_pres ⟨x, hz⟩⟩ :=
          Subtype.ext hfx
        rw [hpair, hfZ_sq]
      · have hray := hcover x hp hz
        set r := Classical.choose hray
        set n := Classical.choose (Classical.choose_spec hray)
        have hrn : g^[n] r.1 = x := Classical.choose_spec (Classical.choose_spec hray)
        have hf_ray_eq : ∀ (y : α) (r' : {u : α // u ∉ Set.range g}) (n' : ℕ), g^[n'] r'.1 = y →
            f y = if selr r' then g^[n'] (τr r').1 else g^[n' + 1] (τr r').1 := by
          intro y r' n' hr'
          have hnp' : ¬ isPer y := fun h => hdisj_pr y h ⟨r', n', hr'⟩
          have hnz' : ¬ IsZChain g y := fun h => hdisj_zr y h ⟨r', n', hr'⟩
          have hc' := hcover y hnp' hnz'
          obtain ⟨hreq, hneq⟩ := hray_uniq (Classical.choose hc') r'
            (Classical.choose (Classical.choose_spec hc')) n'
            ((Classical.choose_spec (Classical.choose_spec hc')).trans hr'.symm)
          dsimp only [f]; rw [dif_neg hnp', dif_neg hnz']
          have haux : ∀ (r₁ : {u : α // u ∉ Set.range g}) (n₁ : ℕ), r₁ = r' → n₁ = n' →
              (if selr r₁ then g^[n₁] (τr r₁).1 else g^[n₁ + 1] (τr r₁).1) =
              (if selr r' then g^[n'] (τr r').1 else g^[n' + 1] (τr r').1) := by
            rintro _ _ rfl rfl; rfl
          exact haux _ _ hreq hneq
        by_cases hs : selr r
        · have hfx : f x = g^[n] (τr r).1 := by rw [hf_ray_eq x r n hrn, if_pos hs]
          have hnsel : ¬ selr (τr r) := fun h' => (hτr_sel r).mp h' hs
          rw [hfx, hf_ray_eq (g^[n] (τr r).1) (τr r) n rfl, if_neg hnsel, hτr_inv r,
              Function.iterate_succ_apply', hrn]
        · have hfx : f x = g^[n + 1] (τr r).1 := by rw [hf_ray_eq x r n hrn, if_neg hs]
          have hsel : selr (τr r) := (hτr_sel r).mpr hs
          rw [hfx, hf_ray_eq (g^[n + 1] (τr r).1) (τr r) (n + 1) rfl, if_pos hsel, hτr_inv r,
              Function.iterate_succ_apply', hrn]

private lemma part5 (α : Type) (g : Equiv.Perm α) :
    (∃ f : α → α, ∀ x, f (f x) = g x) ↔
      (∀ k : ℕ, 0 < k → Even k → HasFpfInvolution (CycleOrbits g k)) ∧
      HasFpfInvolution (ZChainOrbits g) := by
  have h := part4 α g g.injective
  have hempty : HasFpfInvolution {r : α // r ∉ Set.range g} :=
    ⟨id, fun r => (r.2 (g.surjective r.1)).elim, fun r => (r.2 (g.surjective r.1)).elim⟩
  exact ⟨fun hf => ⟨(h.mp hf).1, (h.mp hf).2.1⟩,
         fun ⟨hc, hz⟩ => h.mpr ⟨hc, hz, hempty⟩⟩

private lemma part6 (α : Type) [Fintype α] (g : Equiv.Perm α) :
    (∃ f : α → α, ∀ x, f (f x) = g x) ↔
      ∀ k : ℕ, 0 < k → Even k → Even (Nat.card (CycleOrbits g k)) := by
  have hz_empty : IsEmpty (ZChainOrbits g) := ⟨fun q =>
    Quotient.inductionOn q fun x => by
      obtain ⟨m, n, hne, hmn⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g^[n] x.1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : g^[m] (g^[n - m] x.1) = g^[m] x.1 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, hmn.symm]
        exact x.2.1 (n - m) (by omega) (iter_injective g.injective m this)
      · have : g^[n] (g^[m - n] x.1) = g^[n] x.1 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, hmn]
        exact x.2.1 (m - n) (by omega) (iter_injective g.injective n this)⟩
  have hz_fpf : HasFpfInvolution (ZChainOrbits g) :=
    ⟨id, fun b => hz_empty.elim b, fun b => hz_empty.elim b⟩
  have h5 := part5 α g
  constructor
  · intro hf k hk hev
    have : Finite (CycleOrbits g k) := Quotient.finite _
    have : Fintype (CycleOrbits g k) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact fpf_imp_even_card ((h5.mp hf).1 k hk hev)
  · intro hall
    refine h5.mpr ⟨fun k hk hev => ?_, hz_fpf⟩
    have : Finite (CycleOrbits g k) := Quotient.finite _
    have : Fintype (CycleOrbits g k) := Fintype.ofFinite _
    have hcard := hall k hk hev
    rw [Nat.card_eq_fintype_card] at hcard
    exact even_card_imp_fpf hcard

/-! ### Fundamental-domain helper for Parts 8 & 10 -/

private lemma homeo_of_strictMono_tendsto {g : ℝ → ℝ} (hc : Continuous g) (hm : StrictMono g)
    (hbot : Tendsto g atBot atBot) (htop : Tendsto g atTop atTop) :
    Function.Bijective g := by
  refine ⟨hm.injective, fun y => ?_⟩
  obtain ⟨a, ha⟩ := (hbot.eventually (eventually_le_atBot y)).exists
  obtain ⟨b, hb⟩ := (htop.eventually (eventually_ge_atTop y)).exists
  have hab : a ≤ b := by
    by_contra hgt; push Not at hgt
    linarith [hm hgt]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx⟩

private lemma oiso_mul_apply (a b : ℝ ≃o ℝ) (x : ℝ) : (a * b) x = a (b x) := rfl

private lemma orbit_partition {g : ℝ → ℝ} (hc : Continuous g) (hm : StrictMono g)
    (hgt : ∀ x, x < g x) (hbot : Tendsto g atBot atBot) (htop : Tendsto g atTop atTop) :
    let e : ℝ ≃o ℝ := ⟨Equiv.ofBijective g (homeo_of_strictMono_tendsto hc hm hbot htop), hm.le_iff_le⟩
    (∀ x : ℝ, ∃ n : ℤ, (e ^ n) 0 ≤ x ∧ x < (e ^ (n + 1)) 0) ∧
    (∀ n₁ n₂ : ℤ, ∀ x : ℝ, (e ^ n₁) 0 ≤ x → x < (e ^ (n₁ + 1)) 0 →
      (e ^ n₂) 0 ≤ x → x < (e ^ (n₂ + 1)) 0 → n₁ = n₂) := by
  intro e
  have he_lt : ∀ x, x < e x := hgt
  have he_mono : ∀ n : ℤ, StrictMono (e ^ n : ℝ ≃o ℝ) := fun n => (e ^ n).strictMono
  have he_step : ∀ n : ℤ, (e ^ n) 0 < (e ^ (n + 1)) 0 := by
    intro n
    have : (e ^ (n + 1)) 0 = (e ^ n) (e 0) := by
      rw [zpow_add_one, oiso_mul_apply]
    rw [this]; exact he_mono n (he_lt 0)
  have he_smono : StrictMono (fun n : ℤ => (e ^ n) 0) := by
    intro n₁ n₂ hlt
    induction hd : (n₂ - n₁).toNat generalizing n₁ n₂ with
    | zero => omega
    | succ d ih =>
      have h1 := he_step n₁
      by_cases hd0 : d = 0
      · have heq : n₁ + 1 = n₂ := by omega
        rw [← heq]; exact h1
      · have hlt' : n₁ + 1 < n₂ := by omega
        exact h1.trans (ih hlt' (by omega))
  have hunb_top : ∀ x : ℝ, ∃ n : ℕ, x < (e ^ (n : ℤ)) 0 := by
    intro x
    by_contra hbdd; push Not at hbdd
    let S : Set ℝ := Set.range (fun n : ℕ => (e ^ (n : ℤ)) 0)
    have hS_ne : S.Nonempty := ⟨0, 0, by simp⟩
    have hS_bdd : BddAbove S := ⟨x, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
    let L := sSup S
    have hL_le : ∀ n : ℕ, (e ^ (n : ℤ)) 0 ≤ L := fun n => le_csSup hS_bdd ⟨n, rfl⟩
    have hL_gt : L < e L := he_lt L
    have he_inv_cont : Continuous (e.symm : ℝ → ℝ) := e.toHomeomorph.symm.continuous
    have he_inv_lt : e.symm L < L := by
      have := e.symm.strictMono hL_gt; simpa using this
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup hS_ne he_inv_lt
    have : L < (e ^ ((n + 1 : ℕ) : ℤ)) 0 := by
      have h1 := e.strictMono hn
      rw [e.apply_symm_apply] at h1
      have h2 : e ((e ^ (n : ℤ)) 0) = (e ^ ((n + 1 : ℕ) : ℤ)) 0 := by
        rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega]
        rw [zpow_add, zpow_one, oiso_mul_apply]
      rwa [h2] at h1
    linarith [hL_le (n + 1)]
  have hunb_bot : ∀ x : ℝ, ∃ n : ℕ, (e ^ (-(n : ℤ))) 0 ≤ x := by
    intro x
    by_contra hbdd; push Not at hbdd
    let S : Set ℝ := Set.range (fun n : ℕ => (e ^ (-(n : ℤ))) 0)
    have hS_ne : S.Nonempty := ⟨0, 0, by simp⟩
    have hS_bdd : BddBelow S := ⟨x, by rintro _ ⟨n, rfl⟩; exact (hbdd n).le⟩
    let L := sInf S
    have hL_ge : ∀ n : ℕ, L ≤ (e ^ (-(n : ℤ))) 0 := fun n => csInf_le hS_bdd ⟨n, rfl⟩
    have hL_lt : L < e L := he_lt L
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_csInf_lt hS_ne hL_lt
    have : (e ^ (-((n + 1 : ℕ) : ℤ))) 0 < L := by
      have h1 := e.symm.strictMono hn
      rw [e.symm_apply_apply] at h1
      have h2 : e.symm ((e ^ (-(n : ℤ))) 0) = (e ^ (-((n + 1 : ℕ) : ℤ))) 0 := by
        rw [show -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) by omega]
        rw [zpow_add, zpow_neg_one, oiso_mul_apply]; rfl
      rwa [h2] at h1
    linarith [hL_ge (n + 1)]
  refine ⟨fun x => ?_, fun n₁ n₂ x h1l h1u h2l h2u => ?_⟩
  · obtain ⟨N, hN⟩ := hunb_top x
    obtain ⟨M, hM⟩ := hunb_bot x
    have hex : ∃ k : ℕ, x < (e ^ (-(M : ℤ) + (k : ℤ))) 0 := ⟨M + N, by simpa using hN⟩
    set k := Nat.find hex
    have hk_spec : x < (e ^ (-(M : ℤ) + (k : ℤ))) 0 := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0] at hk_spec
      have hM' : (e ^ (-(M : ℤ) + ((0 : ℕ) : ℤ))) 0 ≤ x := by simpa using hM
      linarith
    refine ⟨-(M : ℤ) + ((k - 1 : ℕ) : ℤ), ?_, ?_⟩
    · by_contra hlt; push Not at hlt
      exact Nat.find_min hex (by omega : k - 1 < k) hlt
    · have hk_eq : -(M : ℤ) + ((k - 1 : ℕ) : ℤ) + 1 = -(M : ℤ) + (k : ℤ) := by omega
      rwa [hk_eq]
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have : (e ^ (n₁ + 1)) 0 ≤ (e ^ n₂) 0 := he_smono.monotone (by omega)
      linarith
    · have : (e ^ (n₂ + 1)) 0 ≤ (e ^ n₁) 0 := he_smono.monotone (by omega)
      linarith

private lemma build_sqrt_from_phi {g : ℝ → ℝ} (hc : Continuous g) (hm : StrictMono g)
    (hgt : ∀ x, x < g x) (hbot : Tendsto g atBot atBot) (htop : Tendsto g atTop atTop)
    (φ : ℝ → ℝ) (hφ_cont : ContinuousOn φ (Set.Icc 0 (g 0 / 2)))
    (hφ_mono : StrictMonoOn φ (Set.Icc 0 (g 0 / 2)))
    (hφ_0 : φ 0 = g 0 / 2) (hφ_m : φ (g 0 / 2) = g 0) :
    let e : ℝ ≃o ℝ := ⟨Equiv.ofBijective g (homeo_of_strictMono_tendsto hc hm hbot htop), hm.le_iff_le⟩
    let m : ℝ := g 0 / 2
    ∃ (f : ℝ → ℝ) (ψ : ℝ → ℝ),
      ContinuousOn ψ (Set.Icc m (g 0)) ∧
      (∀ t ∈ Set.Icc 0 m, ψ (φ t) = t) ∧
      (∀ u ∈ Set.Icc m (g 0), φ (ψ u) = u) ∧
      (∀ x : ℝ, ∀ n : ℤ, (e ^ n) 0 ≤ x → x < (e ^ (n + 1)) 0 →
        f x = (e ^ n) (if (e ^ (-n)) x < m then φ ((e ^ (-n)) x) else g (ψ ((e ^ (-n)) x)))) ∧
      (∀ x : ℝ, f (f x) = g x) ∧
      StrictMono f ∧
      Continuous f := by
  intro e m
  have hg0_pos : 0 < g 0 := hgt 0
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hm_lt : m < g 0 := by dsimp only [m]; linarith
  have hφ_surj : ∀ u ∈ Set.Icc m (g 0), ∃ t ∈ Set.Icc 0 m, φ t = u := fun u hu =>
    intermediate_value_Icc hm_pos.le hφ_cont (by rwa [hφ_0, hφ_m])
  have hφ_mem : ∀ t ∈ Set.Icc 0 m, φ t ∈ Set.Icc m (g 0) := fun t ht =>
    ⟨by dsimp only [m]; rw [← hφ_0]; exact hφ_mono.monotoneOn ⟨le_refl 0, hm_pos.le⟩ ht ht.1,
     by rw [← hφ_m]; exact hφ_mono.monotoneOn ht ⟨hm_pos.le, le_refl m⟩ ht.2⟩
  let ψ : ℝ → ℝ := fun u =>
    if hu : u ∈ Set.Icc m (g 0) then Classical.choose (hφ_surj u hu) else 0
  have hψ_mem : ∀ u ∈ Set.Icc m (g 0), ψ u ∈ Set.Icc 0 m := fun u hu => by
    simp only [ψ, dif_pos hu]; exact (Classical.choose_spec (hφ_surj u hu)).1
  have hφψ : ∀ u ∈ Set.Icc m (g 0), φ (ψ u) = u := fun u hu => by
    simp only [ψ, dif_pos hu]; exact (Classical.choose_spec (hφ_surj u hu)).2
  have hψφ : ∀ t ∈ Set.Icc 0 m, ψ (φ t) = t := fun t ht =>
    hφ_mono.injOn (hψ_mem _ (hφ_mem t ht)) ht (hφψ _ (hφ_mem t ht))
  have hψ_mono : StrictMonoOn ψ (Set.Icc m (g 0)) := fun u₁ hu₁ u₂ hu₂ hlt => by
    by_contra hge; push Not at hge
    have := hφ_mono.monotoneOn (hψ_mem u₂ hu₂) (hψ_mem u₁ hu₁) hge
    rw [hφψ u₂ hu₂, hφψ u₁ hu₁] at this; linarith
  have hψ_cont : ContinuousOn ψ (Set.Icc m (g 0)) := by
    have hI : CompactSpace (Set.Icc (0 : ℝ) m) := isCompact_iff_compactSpace.mp isCompact_Icc
    let φ_sub : Set.Icc (0 : ℝ) m → Set.Icc m (g 0) := fun t => ⟨φ t.1, hφ_mem t.1 t.2⟩
    have hφ_sub_cont : Continuous φ_sub := (hφ_cont.domRestrict).subtype_mk _
    have hφ_sub_bij : Function.Bijective φ_sub :=
      ⟨fun t₁ t₂ h => Subtype.ext (hφ_mono.injOn t₁.2 t₂.2 (congrArg Subtype.val h)),
       fun u => let ⟨t, ht, hft⟩ := hφ_surj u.1 u.2; ⟨⟨t, ht⟩, Subtype.ext hft⟩⟩
    let φ_homeo := hφ_sub_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ_sub hφ_sub_bij)
    have hψ_eq : ∀ u : Set.Icc m (g 0), ψ u.1 = (φ_homeo.symm u).1 := fun u => by
      have : φ (φ_homeo.symm u).1 = u.1 := congrArg Subtype.val (φ_homeo.apply_symm_apply u)
      rw [← this, hψφ _ (φ_homeo.symm u).2]
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Icc m (g 0)).domRestrict ψ = fun u => (φ_homeo.symm u).1 := funext hψ_eq
    rw [heq]; exact continuous_subtype_val.comp φ_homeo.symm.continuous
  have hpart := orbit_partition hc hm hgt hbot htop
  let f₀ : ℝ → ℝ := fun u => if u < m then φ u else g (ψ u)
  let f : ℝ → ℝ := fun x =>
    let n := Classical.choose (hpart.1 x)
    (e ^ n) (f₀ ((e ^ (-n)) x))
  have hf_at : ∀ x : ℝ, ∀ n : ℤ, (e ^ n) 0 ≤ x → x < (e ^ (n + 1)) 0 →
      f x = (e ^ n) (f₀ ((e ^ (-n)) x)) := by
    intro x n hl hu
    have hsp := Classical.choose_spec (hpart.1 x)
    have hneq := hpart.2 _ n x hsp.1 hsp.2 hl hu
    simp only [f, hneq]
  have hf₀_0 : f₀ 0 = m := by dsimp only [f₀]; rw [if_pos hm_pos, hφ_0]
  have hψm : ψ m = 0 := by
    have := hψφ 0 ⟨le_refl 0, hm_pos.le⟩; rwa [hφ_0] at this
  have hψg0 : ψ (g 0) = m := by
    have := hψφ m ⟨hm_pos.le, le_refl m⟩; rwa [hφ_m] at this
  have hf₀_m : f₀ m = g 0 := by simp [f₀, hψm]
  have hf₀_g0 : f₀ (g 0) = g m := by simp [f₀, not_lt.mpr hm_lt.le, hψg0]
  have hf₀_mono : StrictMonoOn f₀ (Set.Icc 0 (g 0)) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    by_cases h1 : u₁ < m <;> by_cases h2 : u₂ < m
    · simp only [f₀, if_pos h1, if_pos h2]
      exact hφ_mono ⟨hu₁.1, h1.le⟩ ⟨hu₂.1, h2.le⟩ hlt
    · simp only [f₀, if_pos h1, if_neg h2]
      have hL : φ u₁ < g 0 := by
        rw [← hφ_m]; exact hφ_mono ⟨hu₁.1, h1.le⟩ ⟨hm_pos.le, le_refl m⟩ h1
      have hR : g 0 ≤ g (ψ u₂) := hm.monotone (hψ_mem u₂ ⟨not_lt.mp h2, hu₂.2⟩).1
      linarith
    · linarith
    · simp only [f₀, if_neg h1, if_neg h2]
      exact hm (hψ_mono ⟨not_lt.mp h1, hu₁.2⟩ ⟨not_lt.mp h2, hu₂.2⟩ hlt)
  have hf₀_cont : ContinuousOn f₀ (Set.Icc 0 (g 0)) := by
    have hL : ContinuousOn f₀ (Set.Icc 0 m) := by
      refine hφ_cont.congr fun u hu => ?_
      by_cases hlt : u < m
      · simp [f₀, hlt]
      · have heq : u = m := le_antisymm hu.2 (not_lt.mp hlt)
        subst heq; rw [hf₀_m, hφ_m]
    have hR : ContinuousOn f₀ (Set.Icc m (g 0)) :=
      ((hc.comp_continuousOn hψ_cont).congr fun u hu => by simp [f₀, not_lt.mpr hu.1])
    have hunion : Set.Icc 0 (g 0) = Set.Icc 0 m ∪ Set.Icc m (g 0) :=
      (Set.Icc_union_Icc_eq_Icc hm_pos.le hm_lt.le).symm
    rw [hunion]
    exact hL.union_of_isClosed hR isClosed_Icc isClosed_Icc
  have he_one : ∀ x : ℝ, e x = g x := fun _ => rfl
  have he_step_pos : ∀ (n : ℤ) (x : ℝ), (e ^ (n + 1)) x = (e ^ n) (g x) := fun n x => by
    rw [zpow_add_one, oiso_mul_apply, he_one]
  have he_add : ∀ (a b : ℤ) (x : ℝ), (e ^ a) ((e ^ b) x) = (e ^ (a + b)) x := fun a b x => by
    rw [zpow_add, oiso_mul_apply]
  have he_inv_apply : ∀ (n : ℤ) (x : ℝ), (e ^ (-n)) ((e ^ n) x) = x := fun n x => by
    rw [he_add, neg_add_cancel, zpow_zero]; rfl
  have he_apply_inv : ∀ (n : ℤ) (x : ℝ), (e ^ n) ((e ^ (-n)) x) = x := fun n x => by
    rw [he_add, add_neg_cancel, zpow_zero]; rfl
  have hf_on_Icc : ∀ (n : ℤ) (x : ℝ), (e ^ n) 0 ≤ x → x ≤ (e ^ (n + 1)) 0 →
      f x = (e ^ n) (f₀ ((e ^ (-n)) x)) := by
    intro n x hl hu
    rcases lt_or_eq_of_le hu with hlt | heq
    · exact hf_at x n hl hlt
    · rw [heq, hf_at ((e ^ (n + 1)) 0) (n + 1) le_rfl (by
        have : (e ^ (n + 1 + 1)) 0 = (e ^ (n + 1)) (e 0) := by rw [zpow_add_one, oiso_mul_apply]
        rw [this]; exact (e ^ (n + 1)).strictMono (hgt 0))]
      rw [he_inv_apply, hf₀_0, show (e ^ (-n)) ((e ^ (n + 1)) 0) = g 0 by
        rw [he_add, show -n + (n + 1) = 1 by omega, zpow_one]; rfl, hf₀_g0]
      change (e ^ (n + 1)) m = (e ^ n) (e m)
      rw [zpow_add_one, oiso_mul_apply, he_one]
  have hf_sq : ∀ x : ℝ, f (f x) = g x := by
    intro x
    obtain ⟨n, hl, hu⟩ := hpart.1 x
    set u := (e ^ (-n)) x
    have hu_lo : 0 ≤ u := by
      have := (e ^ (-n)).monotone hl; rwa [he_inv_apply] at this
    have hu_hi : u < g 0 := by
      have := (e ^ (-n)).strictMono hu
      rwa [he_add, show -n + (n + 1) = 1 by omega, zpow_one, he_one] at this
    rw [hf_at x n hl hu]
    by_cases hlt : u < m
    · have hfu : f₀ u = φ u := by simp [f₀, hlt]
      rw [hfu]
      have hφu_lo : m ≤ φ u := (hφ_mem u ⟨hu_lo, hlt.le⟩).1
      have hφu_hi : φ u < g 0 := by
        rw [← hφ_m]; exact hφ_mono ⟨hu_lo, hlt.le⟩ ⟨hm_pos.le, le_refl m⟩ hlt
      have hlo' : (e ^ n) 0 ≤ (e ^ n) (φ u) := (e ^ n).monotone (by linarith)
      have hhi' : (e ^ n) (φ u) < (e ^ (n + 1)) 0 := by
        rw [he_step_pos n 0]
        exact (e ^ n).strictMono hφu_hi
      rw [hf_at _ n hlo' hhi', he_inv_apply]
      simp only [f₀, if_neg (not_lt.mpr hφu_lo), hψφ u ⟨hu_lo, hlt.le⟩]
      change (e ^ n) (e u) = e x
      have : (e ^ n) (e u) = e ((e ^ n) u) := by
        have hL : (e ^ (n + 1)) u = (e ^ n) (e u) := by rw [zpow_add_one, oiso_mul_apply]
        have hR : (e ^ (n + 1)) u = e ((e ^ n) u) := by
          rw [show n + 1 = 1 + n by omega, zpow_add, zpow_one, oiso_mul_apply]
        exact hL.symm.trans hR
      rw [this, he_apply_inv]
    · have hfu : f₀ u = g (ψ u) := by simp [f₀, hlt]
      rw [hfu]
      have hψ_b := hψ_mem u ⟨not_lt.mp hlt, hu_hi.le⟩
      have hψ_lt : ψ u < m := by
        by_contra hge; push Not at hge
        have heq_m : ψ u = m := le_antisymm hψ_b.2 hge
        have := hφψ u ⟨not_lt.mp hlt, hu_hi.le⟩
        rw [heq_m, hφ_m] at this; linarith
      have hlo' : (e ^ (n + 1)) 0 ≤ (e ^ n) (g (ψ u)) := by
        rw [he_step_pos n 0]
        exact (e ^ n).monotone (hm.monotone hψ_b.1)
      have hhi' : (e ^ n) (g (ψ u)) < (e ^ (n + 1 + 1)) 0 := by
        rw [show (e ^ n) (g (ψ u)) = (e ^ (n + 1)) (ψ u) by
          change (e ^ n) (e (ψ u)) = _; rw [zpow_add_one, oiso_mul_apply, he_one]]
        rw [he_step_pos (n + 1) 0]
        exact (e ^ (n + 1)).strictMono (hψ_lt.trans hm_lt)
      rw [hf_at _ (n + 1) hlo' hhi']
      have hinv : (e ^ (-(n + 1))) ((e ^ n) (g (ψ u))) = ψ u := by
        rw [show (e ^ n) (g (ψ u)) = (e ^ (n + 1)) (ψ u) by
          change (e ^ n) (e (ψ u)) = _; rw [zpow_add_one, oiso_mul_apply, he_one], he_inv_apply]
      rw [hinv]
      simp only [f₀, if_pos hψ_lt, hφψ u ⟨not_lt.mp hlt, hu_hi.le⟩]
      have : (e ^ (n + 1)) u = e ((e ^ n) u) := by
        rw [show n + 1 = 1 + n by omega, zpow_add, zpow_one, oiso_mul_apply]
      rw [this, he_apply_inv]; exact he_one x
  have hf_mono : StrictMono f := by
    intro x₁ x₂ hlt
    obtain ⟨n₁, hl₁, hu₁⟩ := hpart.1 x₁
    obtain ⟨n₂, hl₂, hu₂⟩ := hpart.1 x₂
    have hn_le : n₁ ≤ n₂ := by
      by_contra hgt'; push Not at hgt'
      have hstep : ∀ a b : ℤ, a < b → (e ^ a) 0 < (e ^ b) 0 := by
        intro a b hab
        induction hd : (b - a).toNat generalizing a b with
        | zero => omega
        | succ d ih =>
          have h1 : (e ^ a) 0 < (e ^ (a + 1)) 0 := by
            rw [show (e ^ (a + 1)) 0 = (e ^ a) (g 0) by rw [zpow_add_one, oiso_mul_apply, he_one]]
            exact (e ^ a).strictMono hg0_pos
          by_cases hd0 : d = 0
          · have heq : a + 1 = b := by omega
            rw [← heq]; exact h1
          · have hlt' : a + 1 < b := by omega
            exact h1.trans (ih (a + 1) b hlt' (by omega))
      have : (e ^ (n₂ + 1)) 0 ≤ (e ^ n₁) 0 := by
        rcases eq_or_lt_of_le (show n₂ + 1 ≤ n₁ by omega) with h | h
        · rw [h]
        · exact (hstep _ _ h).le
      linarith
    rcases eq_or_lt_of_le hn_le with heq | hlt_n
    · subst heq
      rw [hf_at x₁ n₁ hl₁ hu₁, hf_at x₂ n₁ hl₂ hu₂]
      refine (e ^ n₁).strictMono (hf₀_mono ?_ ?_ ((e ^ (-n₁)).strictMono hlt))
      · exact ⟨by have := (e ^ (-n₁)).monotone hl₁; rwa [he_inv_apply] at this,
               by have := (e ^ (-n₁)).strictMono hu₁
                  rw [he_add, show -n₁ + (n₁ + 1) = 1 by omega, zpow_one, he_one] at this; exact this.le⟩
      · exact ⟨by have := (e ^ (-n₁)).monotone hl₂; rwa [he_inv_apply] at this,
               by have := (e ^ (-n₁)).strictMono hu₂
                  rw [he_add, show -n₁ + (n₁ + 1) = 1 by omega, zpow_one, he_one] at this; exact this.le⟩
    · have hf1_lt : f x₁ < f ((e ^ (n₁ + 1)) 0) := by
        rw [hf_on_Icc n₁ x₁ hl₁ hu₁.le, hf_on_Icc n₁ ((e ^ (n₁ + 1)) 0) (by
          rw [show (e ^ (n₁ + 1)) 0 = (e ^ n₁) (g 0) by rw [zpow_add_one, oiso_mul_apply, he_one]]
          exact (e ^ n₁).monotone hg0_pos.le) le_rfl]
        have htop_eq : (e ^ (-n₁)) ((e ^ (n₁ + 1)) 0) = g 0 := by
          rw [he_add, show -n₁ + (n₁ + 1) = 1 by omega, zpow_one, he_one]
        rw [htop_eq]
        refine (e ^ n₁).strictMono (hf₀_mono ?_ ⟨hg0_pos.le, le_refl _⟩ ?_)
        · exact ⟨by have := (e ^ (-n₁)).monotone hl₁; rwa [he_inv_apply] at this,
                 by have := (e ^ (-n₁)).strictMono hu₁; rw [htop_eq] at this; exact this.le⟩
        · have := (e ^ (-n₁)).strictMono hu₁; rwa [htop_eq] at this
      have hmid : f ((e ^ (n₁ + 1)) 0) ≤ f ((e ^ n₂) 0) := by
        have aux : ∀ d : ℕ, f ((e ^ (n₁ + 1)) 0) ≤ f ((e ^ (n₁ + 1 + d)) 0) := by
          intro d; induction d with
          | zero => simp
          | succ d ih =>
            refine ih.trans ?_
            set k : ℤ := n₁ + 1 + d
            have hkl : (e ^ k) 0 ≤ (e ^ (k + 1)) 0 := by
              rw [he_step_pos k 0]
              exact (e ^ k).monotone hg0_pos.le
            have hf1 := hf_on_Icc k ((e ^ k) 0) le_rfl hkl
            have hf2 := hf_on_Icc k ((e ^ (k + 1)) 0) hkl le_rfl
            rw [show n₁ + 1 + ↑(d + 1) = k + 1 by omega, hf1, hf2]
            have htop_eq : (e ^ (-k)) ((e ^ (k + 1)) 0) = g 0 := by
              rw [he_add, show -k + (k + 1) = 1 by omega, zpow_one, he_one]
            rw [he_inv_apply, htop_eq]
            exact (e ^ k).monotone (hf₀_mono.monotoneOn ⟨le_refl 0, hg0_pos.le⟩ ⟨hg0_pos.le, le_refl _⟩ hg0_pos.le)
        have h := aux (n₂ - (n₁ + 1)).toNat
        rwa [show n₁ + 1 + ((n₂ - (n₁ + 1)).toNat : ℤ) = n₂ by omega] at h
      have hf2_ge : f ((e ^ n₂) 0) ≤ f x₂ := by
        rw [hf_on_Icc n₂ _ le_rfl (by
          rw [show (e ^ (n₂ + 1)) 0 = (e ^ n₂) (g 0) by rw [zpow_add_one, oiso_mul_apply, he_one]]
          exact (e ^ n₂).monotone hg0_pos.le), hf_on_Icc n₂ x₂ hl₂ hu₂.le]
        rw [he_inv_apply]
        refine (e ^ n₂).monotone (hf₀_mono.monotoneOn ⟨le_refl 0, hg0_pos.le⟩ ?_ ?_)
        · exact ⟨by have := (e ^ (-n₂)).monotone hl₂; rwa [he_inv_apply] at this,
                 by have := (e ^ (-n₂)).strictMono hu₂
                    rw [he_add, show -n₂ + (n₂ + 1) = 1 by omega, zpow_one, he_one] at this; exact this.le⟩
        · have := (e ^ (-n₂)).monotone hl₂; rwa [he_inv_apply] at this
      linarith
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨n, hl, hu⟩ := hpart.1 x
    have hcont_Icc : ∀ k : ℤ, ContinuousOn f (Set.Icc ((e ^ k) 0) ((e ^ (k + 1)) 0)) := fun k => by
      have h1 : ContinuousOn (fun y => (e ^ k) (f₀ ((e ^ (-k)) y)))
          (Set.Icc ((e ^ k) 0) ((e ^ (k + 1)) 0)) := by
        refine (e ^ k).toHomeomorph.continuous.comp_continuousOn ?_
        refine hf₀_cont.comp (e ^ (-k)).toHomeomorph.continuous.continuousOn ?_
        intro y hy
        refine ⟨by have := (e ^ (-k)).monotone hy.1; rwa [he_inv_apply] at this,
                by have := (e ^ (-k)).monotone hy.2
                   rwa [he_add, show -k + (k + 1) = 1 by omega, zpow_one, he_one] at this⟩
      exact h1.congr fun y hy => hf_on_Icc k y hy.1 hy.2
    by_cases heq : x = (e ^ n) 0
    · subst heq
      have hL := hcont_Icc (n - 1)
      have hR := hcont_Icc n
      have hU := hL.union_of_isClosed hR isClosed_Icc isClosed_Icc
      have hunion : Set.Icc ((e ^ (n - 1)) 0) ((e ^ n) 0) ∪ Set.Icc ((e ^ n) 0) ((e ^ (n + 1)) 0) =
          Set.Icc ((e ^ (n - 1)) 0) ((e ^ (n + 1)) 0) := by
        have h1 : (e ^ (n - 1)) 0 ≤ (e ^ n) 0 := by
          have heq' : (e ^ n) 0 = (e ^ (n - 1)) (g 0) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega]
            rw [zpow_add_one, oiso_mul_apply, he_one]
          rw [heq']; exact (e ^ (n - 1)).monotone hg0_pos.le
        have h2 : (e ^ n) 0 ≤ (e ^ (n + 1)) 0 := by
          rw [he_step_pos n 0]
          exact (e ^ n).monotone hg0_pos.le
        exact Set.Icc_union_Icc_eq_Icc h1 h2
      rw [show (n - 1 + 1) = n by omega, hunion] at hU
      have hmem : (e ^ n) 0 ∈ Set.Ioo ((e ^ (n - 1)) 0) ((e ^ (n + 1)) 0) :=
        ⟨by have heq' : (e ^ n) 0 = (e ^ (n - 1)) (g 0) := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega]
              rw [zpow_add_one, oiso_mul_apply, he_one]
            rw [heq']; exact (e ^ (n - 1)).strictMono hg0_pos,
         by rw [he_step_pos n 0]
            exact (e ^ n).strictMono hg0_pos⟩
      exact (hU.continuousAt (Icc_mem_nhds hmem.1 hmem.2))
    · have hlt : (e ^ n) 0 < x := lt_of_le_of_ne hl (Ne.symm heq)
      exact (hcont_Icc n).continuousAt (Icc_mem_nhds hlt hu)
  exact ⟨f, ψ, hψ_cont, hψφ, hφψ, hf_at, hf_sq, hf_mono, hf_cont⟩

/-! ### Part 8: `C⁰` fixed-point-free strictly increasing diffeomorphism -/

private lemma part8_pos (g : ℝ → ℝ) (hc : Continuous g) (hm : StrictMono g)
    (hbot : Tendsto g atBot atBot) (htop : Tendsto g atTop atTop) (hgt : ∀ x, x < g x) :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ ∀ x, f (f x) = g x := by
  have hg0 : 0 < g 0 := hgt 0
  let m : ℝ := g 0 / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  let φ : ℝ → ℝ := fun t => m + t
  obtain ⟨f, _, _, _, _, _, hsq, hmono, hcont⟩ :=
    build_sqrt_from_phi hc hm hgt hbot htop φ (by fun_prop)
      (fun a _ b _ h => by dsimp only [φ]; linarith)
      (by dsimp only [φ]; ring)
      (by dsimp only [φ, m]; ring)
  exact ⟨f, hcont, hmono, hsq⟩

private lemma tendsto_atBot_atTop_of_sq {h k : ℝ → ℝ} (hm : StrictMono h)
    (hsq : ∀ x, h (h x) = k x) (hgt : ∀ x, x < k x) (hbot : Tendsto k atBot atBot) :
    Tendsto h atBot atBot ∧ Tendsto h atTop atTop := by
  have hh_gt : ∀ x, x < h x := fun x => by
    by_contra hle; push Not at hle
    linarith [hm.monotone hle, hsq x, hgt x]
  refine ⟨?_, ?_⟩
  · rw [Filter.tendsto_atBot]; intro b
    filter_upwards [hbot.eventually (eventually_le_atBot b)] with x hx
    linarith [hh_gt (h x), hsq x]
  · rw [Filter.tendsto_atTop]; intro b
    filter_upwards [eventually_ge_atTop b] with x hx
    linarith [hh_gt x]

private lemma part8 (g : ℝ → ℝ) (hc : Continuous g) (hm : StrictMono g)
    (hbot : Tendsto g atBot atBot) (htop : Tendsto g atTop atTop)
    (hfp : (∀ x, x < g x) ∨ (∀ x, g x < x)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ ∀ x, f (f x) = g x := by
  rcases hfp with hgt | hlt
  · exact part8_pos g hc hm hbot htop hgt
  · let e : ℝ ≃o ℝ := ⟨Equiv.ofBijective g (homeo_of_strictMono_tendsto hc hm hbot htop), hm.le_iff_le⟩
    have hgt' : ∀ y, y < e.symm y := fun y => by
      have := hlt (e.symm y)
      rwa [show g (e.symm y) = e (e.symm y) from rfl, e.apply_symm_apply] at this
    have hc' : Continuous (e.symm : ℝ → ℝ) := e.toHomeomorph.symm.continuous
    have hm' : StrictMono (e.symm : ℝ → ℝ) := e.symm.strictMono
    have hbot' : Tendsto (e.symm : ℝ → ℝ) atBot atBot := by
      rw [Filter.tendsto_atBot]; intro b
      filter_upwards [eventually_le_atBot (e b)] with y hy
      simpa using e.symm.monotone hy
    have htop' : Tendsto (e.symm : ℝ → ℝ) atTop atTop := by
      rw [Filter.tendsto_atTop]; intro b
      filter_upwards [eventually_ge_atTop (e b)] with y hy
      simpa using e.symm.monotone hy
    obtain ⟨h, hhc, hhm, hhsq⟩ := part8_pos e.symm hc' hm' hbot' htop' hgt'
    obtain ⟨hh_bot, hh_top⟩ := tendsto_atBot_atTop_of_sq hhm hhsq hgt' hbot'
    let he : ℝ ≃o ℝ := ⟨Equiv.ofBijective h (homeo_of_strictMono_tendsto hhc hhm hh_bot hh_top), hhm.le_iff_le⟩
    refine ⟨he.symm, he.toHomeomorph.symm.continuous, he.symm.strictMono, fun x => ?_⟩
    apply he.injective; apply he.injective
    simp only [he.apply_symm_apply]
    change x = h (h (g x))
    rw [hhsq]; change x = e.symm (e x); exact (e.symm_apply_apply x).symm

/-! ### Part 10: `C¹` fixed-point-free diffeomorphism -/

private lemma part10_pos (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hdg : ∀ x, 0 < deriv g x)
    (hbot : Tendsto g atBot atBot) (htop : Tendsto g atTop atTop) (hgt : ∀ x, x < g x) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ StrictMono f ∧ (∀ x, 0 < deriv f x) ∧ ∀ x, f (f x) = g x := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg_dcont : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hm_g : StrictMono g := strictMono_of_deriv_pos hdg
  have hc_g : Continuous g := hg.continuous
  have hg0 : 0 < g 0 := hgt 0
  let m : ℝ := g 0 / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  let d : ℝ := deriv g 0
  have hd_pos : 0 < d := hdg 0
  let δ : ℝ := min (m / 3) (m / (1 + d))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hm_pos (by linarith))
  have hδ_le1 : δ ≤ m / 3 := min_le_left _ _
  have hδ_le2 : (1 + d) * δ ≤ m := by
    have := (le_div_iff₀ (by linarith : 0 < 1 + d)).mp (min_le_right (m / 3) (m / (1 + d)))
    linarith
  let c : ℝ := (m - (1 + d) * δ / 2) * 6 / m ^ 3
  have hc_pos : 0 < c := div_pos (by nlinarith) (pow_pos hm_pos 3)
  let ρ : ℝ → ℝ := fun t =>
    max 0 (1 - t / δ) + d * max 0 (1 - (m - t) / δ) + c * (t * (m - t))
  have hρ_cont : Continuous ρ := by fun_prop
  have hρ_0 : ρ 0 = 1 := by
    have h1 : 1 - m / δ ≤ 0 := by
      have : 3 * δ ≤ m := by linarith
      have : 1 ≤ m / δ := (one_le_div hδ_pos).mpr (by linarith)
      linarith
    simp [ρ, max_eq_left h1]
  have hρ_m : ρ m = d := by
    have h1 : 1 - m / δ ≤ 0 := by
      have : 1 ≤ m / δ := (one_le_div hδ_pos).mpr (by linarith)
      linarith
    simp [ρ, max_eq_left h1]
  have hρ_pos : ∀ t ∈ Set.Icc 0 m, 0 < ρ t := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0; rw [hρ_0]; norm_num
    · by_cases h1 : t = m
      · subst h1; rw [hρ_m]; exact hd_pos
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
        have htm : 0 < m - t := sub_pos.mpr (lt_of_le_of_ne ht.2 h1)
        have : 0 ≤ max 0 (1 - t / δ) := le_max_left _ _
        have : 0 ≤ d * max 0 (1 - (m - t) / δ) := mul_nonneg hd_pos.le (le_max_left _ _)
        have : 0 < c * (t * (m - t)) := mul_pos hc_pos (mul_pos htp htm)
        dsimp only [ρ]; linarith
  -- Exact integral of ρ on [0, m] equals m
  have hint_tri : ∫ t in (0 : ℝ)..m, max 0 (1 - t / δ) = δ / 2 := by
    have htc : Continuous (fun t : ℝ => max 0 (1 - t / δ)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (htc.intervalIntegrable 0 δ) (htc.intervalIntegrable δ m)]
    have h1 : ∫ t in (0 : ℝ)..δ, max 0 (1 - t / δ) = ∫ t in (0 : ℝ)..δ, (1 - t / δ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hδ_pos.le] at ht
        exact max_eq_right (sub_nonneg.mpr ((div_le_one hδ_pos).mpr ht.2))
    have h2 : ∫ t in δ..m, max 0 (1 - t / δ) = ∫ t in δ..m, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le (by linarith : δ ≤ m)] at ht
        exact max_eq_left (sub_nonpos.mpr ((one_le_div hδ_pos).mpr ht.1))
    rw [h1, h2, intervalIntegral.integral_zero, add_zero]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun s => s - s ^ 2 / (2 * δ)) (1 - t / δ) t := by
      intro t _
      have h1 := (hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const (2 * δ)))
      have h2 : (1 : ℝ) - (↑(2 : ℕ) * t ^ (2 - 1)) / (2 * δ) = 1 - t / δ := by
        push_cast; norm_num; field_simp [hδ_pos.ne']
      rwa [h2] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun t => 1 - t / δ).intervalIntegrable 0 δ)]
    field_simp [hδ_pos.ne']; ring
  have hint_tri2 : ∫ t in (0 : ℝ)..m, max 0 (1 - (m - t) / δ) = δ / 2 := by
    have := intervalIntegral.integral_comp_sub_left (fun s => max 0 (1 - s / δ)) m (a := 0) (b := m)
    simp only [sub_zero, sub_self] at this
    rw [this, hint_tri]
  have hint_quad : ∫ t in (0 : ℝ)..m, t * (m - t) = m ^ 3 / 6 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) m,
        HasDerivAt (fun s => m * s ^ 2 / 2 - s ^ 3 / 3) (t * (m - t)) t := by
      intro t _
      have h1 := (((hasDerivAt_pow 2 t).const_mul m).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3)
      have h2 : m * (↑(2 : ℕ) * t ^ (2 - 1)) / 2 - (↑(3 : ℕ) * t ^ (3 - 1)) / 3 = t * (m - t) := by
        norm_num; ring
      rwa [h2] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun t => t * (m - t)).intervalIntegrable 0 m)]
    ring
  have hint_ρ : ∫ t in (0 : ℝ)..m, ρ t = m := by
    have hc1 : Continuous (fun t => max 0 (1 - t / δ)) := by fun_prop
    have hc2 : Continuous (fun t => d * max 0 (1 - (m - t) / δ)) := by fun_prop
    have hc3 : Continuous (fun t => c * (t * (m - t))) := by fun_prop
    dsimp only [ρ]
    rw [intervalIntegral.integral_add (f := fun t => max 0 (1 - t / δ) + d * max 0 (1 - (m - t) / δ))
          (g := fun t => c * (t * (m - t)))
          ((hc1.add hc2).intervalIntegrable 0 m) (hc3.intervalIntegrable 0 m),
        intervalIntegral.integral_add (f := fun t => max 0 (1 - t / δ))
          (g := fun t => d * max 0 (1 - (m - t) / δ))
          (hc1.intervalIntegrable 0 m) (hc2.intervalIntegrable 0 m),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hint_tri, hint_tri2, hint_quad]
    dsimp only [c]; field_simp [hm_pos.ne']; ring
  let φ : ℝ → ℝ := fun t => m + ∫ s in (0 : ℝ)..t, ρ s
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (ρ t) t := fun t => by
    have h := intervalIntegral.integral_hasDerivAt_right (hρ_cont.intervalIntegrable 0 t)
      (hρ_cont.stronglyMeasurableAtFilter _ _) hρ_cont.continuousAt
    simpa [φ] using h.const_add m
  have hφ_0 : φ 0 = m := by simp [φ]
  have hφ_m : φ m = g 0 := by simp only [φ, hint_ρ, m]; ring
  have hφ_cont : Continuous φ := Differentiable.continuous fun t => (hφ_deriv t).differentiableAt
  have hφ_mono : StrictMonoOn φ (Set.Icc 0 m) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 m) hφ_cont.continuousOn fun t ht => by
      rw [(hφ_deriv t).deriv]
      exact hρ_pos t (interior_subset ht)
  obtain ⟨f, ψ, hψ_cont, hψφ, hφψ, hf_at, hf_sq, hf_mono, hf_cont⟩ :=
    build_sqrt_from_phi hc_g hm_g hgt hbot htop φ hφ_cont.continuousOn hφ_mono hφ_0 hφ_m
  let e : ℝ ≃o ℝ := ⟨Equiv.ofBijective g (homeo_of_strictMono_tendsto hc_g hm_g hbot htop), hm_g.le_iff_le⟩
  have he_one : ∀ x : ℝ, e x = g x := fun _ => rfl
  have he_inv_one : ∀ x : ℝ, e⁻¹ x = e.symm x := fun _ => rfl
  have he_step_pos : ∀ (n : ℤ) (x : ℝ), (e ^ (n + 1)) x = (e ^ n) (g x) := fun n x => by
    rw [zpow_add_one, oiso_mul_apply, he_one]
  have he_step_left : ∀ (n : ℤ) (x : ℝ), (e ^ (1 + n)) x = g ((e ^ n) x) := fun n x => by
    rw [zpow_add, zpow_one, oiso_mul_apply, he_one]
  have he_step_neg_left : ∀ (n : ℤ) (x : ℝ), (e ^ (-1 + n)) x = e.symm ((e ^ n) x) := fun n x => by
    rw [zpow_add, zpow_neg_one, oiso_mul_apply, he_inv_one]
  have he_step_pred : ∀ (n : ℤ), (e ^ n) 0 = (e ^ (n - 1)) (g 0) := fun n => by
    have := he_step_pos (n - 1) 0
    rwa [show n - 1 + 1 = n by omega] at this
  have hpart := orbit_partition hc_g hm_g hgt hbot htop
  -- Compute derivative of e^n and f on all of ℝ, matching at every boundary!
  have he_diff : ∀ n : ℤ, Differentiable ℝ (e ^ n : ℝ ≃o ℝ) := by
    have hpos_d : ∀ k : ℕ, Differentiable ℝ (e ^ (k : ℤ) : ℝ ≃o ℝ) := fun k => by
      induction k with
      | zero => exact differentiable_id
      | succ k ih =>
        have heq : ((e ^ ((k + 1 : ℕ) : ℤ) : ℝ ≃o ℝ) : ℝ → ℝ) = g ∘ (e ^ (k : ℤ)) := funext fun x => by
          rw [show ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by omega]; exact he_step_left (k : ℤ) _
        rw [heq]; exact hg_diff.comp ih
    have hinv_d : Differentiable ℝ (e.symm : ℝ → ℝ) := fun y =>
      (HasDerivAt.of_local_left_inverse e.toHomeomorph.symm.continuous.continuousAt
        (hg_diff (e.symm y)).hasDerivAt (hdg (e.symm y)).ne'
        (Eventually.of_forall fun z => e.apply_symm_apply z)).differentiableAt
    have hneg_d : ∀ k : ℕ, Differentiable ℝ (e ^ (-(k : ℤ)) : ℝ ≃o ℝ) := fun k => by
      induction k with
      | zero => exact differentiable_id
      | succ k ih =>
        have heq : ((e ^ (-((k + 1 : ℕ) : ℤ)) : ℝ ≃o ℝ) : ℝ → ℝ) = e.symm ∘ (e ^ (-(k : ℤ))) := funext fun x => by
          rw [show -((k + 1 : ℕ) : ℤ) = -1 + -(k : ℤ) by omega]; exact he_step_neg_left (-(k : ℤ)) _
        rw [heq]; exact hinv_d.comp ih
    intro n
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn; exact hpos_d k
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      rw [show n = -(k : ℤ) by omega]; exact hneg_d k
  have he_dpos : ∀ n : ℤ, ∀ x : ℝ, 0 < deriv (e ^ n : ℝ ≃o ℝ) x := by
    have hinv_pos : ∀ y : ℝ, deriv (e.symm : ℝ → ℝ) y = (deriv g (e.symm y))⁻¹ := fun y =>
      (HasDerivAt.of_local_left_inverse e.toHomeomorph.symm.continuous.continuousAt
        (hg_diff (e.symm y)).hasDerivAt (hdg (e.symm y)).ne'
        (Eventually.of_forall fun z => e.apply_symm_apply z)).deriv
    have hpos_p : ∀ k : ℕ, ∀ x, 0 < deriv (e ^ (k : ℤ) : ℝ ≃o ℝ) x := fun k => by
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have heq : ((e ^ ((k + 1 : ℕ) : ℤ) : ℝ ≃o ℝ) : ℝ → ℝ) = g ∘ (e ^ (k : ℤ)) := funext fun y => by
          rw [show ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by omega]; exact he_step_left (k : ℤ) _
        rw [heq, deriv_comp x (hg_diff _) (he_diff (k : ℤ) x)]
        exact mul_pos (hdg _) (ih x)
    have hneg_p : ∀ k : ℕ, ∀ x, 0 < deriv (e ^ (-(k : ℤ)) : ℝ ≃o ℝ) x := fun k => by
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have heq : ((e ^ (-((k + 1 : ℕ) : ℤ)) : ℝ ≃o ℝ) : ℝ → ℝ) = e.symm ∘ (e ^ (-(k : ℤ))) := funext fun y => by
          rw [show -((k + 1 : ℕ) : ℤ) = -1 + -(k : ℤ) by omega]; exact he_step_neg_left (-(k : ℤ)) _
        have hinv_diff : Differentiable ℝ (e.symm : ℝ → ℝ) := fun y =>
          (HasDerivAt.of_local_left_inverse e.toHomeomorph.symm.continuous.continuousAt
            (hg_diff (e.symm y)).hasDerivAt (hdg (e.symm y)).ne'
            (Eventually.of_forall fun z => e.apply_symm_apply z)).differentiableAt
        rw [heq, deriv_comp x (hinv_diff _) (he_diff (-(k : ℤ)) x), hinv_pos]
        exact mul_pos (inv_pos.mpr (hdg _)) (ih x)
    intro n
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn; exact hpos_p k
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      rw [show n = -(k : ℤ) by omega]; exact hneg_p k
  have he_dcont : ∀ n : ℤ, Continuous (deriv (e ^ n : ℝ ≃o ℝ)) := by
    have hinv_diff : Differentiable ℝ (e.symm : ℝ → ℝ) := fun y =>
      (HasDerivAt.of_local_left_inverse e.toHomeomorph.symm.continuous.continuousAt
        (hg_diff (e.symm y)).hasDerivAt (hdg (e.symm y)).ne'
        (Eventually.of_forall fun z => e.apply_symm_apply z)).differentiableAt
    have hinv_dcont : Continuous (deriv (e.symm : ℝ → ℝ)) := by
      have heq : deriv (e.symm : ℝ → ℝ) = fun y => (deriv g (e.symm y))⁻¹ := funext fun y =>
        (HasDerivAt.of_local_left_inverse e.toHomeomorph.symm.continuous.continuousAt
          (hg_diff (e.symm y)).hasDerivAt (hdg (e.symm y)).ne'
          (Eventually.of_forall fun z => e.apply_symm_apply z)).deriv
      rw [heq]; exact (hg_dcont.comp e.toHomeomorph.symm.continuous).inv₀ (fun y => (hdg _).ne')
    have hpos_c : ∀ k : ℕ, Continuous (deriv (e ^ (k : ℤ) : ℝ ≃o ℝ)) := fun k => by
      induction k with
      | zero => simpa using continuous_const
      | succ k ih =>
        have heq : deriv ((e ^ ((k + 1 : ℕ) : ℤ) : ℝ ≃o ℝ) : ℝ → ℝ) =
            fun x => deriv g ((e ^ (k : ℤ)) x) * deriv (e ^ (k : ℤ) : ℝ ≃o ℝ) x := funext fun x => by
          have hf' : ((e ^ ((k + 1 : ℕ) : ℤ) : ℝ ≃o ℝ) : ℝ → ℝ) = g ∘ (e ^ (k : ℤ)) := funext fun y => by
            rw [show ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by omega]; exact he_step_left (k : ℤ) _
          rw [hf', deriv_comp x (hg_diff _) (he_diff (k : ℤ) x)]
        rw [heq]; exact (hg_dcont.comp (e ^ (k : ℤ)).toHomeomorph.continuous).mul ih
    have hneg_c : ∀ k : ℕ, Continuous (deriv (e ^ (-(k : ℤ)) : ℝ ≃o ℝ)) := fun k => by
      induction k with
      | zero => simpa using continuous_const
      | succ k ih =>
        have heq : deriv ((e ^ (-((k + 1 : ℕ) : ℤ)) : ℝ ≃o ℝ) : ℝ → ℝ) =
            fun x => deriv (e.symm : ℝ → ℝ) ((e ^ (-(k : ℤ))) x) * deriv (e ^ (-(k : ℤ)) : ℝ ≃o ℝ) x :=
          funext fun x => by
            have hf' : ((e ^ (-((k + 1 : ℕ) : ℤ)) : ℝ ≃o ℝ) : ℝ → ℝ) = e.symm ∘ (e ^ (-(k : ℤ))) := funext fun y => by
              rw [show -((k + 1 : ℕ) : ℤ) = -1 + -(k : ℤ) by omega]; exact he_step_neg_left (-(k : ℤ)) _
            rw [hf', deriv_comp x (hinv_diff _) (he_diff (-(k : ℤ)) x)]
        rw [heq]; exact (hinv_dcont.comp (e ^ (-(k : ℤ))).toHomeomorph.continuous).mul ih
    intro n
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn; exact hpos_c k
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      rw [show n = -(k : ℤ) by omega]; exact hneg_c k
  -- Extend ρ to a strictly positive continuous function ρ_ext on all of ℝ so φ_ext is a global C¹ diffeomorphism!
  have hψ_hasDeriv : ∀ u ∈ Set.Icc m (g 0),
      HasDerivWithinAt ψ (ρ (ψ u))⁻¹ (Set.Icc m (g 0)) u := by
    let ρ_ext : ℝ → ℝ := fun t => if t ≤ 0 then 1 else if m ≤ t then d else ρ t
    have hρe_cont : Continuous ρ_ext := by
      rw [continuous_iff_continuousAt]; intro t
      have h1 : ContinuousOn ρ_ext (Set.Iic 0) :=
        continuous_const.continuousOn.congr fun s hs => by
          dsimp only [ρ_ext]; exact if_pos (Set.mem_Iic.mp hs)
      have h2 : ContinuousOn ρ_ext (Set.Icc 0 m) :=
        hρ_cont.continuousOn.congr fun s hs => by
          by_cases h0 : s ≤ 0
          · have : s = 0 := le_antisymm h0 hs.1; subst this; simp [ρ_ext, hρ_0]
          · by_cases hm' : m ≤ s
            · have : s = m := le_antisymm hs.2 hm'; subst this; simp [ρ_ext, not_le.mpr hm_pos, hρ_m]
            · simp [ρ_ext, h0, hm']
      have h3 : ContinuousOn ρ_ext (Set.Ici m) :=
        continuous_const.continuousOn.congr fun s hs => by
          have h0 : ¬ s ≤ 0 := not_le.mpr (lt_of_lt_of_le hm_pos hs)
          have hm' : m ≤ s := hs
          dsimp only [ρ_ext]; rw [if_neg h0, if_pos hm']
      have h12 : ContinuousOn ρ_ext (Set.Iic m) := by
        rw [show Set.Iic m = Set.Iic 0 ∪ Set.Icc 0 m from by
          ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
          constructor
          · intro h; by_cases hs : s ≤ 0; exact Or.inl hs; exact Or.inr ⟨(not_le.mp hs).le, h⟩
          · rintro (h | h); linarith; exact h.2]
        exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
      have hall : ContinuousOn ρ_ext Set.univ := by
        rw [show (Set.univ : Set ℝ) = Set.Iic m ∪ Set.Ici m from by
          ext s; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]; exact le_total s m]
        exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici
      exact hall.continuousAt Filter.univ_mem
    have hρe_pos : ∀ t : ℝ, 0 < ρ_ext t := fun t => by
      dsimp only [ρ_ext]; split_ifs with h0 hm'
      · norm_num
      · exact hd_pos
      · exact hρ_pos t ⟨(not_le.mp h0).le, (not_le.mp hm').le⟩
    have hρe_eq : ∀ t ∈ Set.Icc 0 m, ρ_ext t = ρ t := fun t ht => by
      by_cases h0 : t ≤ 0
      · have : t = 0 := le_antisymm h0 ht.1; subst this; simp [ρ_ext, hρ_0]
      · by_cases hm' : m ≤ t
        · have : t = m := le_antisymm ht.2 hm'; subst this; simp [ρ_ext, not_le.mpr hm_pos, hρ_m]
        · simp [ρ_ext, h0, hm']
    let φ_ext : ℝ → ℝ := fun t => m + ∫ s in (0 : ℝ)..t, ρ_ext s
    have hφe_deriv : ∀ t : ℝ, HasDerivAt φ_ext (ρ_ext t) t := fun t => by
      simpa [φ_ext] using (intervalIntegral.integral_hasDerivAt_right (hρe_cont.intervalIntegrable 0 t)
        (hρe_cont.stronglyMeasurableAtFilter _ _) hρe_cont.continuousAt).const_add m
    have hφe_mono : StrictMono φ_ext :=
      strictMono_of_deriv_pos fun t => by rw [(hφe_deriv t).deriv]; exact hρe_pos t
    have hφe_cont : Continuous φ_ext := Differentiable.continuous fun t => (hφe_deriv t).differentiableAt
    have hφe_eq : ∀ t ∈ Set.Icc 0 m, φ_ext t = φ t := fun t ht => by
      dsimp only [φ_ext, φ]; congr 1
      exact intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le ht.1] at hs; exact hρe_eq s ⟨hs.1, hs.2.trans ht.2⟩
    have hφe_bot : Tendsto φ_ext atBot atBot := by
      rw [Filter.tendsto_atBot]; intro b
      filter_upwards [eventually_le_atBot (min 0 (b - m))] with t ht
      have ht0 : t ≤ 0 := ht.trans (min_le_left _ _)
      have htb : t ≤ b - m := ht.trans (min_le_right _ _)
      have hval : φ_ext t = m + t := by
        dsimp only [φ_ext]
        rw [intervalIntegral.integral_symm,
            intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => by
              rw [Set.uIcc_of_le ht0] at hs; simp [ρ_ext, hs.2],
            intervalIntegral.integral_const]; simp
      linarith
    have hφe_top : Tendsto φ_ext atTop atTop := by
      rw [Filter.tendsto_atTop]; intro b
      filter_upwards [eventually_ge_atTop (max m (m + (b - g 0) / d))] with t ht
      have htm : m ≤ t := (le_max_left _ _).trans ht
      have htb : m + (b - g 0) / d ≤ t := (le_max_right _ _).trans ht
      have hval : φ_ext t = g 0 + d * (t - m) := by
        dsimp only [φ_ext]
        rw [← intervalIntegral.integral_add_adjacent_intervals
              (hρe_cont.intervalIntegrable 0 m) (hρe_cont.intervalIntegrable m t),
            intervalIntegral.integral_congr (g := ρ) fun s hs => by
              rw [Set.uIcc_of_le hm_pos.le] at hs; exact hρe_eq s hs,
            hint_ρ,
            intervalIntegral.integral_congr (g := fun _ => d) fun s hs => by
              rw [Set.uIcc_of_le htm] at hs
              have : ¬ s ≤ 0 := not_le.mpr (lt_of_lt_of_le hm_pos hs.1)
              simp [ρ_ext, this, hs.1],
            intervalIntegral.integral_const]
        simp only [smul_eq_mul, m]; ring
      have : b - g 0 ≤ d * (t - m) := by
        have := (div_le_iff₀ hd_pos).mp (show (b - g 0) / d ≤ t - m by linarith)
        linarith
      linarith
    let φe : ℝ ≃o ℝ := ⟨Equiv.ofBijective φ_ext (homeo_of_strictMono_tendsto hφe_cont hφe_mono hφe_bot hφe_top),
      hφe_mono.le_iff_le⟩
    have hψ_eq_symm : ∀ v ∈ Set.Icc m (g 0), ψ v = φe.symm v := fun v hv => by
      have h0 : φe 0 = m := by
        change φ_ext 0 = m; rw [hφe_eq 0 ⟨le_refl 0, hm_pos.le⟩, hφ_0]
      have hm_eq : φe m = g 0 := by
        change φ_ext m = g 0; rw [hφe_eq m ⟨hm_pos.le, le_refl m⟩, hφ_m]
      have hmem : φe.symm v ∈ Set.Icc 0 m :=
        ⟨by have := φe.symm.monotone (h0 ▸ hv.1); simpa using this,
         by have := φe.symm.monotone (hm_eq ▸ hv.2); simpa using this⟩
      have hfv : φ (φe.symm v) = v := by
        rw [← hφe_eq _ hmem]; exact φe.apply_symm_apply v
      have := hψφ _ hmem; rwa [hfv] at this
    intro u hu
    have hψu : ψ u ∈ Set.Icc 0 m := by
      have h0 : φe 0 = m := by
        change φ_ext 0 = m; rw [hφe_eq 0 ⟨le_refl 0, hm_pos.le⟩, hφ_0]
      have hm_eq : φe m = g 0 := by
        change φ_ext m = g 0; rw [hφe_eq m ⟨hm_pos.le, le_refl m⟩, hφ_m]
      rw [hψ_eq_symm u hu]
      exact ⟨by have := φe.symm.monotone (h0 ▸ hu.1); simpa using this,
             by have := φe.symm.monotone (hm_eq ▸ hu.2); simpa using this⟩
    have hd_symm : HasDerivAt (φe.symm : ℝ → ℝ) (ρ_ext (φe.symm u))⁻¹ u :=
      HasDerivAt.of_local_left_inverse φe.toHomeomorph.symm.continuous.continuousAt
        (hφe_deriv (φe.symm u)) (hρe_pos _).ne'
        (Eventually.of_forall fun v => φe.apply_symm_apply v)
    rw [← hψ_eq_symm u hu, hρe_eq (ψ u) hψu] at hd_symm
    exact hd_symm.hasDerivWithinAt.congr (fun v hv => hψ_eq_symm v hv) (hψ_eq_symm u hu)
  -- Build explicit continuous positive derivative function f' on ℝ
  let f₀' : ℝ → ℝ := fun u => if u < m then ρ u else deriv g (ψ u) / ρ (ψ u)
  have hf₀'_pos : ∀ u ∈ Set.Icc 0 (g 0), 0 < f₀' u := by
    intro u hu
    by_cases hlt : u < m
    · simp only [f₀', if_pos hlt]; exact hρ_pos u ⟨hu.1, hlt.le⟩
    · simp only [f₀', if_neg hlt]
      have hψu : ψ u ∈ Set.Icc 0 m := by
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hm_pos.le hφ_cont.continuousOn
          (by rw [hφ_0, hφ_m]; exact ⟨not_lt.mp hlt, hu.2⟩)
        rwa [← hft, hψφ t ht]
      exact div_pos (hdg _) (hρ_pos _ hψu)
  have hf₀'_0 : f₀' 0 = 1 := by simp [f₀', hm_pos, hρ_0]
  have hf₀'_m : f₀' m = d := by
    have hψm : ψ m = 0 := by rw [← hφ_0, hψφ 0 ⟨le_refl 0, hm_pos.le⟩]
    simp [f₀', hψm, hρ_0, d]
  have hf₀'_g0 : f₀' (g 0) = deriv g m / d := by
    have hψg : ψ (g 0) = m := by rw [← hφ_m, hψφ m ⟨hm_pos.le, le_refl m⟩]
    simp [f₀', not_lt.mpr (show m ≤ g 0 by dsimp only [m]; linarith), hψg, hρ_m]
  have hf₀'_cont : ContinuousOn f₀' (Set.Icc 0 (g 0)) := by
    have hL : ContinuousOn f₀' (Set.Icc 0 m) :=
      hρ_cont.continuousOn.congr fun u hu => by
        by_cases hlt : u < m
        · simp [f₀', hlt]
        · have : u = m := le_antisymm hu.2 (not_lt.mp hlt)
          subst this; rw [hf₀'_m, hρ_m]
    have hR : ContinuousOn f₀' (Set.Icc m (g 0)) :=
      ((hg_dcont.comp_continuousOn hψ_cont).div (hρ_cont.comp_continuousOn hψ_cont) (fun u hu => by
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hm_pos.le hφ_cont.continuousOn
          (by rw [hφ_0, hφ_m]; exact hu)
        have h1 : ψ u = t := by have := hψφ t ht; rwa [hft] at this
        dsimp only [Function.comp_apply]; rw [h1]; exact (hρ_pos t ht).ne')).congr fun u hu => by
          dsimp only [f₀', Function.comp_apply, Pi.div_apply]; rw [if_neg (not_lt.mpr hu.1)]
    rw [show Set.Icc 0 (g 0) = Set.Icc 0 m ∪ Set.Icc m (g 0) from
      (Set.Icc_union_Icc_eq_Icc hm_pos.le (by dsimp only [m]; linarith)).symm]
    exact hL.union_of_isClosed hR isClosed_Icc isClosed_Icc
  let f₀ : ℝ → ℝ := fun u => if u < m then φ u else g (ψ u)
  let f' : ℝ → ℝ := fun x =>
    let n := Classical.choose (hpart.1 x)
    deriv (e ^ n : ℝ ≃o ℝ) (f₀ ((e ^ (-n)) x)) * f₀' ((e ^ (-n)) x) * deriv (e ^ (-n) : ℝ ≃o ℝ) x
  have hf_eq : ∀ x : ℝ, ∀ n : ℤ, (e ^ n) 0 ≤ x → x < (e ^ (n + 1)) 0 →
      f x = (e ^ n) (f₀ ((e ^ (-n)) x)) := hf_at
  have hf₀_hasDerivWithin : ∀ u ∈ Set.Icc 0 (g 0),
      HasDerivWithinAt f₀ (f₀' u) (Set.Icc 0 (g 0)) u := by
    intro u hu
    have hL : ∀ u ∈ Set.Icc 0 m, HasDerivWithinAt f₀ (ρ u) (Set.Icc 0 m) u := fun u hu => by
      refine (hφ_deriv u).hasDerivWithinAt.congr (fun v hv => ?_) ?_
      · by_cases hlt : v < m
        · simp [f₀, hlt]
        · have : v = m := le_antisymm hv.2 (not_lt.mp hlt)
          subst this; dsimp only [f₀]; rw [if_neg (lt_irrefl _)]
          have hψm : ψ m = 0 := by have := hψφ 0 ⟨le_refl 0, hm_pos.le⟩; rwa [hφ_0] at this
          rw [hψm, hφ_m]
      · by_cases hlt : u < m
        · simp [f₀, hlt]
        · have : u = m := le_antisymm hu.2 (not_lt.mp hlt)
          subst this; dsimp only [f₀]; rw [if_neg (lt_irrefl _)]
          have hψm : ψ m = 0 := by have := hψφ 0 ⟨le_refl 0, hm_pos.le⟩; rwa [hφ_0] at this
          rw [hψm, hφ_m]
    have hR : ∀ u ∈ Set.Icc m (g 0),
        HasDerivWithinAt f₀ (deriv g (ψ u) / ρ (ψ u)) (Set.Icc m (g 0)) u := fun u hu => by
      have hc1 : HasDerivWithinAt (g ∘ ψ) (deriv g (ψ u) * (ρ (ψ u))⁻¹) (Set.Icc m (g 0)) u :=
        (hg_diff (ψ u)).hasDerivAt.comp_hasDerivWithinAt u (hψ_hasDeriv u hu)
      rw [← div_eq_mul_inv] at hc1
      exact hc1.congr (fun v hv => by simp [f₀, not_lt.mpr hv.1]) (by simp [f₀, not_lt.mpr hu.1])
    by_cases hlt : u < m
    · simp only [f₀', if_pos hlt]
      have hmem : Set.Icc 0 m ∈ nhdsWithin u (Set.Icc 0 (g 0)) :=
        Filter.mem_of_superset (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt))
          self_mem_nhdsWithin) fun v hv => ⟨hv.2.1, hv.1⟩
      exact ((hL u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem).mono Set.Subset.rfl
    · by_cases heq : u = m
      · subst heq
        rw [hf₀'_m]
        have h1 : HasDerivWithinAt f₀ d (Set.Icc 0 m) m := by
          have := hL m ⟨hm_pos.le, le_refl m⟩; rwa [hρ_m] at this
        have h2 : HasDerivWithinAt f₀ d (Set.Icc m (g 0)) m := by
          have := hR m ⟨le_refl m, by dsimp only [m]; linarith⟩
          have hψm : ψ m = 0 := by rw [← hφ_0, hψφ 0 ⟨le_refl 0, hm_pos.le⟩]
          simpa [hψm, hρ_0, d] using this
        rw [show Set.Icc 0 (g 0) = Set.Icc 0 m ∪ Set.Icc m (g 0) from
          (Set.Icc_union_Icc_eq_Icc hm_pos.le (by dsimp only [m]; linarith)).symm]
        exact h1.union h2
      · have hgt_m : m < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        simp only [f₀', if_neg hlt]
        have hmem : Set.Icc m (g 0) ∈ nhdsWithin u (Set.Icc 0 (g 0)) :=
          Filter.mem_of_superset (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hgt_m))
            self_mem_nhdsWithin) fun v hv => ⟨hv.1, hv.2.2⟩
        exact (hR u ⟨hgt_m.le, hu.2⟩).mono_of_mem_nhdsWithin hmem
  have hf_on_Icc_d : ∀ (n : ℤ) (x : ℝ), (e ^ n) 0 ≤ x → x ≤ (e ^ (n + 1)) 0 →
      f x = (e ^ n) (f₀ ((e ^ (-n)) x)) := by
    intro n x hl hu
    rcases lt_or_eq_of_le hu with hlt | heq
    · exact hf_eq x n hl hlt
    · rw [heq, hf_eq ((e ^ (n + 1)) 0) (n + 1) le_rfl (by
        rw [he_step_pos (n + 1) 0]
        exact (e ^ (n + 1)).strictMono hg0)]
      have h1 : (e ^ (-(n + 1))) ((e ^ (n + 1)) 0) = 0 := by rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
      have h2 : (e ^ (-n)) ((e ^ (n + 1)) 0) = g 0 := by
        rw [he_step_pos n 0]
        rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
      rw [h1, h2]
      have hf00 : f₀ 0 = m := by simp [f₀, hm_pos, hφ_0]
      have hf0g : f₀ (g 0) = g m := by
        have hψg : ψ (g 0) = m := by have := hψφ m ⟨hm_pos.le, le_refl m⟩; rwa [hφ_m] at this
        simp [f₀, not_lt.mpr (show m ≤ g 0 by dsimp only [m]; linarith), hψg]
      rw [hf00, hf0g]; change (e ^ (n + 1)) m = (e ^ n) (e m); rw [zpow_add_one, oiso_mul_apply, he_one]
  have hf_hasDeriv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    obtain ⟨n, hl, hu⟩ := hpart.1 x
    have hneq_x : Classical.choose (hpart.1 x) = n :=
      hpart.2 _ n x (Classical.choose_spec (hpart.1 x)).1 (Classical.choose_spec (hpart.1 x)).2 hl hu
    have hf'x : f' x = deriv (e ^ n : ℝ ≃o ℝ) (f₀ ((e ^ (-n)) x)) *
        f₀' ((e ^ (-n)) x) * deriv (e ^ (-n) : ℝ ≃o ℝ) x := by
      simp only [f', hneq_x]
    rw [hf'x]
    have hbranch : ∀ (k : ℤ), (e ^ k) 0 ≤ x → x ≤ (e ^ (k + 1)) 0 →
        HasDerivWithinAt f
          (deriv (e ^ k : ℝ ≃o ℝ) (f₀ ((e ^ (-k)) x)) * f₀' ((e ^ (-k)) x) *
            deriv (e ^ (-k) : ℝ ≃o ℝ) x)
          (Set.Icc ((e ^ k) 0) ((e ^ (k + 1)) 0)) x := fun k hkl hku => by
      have hu_mem : (e ^ (-k)) x ∈ Set.Icc 0 (g 0) :=
        ⟨by have := (e ^ (-k)).monotone hkl
            rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero] at this; exact this,
         by have := (e ^ (-k)).monotone hku
            have h2 : (e ^ (-k)) ((e ^ (k + 1)) 0) = g 0 := by
              rw [he_step_pos k 0]
              rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
            linarith⟩
      have hmap : Set.MapsTo (e ^ (-k) : ℝ ≃o ℝ) (Set.Icc ((e ^ k) 0) ((e ^ (k + 1)) 0)) (Set.Icc 0 (g 0)) := by
        intro y hy
        exact ⟨by have := (e ^ (-k)).monotone hy.1
                  rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero] at this; exact this,
               by have := (e ^ (-k)).monotone hy.2
                  have h2 : (e ^ (-k)) ((e ^ (k + 1)) 0) = g 0 := by
                    rw [he_step_pos k 0]
                    rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
                  linarith⟩
      have hcomp := (he_diff k (f₀ ((e ^ (-k)) x))).hasDerivAt.comp_hasDerivWithinAt x
        ((hf₀_hasDerivWithin _ hu_mem).comp x (he_diff (-k) x).hasDerivAt.hasDerivWithinAt hmap)
      rw [← mul_assoc] at hcomp
      exact hcomp.congr (fun y hy => hf_on_Icc_d k y hy.1 hy.2) (hf_on_Icc_d k x hkl hku)
    by_cases heq : x = (e ^ n) 0
    · subst heq
      have hL := hbranch (n - 1)
        (by rw [he_step_pred n]; exact (e ^ (n - 1)).monotone hg0.le)
        (by rw [show n - 1 + 1 = n by omega])
      have hR := hbranch n le_rfl (by
        rw [he_step_pos n 0]
        exact (e ^ n).monotone hg0.le)
      -- Match left and right derivative at (e^n) 0!
      have hmatch : deriv (e ^ (n - 1) : ℝ ≃o ℝ) (f₀ ((e ^ (-(n - 1))) ((e ^ n) 0))) *
            f₀' ((e ^ (-(n - 1))) ((e ^ n) 0)) * deriv (e ^ (-(n - 1)) : ℝ ≃o ℝ) ((e ^ n) 0) =
          deriv (e ^ n : ℝ ≃o ℝ) (f₀ ((e ^ (-n)) ((e ^ n) 0))) *
            f₀' ((e ^ (-n)) ((e ^ n) 0)) * deriv (e ^ (-n) : ℝ ≃o ℝ) ((e ^ n) 0) := by
        have h1 : (e ^ (-(n - 1))) ((e ^ n) 0) = g 0 := by
          conv_lhs => arg 2; rw [he_step_pred n]
          rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
        have h2 : (e ^ (-n)) ((e ^ n) 0) = 0 := by
          rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
        have hinv_d : ∀ k : ℤ, ∀ y : ℝ,
            deriv (e ^ (-k) : ℝ ≃o ℝ) ((e ^ k) y) * deriv (e ^ k : ℝ ≃o ℝ) y = 1 := fun k y => by
          have hc' : HasDerivAt ((e ^ (-k) : ℝ ≃o ℝ) ∘ (e ^ k : ℝ ≃o ℝ)) 1 y := by
            have : ((e ^ (-k) : ℝ ≃o ℝ) ∘ (e ^ k : ℝ ≃o ℝ)) = id := funext fun z => by
              dsimp only [Function.comp_apply, id_eq]
              rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
            rw [this]; exact hasDerivAt_id y
          exact ((he_diff (-k) ((e ^ k) y)).hasDerivAt.comp y (he_diff k y).hasDerivAt).unique hc'
        have hchain_n : ∀ y : ℝ, deriv (e ^ n : ℝ ≃o ℝ) y =
            deriv (e ^ (n - 1) : ℝ ≃o ℝ) (g y) * deriv g y := fun y => by
          have : ((e ^ n : ℝ ≃o ℝ) : ℝ → ℝ) = (e ^ (n - 1) : ℝ ≃o ℝ) ∘ g := funext fun z => by
            have := he_step_pos (n - 1) z; rwa [show n - 1 + 1 = n by omega] at this
          rw [this, deriv_comp y (he_diff (n - 1) (g y)) (hg_diff y)]
        have hinv_step : deriv (e ^ (-(n - 1)) : ℝ ≃o ℝ) ((e ^ n) 0) =
            deriv g 0 * deriv (e ^ (-n) : ℝ ≃o ℝ) ((e ^ n) 0) := by
          have : ((e ^ (-(n - 1)) : ℝ ≃o ℝ) : ℝ → ℝ) = g ∘ (e ^ (-n) : ℝ ≃o ℝ) := funext fun z => by
            rw [show -(n - 1) = 1 + (-n) by omega]; exact he_step_left (-n) z
          rw [this, deriv_comp ((e ^ n) 0) (hg_diff _) (he_diff (-n) _), h2]
        rw [h1, h2, hf₀'_g0, hf₀'_0, show f₀ (g 0) = g m by
              have hψg : ψ (g 0) = m := by have := hψφ m ⟨hm_pos.le, le_refl m⟩; rwa [hφ_m] at this
              simp [f₀, not_lt.mpr (show m ≤ g 0 by dsimp only [m]; linarith), hψg],
            show f₀ 0 = m by simp [f₀, hm_pos, hφ_0],
            hchain_n m, hinv_step]
        dsimp only [d]
        field_simp [(hdg 0).ne']
      rw [hmatch] at hL
      have hn_eq : n - 1 + 1 = n := by omega
      rw [hn_eq] at hL
      have hU := hL.union hR
      rw [Set.Icc_union_Icc_eq_Icc
        (by rw [he_step_pred n]
            exact (e ^ (n - 1)).monotone hg0.le)
        (by rw [he_step_pos n 0]
            exact (e ^ n).monotone hg0.le)] at hU
      have hmem : (e ^ n) 0 ∈ Set.Ioo ((e ^ (n - 1)) 0) ((e ^ (n + 1)) 0) :=
        ⟨by rw [he_step_pred n]
            exact (e ^ (n - 1)).strictMono hg0,
         by rw [he_step_pos n 0]
            exact (e ^ n).strictMono hg0⟩
      exact hU.hasDerivAt (Icc_mem_nhds hmem.1 hmem.2)
    · have hlt : (e ^ n) 0 < x := lt_of_le_of_ne hl (Ne.symm heq)
      exact (hbranch n hl hu.le).hasDerivAt (Icc_mem_nhds hlt hu)
  have hf_dpos : ∀ x : ℝ, 0 < deriv f x := fun x => by
    rw [(hf_hasDeriv x).deriv]
    obtain ⟨n, hl, hu⟩ := hpart.1 x
    have hneq_x := hpart.2 _ n x (Classical.choose_spec (hpart.1 x)).1 (Classical.choose_spec (hpart.1 x)).2 hl hu
    simp only [f', hneq_x]
    have hu_mem : (e ^ (-n)) x ∈ Set.Icc 0 (g 0) :=
      ⟨by have := (e ^ (-n)).monotone hl
          rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero] at this; exact this,
       by have := (e ^ (-n)).monotone hu.le
          have h2 : (e ^ (-n)) ((e ^ (n + 1)) 0) = g 0 := by
            rw [he_step_pos n 0]
            rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
          linarith⟩
    exact mul_pos (mul_pos (he_dpos n _) (hf₀'_pos _ hu_mem)) (he_dpos (-n) _)
  have hf_dcont : Continuous (deriv f) := by
    have hdeq : deriv f = f' := funext fun x => (hf_hasDeriv x).deriv
    rw [hdeq, continuous_iff_continuousAt]
    intro x
    obtain ⟨n, hl, hu⟩ := hpart.1 x
    have hcont_Icc : ∀ k : ℤ, ContinuousOn f' (Set.Icc ((e ^ k) 0) ((e ^ (k + 1)) 0)) := fun k => by
      let fk' : ℝ → ℝ := fun y =>
        deriv (e ^ k : ℝ ≃o ℝ) (f₀ ((e ^ (-k)) y)) * f₀' ((e ^ (-k)) y) * deriv (e ^ (-k) : ℝ ≃o ℝ) y
      have hf₀_cont : ContinuousOn f₀ (Set.Icc 0 (g 0)) := by
        have hL : ContinuousOn f₀ (Set.Icc 0 m) :=
          hφ_cont.continuousOn.congr fun u hu => by
            by_cases hlt : u < m
            · simp [f₀, hlt]
            · have : u = m := le_antisymm hu.2 (not_lt.mp hlt)
              subst this; dsimp only [f₀]; rw [if_neg (lt_irrefl _)]
              have hψm : ψ m = 0 := by have := hψφ 0 ⟨le_refl 0, hm_pos.le⟩; rwa [hφ_0] at this
              rw [hψm, hφ_m]
        have hR : ContinuousOn f₀ (Set.Icc m (g 0)) :=
          (hc_g.comp_continuousOn hψ_cont).congr fun u hu => by
            dsimp only [f₀]; rw [if_neg (not_lt.mpr hu.1)]; rfl
        rw [show Set.Icc 0 (g 0) = Set.Icc 0 m ∪ Set.Icc m (g 0) from
          (Set.Icc_union_Icc_eq_Icc hm_pos.le (by dsimp only [m]; linarith)).symm]
        exact hL.union_of_isClosed hR isClosed_Icc isClosed_Icc
      have hmap : Set.MapsTo (e ^ (-k) : ℝ ≃o ℝ) (Set.Icc ((e ^ k) 0) ((e ^ (k + 1)) 0)) (Set.Icc 0 (g 0)) :=
        fun y hy => ⟨by have := (e ^ (-k)).monotone hy.1
                        rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero] at this; exact this,
                     by have := (e ^ (-k)).monotone hy.2
                        have h2 : (e ^ (-k)) ((e ^ (k + 1)) 0) = g 0 := by
                          rw [he_step_pos k 0]
                          rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
                        linarith⟩
      have hfk'_cont : ContinuousOn fk' (Set.Icc ((e ^ k) 0) ((e ^ (k + 1)) 0)) :=
        (((he_dcont k).comp_continuousOn (hf₀_cont.comp (e ^ (-k)).toHomeomorph.continuous.continuousOn hmap)).mul
          (hf₀'_cont.comp (e ^ (-k)).toHomeomorph.continuous.continuousOn hmap)).mul
          (he_dcont (-k)).continuousOn
      refine hfk'_cont.congr fun y hy => ?_
      rcases lt_or_eq_of_le hy.2 with hlt | heq
      · have hneq := hpart.2 _ k y (Classical.choose_spec (hpart.1 y)).1
          (Classical.choose_spec (hpart.1 y)).2 hy.1 hlt
        simp only [f', fk', hneq]
      · subst heq
        have hneq := hpart.2 _ (k + 1) ((e ^ (k + 1)) 0) (Classical.choose_spec (hpart.1 _)).1
          (Classical.choose_spec (hpart.1 _)).2 le_rfl (by
            rw [he_step_pos (k + 1) 0]
            exact (e ^ (k + 1)).strictMono hg0)
        simp only [f', fk', hneq]
        have h1 : (e ^ (-k)) ((e ^ (k + 1)) 0) = g 0 := by
          rw [he_step_pos k 0]
          rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
        have h2 : (e ^ (-(k + 1))) ((e ^ (k + 1)) 0) = 0 := by
          rw [← oiso_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
        have hchain : ∀ z : ℝ, deriv (e ^ (k + 1) : ℝ ≃o ℝ) z =
            deriv (e ^ k : ℝ ≃o ℝ) (g z) * deriv g z := fun z => by
          have : ((e ^ (k + 1) : ℝ ≃o ℝ) : ℝ → ℝ) = (e ^ k : ℝ ≃o ℝ) ∘ g := funext fun w => he_step_pos k w
          rw [this, deriv_comp z (he_diff k (g z)) (hg_diff z)]
        have hinv_s : deriv (e ^ (-k) : ℝ ≃o ℝ) ((e ^ (k + 1)) 0) =
            deriv g 0 * deriv (e ^ (-(k + 1)) : ℝ ≃o ℝ) ((e ^ (k + 1)) 0) := by
          have : ((e ^ (-k) : ℝ ≃o ℝ) : ℝ → ℝ) = g ∘ (e ^ (-(k + 1)) : ℝ ≃o ℝ) := funext fun w => by
            rw [show -k = 1 + (-(k + 1)) by omega]; exact he_step_left (-(k + 1)) w
          rw [this, deriv_comp ((e ^ (k + 1)) 0) (hg_diff _) (he_diff (-(k + 1)) _), h2]
        rw [h1, h2, hf₀'_g0, hf₀'_0,
            show f₀ (g 0) = g m by
              have hψg : ψ (g 0) = m := by have := hψφ m ⟨hm_pos.le, le_refl m⟩; rwa [hφ_m] at this
              simp [f₀, not_lt.mpr (show m ≤ g 0 by dsimp only [m]; linarith), hψg],
            show f₀ 0 = m by simp [f₀, hm_pos, hφ_0],
            hchain m, hinv_s]
        dsimp only [d]; field_simp [(hdg 0).ne']
    by_cases heq : x = (e ^ n) 0
    · subst heq
      have hL := hcont_Icc (n - 1)
      have hL' : ContinuousOn f' (Set.Icc ((e ^ (n - 1)) 0) ((e ^ n) 0)) := by
        have : n - 1 + 1 = n := by omega
        rwa [this] at hL
      have hU := hL'.union_of_isClosed (hcont_Icc n) isClosed_Icc isClosed_Icc
      rw [Set.Icc_union_Icc_eq_Icc
        (by rw [he_step_pred n]
            exact (e ^ (n - 1)).monotone hg0.le)
        (by rw [he_step_pos n 0]
            exact (e ^ n).monotone hg0.le)] at hU
      have hmem : (e ^ n) 0 ∈ Set.Ioo ((e ^ (n - 1)) 0) ((e ^ (n + 1)) 0) :=
        ⟨by rw [he_step_pred n]
            exact (e ^ (n - 1)).strictMono hg0,
         by rw [he_step_pos n 0]
            exact (e ^ n).strictMono hg0⟩
      exact hU.continuousAt (Icc_mem_nhds hmem.1 hmem.2)
    · exact (hcont_Icc n).continuousAt (Icc_mem_nhds (lt_of_le_of_ne hl (Ne.symm heq)) hu)
  have hf_c1 : ContDiff ℝ 1 f :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hf_hasDeriv x).differentiableAt, hf_dcont⟩
  exact ⟨f, hf_c1, hf_mono, hf_dpos, hf_sq⟩

private lemma part10 (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hdg : ∀ x, 0 < deriv g x)
    (hbot : Tendsto g atBot atBot) (htop : Tendsto g atTop atTop)
    (hfp : (∀ x, x < g x) ∨ (∀ x, g x < x)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ StrictMono f ∧ ∀ x, f (f x) = g x := by
  rcases hfp with hgt | hlt
  · obtain ⟨f, hc1, hm, _, hsq⟩ := part10_pos g hg hdg hbot htop hgt
    exact ⟨f, hc1, hm, hsq⟩
  · have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
    have hg_dcont : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
    have hm_g : StrictMono g := strictMono_of_deriv_pos hdg
    let e : ℝ ≃o ℝ := ⟨Equiv.ofBijective g (homeo_of_strictMono_tendsto hg.continuous hm_g hbot htop), hm_g.le_iff_le⟩
    have hinv_hasD : ∀ y : ℝ, HasDerivAt (e.symm : ℝ → ℝ) (deriv g (e.symm y))⁻¹ y := fun y =>
      HasDerivAt.of_local_left_inverse e.toHomeomorph.symm.continuous.continuousAt
        (hg_diff (e.symm y)).hasDerivAt (hdg (e.symm y)).ne'
        (Eventually.of_forall fun z => e.apply_symm_apply z)
    have hinv_c1 : ContDiff ℝ 1 (e.symm : ℝ → ℝ) :=
      contDiff_one_iff_deriv.mpr ⟨fun y => (hinv_hasD y).differentiableAt, by
        have heq : deriv (e.symm : ℝ → ℝ) = fun y => (deriv g (e.symm y))⁻¹ :=
          funext fun y => (hinv_hasD y).deriv
        rw [heq]; exact (hg_dcont.comp e.toHomeomorph.symm.continuous).inv₀ (fun y => (hdg _).ne')⟩
    have hinv_dpos : ∀ y : ℝ, 0 < deriv (e.symm : ℝ → ℝ) y := fun y => by
      rw [(hinv_hasD y).deriv]; exact inv_pos.mpr (hdg _)
    have hgt' : ∀ y : ℝ, y < e.symm y := fun y => by
      have := hlt (e.symm y)
      rwa [show g (e.symm y) = e (e.symm y) from rfl, e.apply_symm_apply] at this
    have hbot' : Tendsto (e.symm : ℝ → ℝ) atBot atBot := by
      rw [Filter.tendsto_atBot]; intro b
      filter_upwards [eventually_le_atBot (e b)] with y hy
      simpa using e.symm.monotone hy
    have htop' : Tendsto (e.symm : ℝ → ℝ) atTop atTop := by
      rw [Filter.tendsto_atTop]; intro b
      filter_upwards [eventually_ge_atTop (e b)] with y hy
      simpa using e.symm.monotone hy
    obtain ⟨h, hhc1, hhm, hhdpos, hhsq⟩ := part10_pos e.symm hinv_c1 hinv_dpos hbot' htop' hgt'
    obtain ⟨hh_bot, hh_top⟩ := tendsto_atBot_atTop_of_sq hhm hhsq hgt' hbot'
    have hh_bij := homeo_of_strictMono_tendsto hhc1.continuous hhm hh_bot hh_top
    let he : ℝ ≃o ℝ := ⟨Equiv.ofBijective h hh_bij, hhm.le_iff_le⟩
    have hhi_hasD : ∀ y : ℝ, HasDerivAt (he.symm : ℝ → ℝ) (deriv h (he.symm y))⁻¹ y := fun y =>
      HasDerivAt.of_local_left_inverse he.toHomeomorph.symm.continuous.continuousAt
        ((hhc1.differentiable (by norm_num)) (he.symm y)).hasDerivAt (hhdpos (he.symm y)).ne'
        (Eventually.of_forall fun z => he.apply_symm_apply z)
    have hhi_c1 : ContDiff ℝ 1 (he.symm : ℝ → ℝ) :=
      contDiff_one_iff_deriv.mpr ⟨fun y => (hhi_hasD y).differentiableAt, by
        have heq : deriv (he.symm : ℝ → ℝ) = fun y => (deriv h (he.symm y))⁻¹ :=
          funext fun y => (hhi_hasD y).deriv
        rw [heq]
        exact ((hhc1.continuous_deriv (by norm_num)).comp he.toHomeomorph.symm.continuous).inv₀
          (fun y => (hhdpos _).ne')⟩
    refine ⟨he.symm, hhi_c1, he.symm.strictMono, fun x => ?_⟩
    apply he.injective; apply he.injective
    simp only [he.apply_symm_apply]
    change x = h (h (g x))
    rw [hhsq]; change x = e.symm (e x); exact (e.symm_apply_apply x).symm

theorem OMA.solution : type_of% @OMA.S_mo_343020_c2.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7, part8, part9, part10⟩
