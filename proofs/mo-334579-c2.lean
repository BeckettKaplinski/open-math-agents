import OMAStatements.S_mo_334579_c2

/-!
Correctness of conservative advancement for the time of contact between the
unit sphere and a triangle with linearly moving vertices.
-/

namespace OMA.P_mo_334579_c2

open OMA.S_mo_334579_c2 Filter Topology

/-- Abstract conservative advancement for an `L`-Lipschitz-type function. -/
theorem abstract_ca (f : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hlip : ∀ s r : ℝ, f s ≤ f r + L * |s - r|)
    (t : ℕ → ℝ) (h0 : t 0 = 0)
    (hs : ∀ n, t (n + 1) = min 1 (t n + max 0 (f (t n) - 1) / L)) :
    (∀ n, 0 ≤ t n ∧ t n ≤ t (n + 1) ∧ t (n + 1) ≤ 1) ∧
    (∀ n s, 0 ≤ s → s < t n → 1 < f s) ∧
    ∃ T, 0 ≤ T ∧ T ≤ 1 ∧ (∀ n, t n ≤ T) ∧ Tendsto t atTop (𝓝 T) ∧
      (∀ s, 0 ≤ s → s < T → 1 < f s) ∧ ((∃ n, t n = 1) ∨ f T ≤ 1) := by
  have hstep_nonneg : ∀ n, 0 ≤ max 0 (f (t n) - 1) / L :=
    fun n => div_nonneg (le_max_left _ _) hL.le
  have hb : ∀ n, 0 ≤ t n ∧ t n ≤ 1 := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ n ih =>
      rw [hs n]
      refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
      have := hstep_nonneg n
      linarith [ih.1]
  have hmono_step : ∀ n, t n ≤ t (n + 1) := by
    intro n
    rw [hs n]
    exact le_min (hb n).2 (le_add_of_nonneg_right (hstep_nonneg n))
  have hsafe : ∀ n s, 0 ≤ s → s < t n → 1 < f s := by
    intro n
    induction n with
    | zero => intro s hs0 hst; rw [h0] at hst; linarith
    | succ n ih =>
      intro s hs0 hst
      by_cases hlt : s < t n
      · exact ih s hs0 hlt
      · push_neg at hlt
        have hst' : s - t n < max 0 (f (t n) - 1) / L := by
          have := min_le_right 1 (t n + max 0 (f (t n) - 1) / L)
          rw [hs n] at hst
          linarith
        rw [lt_div_iff₀ hL] at hst'
        have hpos : 0 ≤ (s - t n) * L := mul_nonneg (by linarith) hL.le
        have hm2 : max 0 (f (t n) - 1) = f (t n) - 1 := by
          rcases le_total 0 (f (t n) - 1) with h | h
          · exact max_eq_right h
          · rw [max_eq_left h] at hst'; linarith
        rw [hm2] at hst'
        have hl := hlip (t n) s
        rw [abs_of_nonpos (by linarith : t n - s ≤ 0), neg_sub] at hl
        nlinarith
  have hmono : Monotone t := monotone_nat_of_le_succ hmono_step
  have hbdd : BddAbove (Set.range t) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hb n).2⟩
  obtain ⟨T, hTdef⟩ : ∃ T, T = ⨆ n, t n := ⟨_, rfl⟩
  have hle : ∀ n, t n ≤ T := fun n => hTdef ▸ le_ciSup hbdd n
  have hT1 : T ≤ 1 := hTdef ▸ ciSup_le fun n => (hb n).2
  have hT0 : 0 ≤ T := (hb 0).1.trans (hle 0)
  have htend : Tendsto t atTop (𝓝 T) := hTdef ▸ tendsto_atTop_ciSup hmono hbdd
  have hex_lt : ∀ b, b < T → ∃ n, b < t n := by
    intro b hbT
    rw [hTdef] at hbT
    exact exists_lt_of_lt_ciSup hbT
  have hfirst : ∀ s, 0 ≤ s → s < T → 1 < f s := by
    intro s hs0 hsT
    obtain ⟨n, hn⟩ := hex_lt s hsT
    exact hsafe n s hs0 hn
  refine ⟨fun n => ⟨(hb n).1, hmono_step n, (hb (n + 1)).2⟩, hsafe, T, hT0, hT1, hle, htend,
    hfirst, ?_⟩
  by_cases hex : ∃ n, t n = 1
  · exact Or.inl hex
  · right
    push_neg at hex
    have hstep : ∀ n, t (n + 1) = t n + max 0 (f (t n) - 1) / L := by
      intro n
      have h := hs n
      rcases le_total 1 (t n + max 0 (f (t n) - 1) / L) with hc | hc
      · rw [min_eq_left hc] at h; exact absurd h (hex (n + 1))
      · rw [min_eq_right hc] at h; exact h
    have hbound : ∀ n, f T ≤ 1 + 2 * L * (T - t n) := by
      intro n
      have e1 := le_max_right 0 (f (t n) - 1)
      have e2 : max 0 (f (t n) - 1) / L ≤ T - t n := by
        have := hle (n + 1)
        rw [hstep n] at this
        linarith
      rw [div_le_iff₀ hL] at e2
      have h3 := hlip T (t n)
      rw [abs_of_nonneg (by linarith [hle n] : 0 ≤ T - t n)] at h3
      nlinarith
    by_contra hcon
    push_neg at hcon
    have hε : 0 < (f T - 1) / (2 * L) := div_pos (by linarith) (by linarith)
    obtain ⟨n, hn⟩ := hex_lt (T - (f T - 1) / (2 * L)) (by linarith)
    have hb' := hbound n
    have h4 : T - t n < (f T - 1) / (2 * L) := by linarith
    rw [lt_div_iff₀ (by linarith)] at h4
    nlinarith

theorem simplex_compact : IsCompact simplex := by
  have hsub : simplex ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨hu, by simp only at huv hv; linarith⟩, ⟨hv, by simp only at huv hu; linarith⟩⟩
  have hclosed : IsClosed simplex := by
    unfold simplex
    simp only [Set.setOf_and]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

section

variable (a0 a1 b0 b1 c0 c1 : E)

theorem cont_tri (t : ℝ) :
    Continuous (fun p : ℝ × ℝ => triangle a0 a1 b0 b1 c0 c1 t p.1 p.2) := by
  unfold triangle move
  fun_prop

theorem triSet_compact (t : ℝ) : IsCompact (triSet a0 a1 b0 b1 c0 c1 t) :=
  simplex_compact.image (cont_tri a0 a1 b0 b1 c0 c1 t)

theorem mem_triSet {t : ℝ} {x : E} : x ∈ triSet a0 a1 b0 b1 c0 c1 t ↔
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ triangle a0 a1 b0 b1 c0 c1 t u v = x := by
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
    exact ⟨u, v, hu, hv, huv, rfl⟩
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    exact ⟨(u, v), ⟨hu, hv, huv⟩, rfl⟩

theorem triSet_nonempty (t : ℝ) : (triSet a0 a1 b0 b1 c0 c1 t).Nonempty :=
  ⟨_, (mem_triSet a0 a1 b0 b1 c0 c1).2 ⟨0, 0, le_refl _, le_refl _, by norm_num, rfl⟩⟩

theorem cd_le {t : ℝ} {x : E} (hx : x ∈ triSet a0 a1 b0 b1 c0 c1 t) :
    centerDist a0 a1 b0 b1 c0 c1 t ≤ ‖x‖ := by
  unfold centerDist
  rw [← dist_zero_left]
  exact Metric.infDist_le_dist_of_mem hx

theorem cd_attain (t : ℝ) : ∃ x ∈ triSet a0 a1 b0 b1 c0 c1 t,
    centerDist a0 a1 b0 b1 c0 c1 t = ‖x‖ := by
  obtain ⟨y, hy, h⟩ := (triSet_compact a0 a1 b0 b1 c0 c1 t).exists_infDist_eq_dist
    (triSet_nonempty a0 a1 b0 b1 c0 c1 t) (0 : E)
  exact ⟨y, hy, by rw [centerDist, h, dist_zero_left]⟩

theorem contact_iff (t : ℝ) :
    Contact a0 a1 b0 b1 c0 c1 t ↔ centerDist a0 a1 b0 b1 c0 c1 t ≤ 1 := by
  constructor
  · rintro ⟨x, hx, h1⟩
    exact (cd_le a0 a1 b0 b1 c0 c1 hx).trans h1
  · intro h
    obtain ⟨x, hx, hx'⟩ := cd_attain a0 a1 b0 b1 c0 c1 t
    exact ⟨x, hx, by rw [← hx']; exact h⟩

theorem speed {L : ℝ} (hL : budget a0 a1 b0 b1 c0 c1 ≤ L) (s r u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    ‖triangle a0 a1 b0 b1 c0 c1 s u v - triangle a0 a1 b0 b1 c0 c1 r u v‖ ≤ L * |s - r| := by
  have heq : triangle a0 a1 b0 b1 c0 c1 s u v - triangle a0 a1 b0 b1 c0 c1 r u v =
      (s - r) • ((1 - u - v) • (a1 - a0) + u • (b1 - b0) + v • (c1 - c0)) := by
    simp only [triangle, move]
    module
  rw [heq, norm_smul, Real.norm_eq_abs]
  have hA := norm_nonneg (a1 - a0)
  have hB := norm_nonneg (b1 - b0)
  have hC := norm_nonneg (c1 - c0)
  have hw : ‖(1 - u - v) • (a1 - a0) + u • (b1 - b0) + v • (c1 - c0)‖ ≤ L := by
    calc _ ≤ ‖(1 - u - v) • (a1 - a0) + u • (b1 - b0)‖ + ‖v • (c1 - c0)‖ := norm_add_le _ _
      _ ≤ ‖(1 - u - v) • (a1 - a0)‖ + ‖u • (b1 - b0)‖ + ‖v • (c1 - c0)‖ := by
        gcongr; exact norm_add_le _ _
      _ = (1 - u - v) * ‖a1 - a0‖ + u * ‖b1 - b0‖ + v * ‖c1 - c0‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
      _ ≤ ‖a1 - a0‖ + ‖b1 - b0‖ + ‖c1 - c0‖ := by
        nlinarith [mul_nonneg (add_nonneg hu hv) hA, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - u) hB,
          mul_nonneg (by linarith : (0:ℝ) ≤ 1 - v) hC]
      _ ≤ L := hL
  calc |s - r| * ‖(1 - u - v) • (a1 - a0) + u • (b1 - b0) + v • (c1 - c0)‖
      ≤ |s - r| * L := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ = L * |s - r| := mul_comm _ _

theorem cd_lip {L : ℝ} (hL : budget a0 a1 b0 b1 c0 c1 ≤ L) (s r : ℝ) :
    centerDist a0 a1 b0 b1 c0 c1 s ≤ centerDist a0 a1 b0 b1 c0 c1 r + L * |s - r| := by
  obtain ⟨x, hx, hxe⟩ := cd_attain a0 a1 b0 b1 c0 c1 r
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := (mem_triSet a0 a1 b0 b1 c0 c1).1 hx
  have hy : triangle a0 a1 b0 b1 c0 c1 s u v ∈ triSet a0 a1 b0 b1 c0 c1 s :=
    (mem_triSet a0 a1 b0 b1 c0 c1).2 ⟨u, v, hu, hv, huv, rfl⟩
  have h1 := cd_le a0 a1 b0 b1 c0 c1 hy
  have h2 := speed a0 a1 b0 b1 c0 c1 hL s r u v hu hv huv
  have h3 := norm_sub_norm_le (triangle a0 a1 b0 b1 c0 c1 s u v)
    (triangle a0 a1 b0 b1 c0 c1 r u v)
  linarith

end

end OMA.P_mo_334579_c2

open OMA.S_mo_334579_c2 OMA.P_mo_334579_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_334579_c2.main := by
  intro a0 a1 b0 b1 c0 c1 L hL hLb
  have hcont := contact_iff a0 a1 b0 b1 c0 c1
  obtain ⟨hb, hsafe, T, hT0, hT1, hle, htend, hfirst, hdich⟩ :=
    abstract_ca (centerDist a0 a1 b0 b1 c0 c1) L hL (cd_lip a0 a1 b0 b1 c0 c1 hLb)
      (advance a0 a1 b0 b1 c0 c1 L) rfl (fun n => rfl)
  have hnc : ∀ s, 0 ≤ s → s < T → ¬ Contact a0 a1 b0 b1 c0 c1 s := fun s h1 h2 h3 =>
    absurd ((hcont s).1 h3) (not_le.2 (hfirst s h1 h2))
  have hcontT : (∃ s, 0 ≤ s ∧ s ≤ 1 ∧ Contact a0 a1 b0 b1 c0 c1 s) →
      Contact a0 a1 b0 b1 c0 c1 T := by
    rintro ⟨s, hs0, hs1, hcs⟩
    rcases hdich with ⟨n, hn⟩ | hfT
    · have hTeq : T = 1 := le_antisymm hT1 (by rw [← hn]; exact hle n)
      rcases lt_or_eq_of_le hs1 with hlt | heq
      · exact absurd ((hcont s).1 hcs)
          (not_le.2 (hsafe n s hs0 (by rw [hn]; exact hlt)))
      · rw [hTeq, ← heq]; exact hcs
    · exact (hcont T).2 hfT
  refine ⟨hb, fun n s h1 h2 h3 => ?_, fun hex => ?_, ?_⟩
  · exact absurd ((hcont s).1 h3) (not_le.2 (hsafe n s h1 h2))
  · have hcT := hcontT hex
    refine ⟨T, hT0, hT1, hcT, hnc, htend, fun h0nc => ?_⟩
    have hfT : centerDist a0 a1 b0 b1 c0 c1 T ≤ 1 := (hcont T).1 hcT
    have hTpos : 0 < T := by
      rcases lt_or_eq_of_le hT0 with h | h
      · exact h
      · subst h
        exact absurd hcT h0nc
    have hfT' : 1 ≤ centerDist a0 a1 b0 b1 c0 c1 T := by
      by_contra hlt
      push_neg at hlt
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (1 - centerDist a0 a1 b0 b1 c0 c1 T) / (2 * L) :=
        ⟨_, rfl⟩
      have hδpos : 0 < δ := by rw [hδ]; exact div_pos (by linarith) (by linarith)
      have hs0 : 0 ≤ max 0 (T - δ) := le_max_left _ _
      have hsT : max 0 (T - δ) < T := max_lt hTpos (by linarith)
      have hfs := cd_lip a0 a1 b0 b1 c0 c1 hLb (max 0 (T - δ)) T
      have habs : |max 0 (T - δ) - T| ≤ δ := by
        rw [abs_of_neg (by linarith)]
        have := le_max_right 0 (T - δ)
        linarith
      have hmul : L * |max 0 (T - δ) - T| ≤ L * δ := mul_le_mul_of_nonneg_left habs hL.le
      have hLδ : L * δ = (1 - centerDist a0 a1 b0 b1 c0 c1 T) / 2 := by
        rw [hδ]
        field_simp
      have := hfirst _ hs0 hsT
      linarith
    obtain ⟨x, hx, hxe⟩ := cd_attain a0 a1 b0 b1 c0 c1 T
    refine ⟨x, hx, by linarith, fun y hy => ?_⟩
    have := cd_le a0 a1 b0 b1 c0 c1 hy
    linarith
  · constructor
    · intro hno
      rcases hdich with ⟨n, hn⟩ | hfT
      · refine ⟨n, hn, ?_⟩
        by_contra hle1
        push_neg at hle1
        exact hno ⟨1, zero_le_one, le_refl _, (hcont 1).2 hle1⟩
      · exact absurd ⟨T, hT0, hT1, (hcont T).2 hfT⟩ hno
    · rintro ⟨n, hn, hf1⟩ ⟨s, hs0, hs1, hcs⟩
      rcases lt_or_eq_of_le hs1 with hlt | heq
      · exact absurd ((hcont s).1 hcs) (not_le.2 (hsafe n s hs0 (by rw [hn]; exact hlt)))
      · rw [heq] at hcs
        exact absurd ((hcont 1).1 hcs) (not_le.2 hf1)
