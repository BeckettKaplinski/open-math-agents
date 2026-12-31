import OMAStatements.S_mo_332592_c2
open MeasureTheory Set WithLp
open scoped ENNReal Pointwise

noncomputable section
namespace CubeEstimate
abbrev V (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def Q (n : ℕ) : Set (V n) := Icc 0 1

lemma unitVol : volume (Q n) = 1 := by
  simp [Q, Real.volume_Icc_pi]

def path (t : ℝ) (x y : V n) := (1-t) • x + t • y

lemma inside {x y : V n} (hx : x ∈ Q n) (hy : y ∈ Q n)
    {t : ℝ} (ht : t ∈ Icc 0 1) : path t x y ∈ Q n :=
  convex_Icc (𝕜 := ℝ) (0 : V n) 1 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

lemma diameter (p : ℝ≥0∞) [Fact (1 ≤ p)] {x y : V n}
    (hx : x ∈ Q n) (hy : y ∈ Q n) :
    ‖toLp p (x - y)‖ ≤ ‖toLp p (1 : V n)‖ := by
  have h (i : Fin n) : ‖(x-y) i‖ ≤ ‖(1 : V n) i‖ := by
    have a : 0 ≤ x i := hx.1 i
    have b : x i ≤ 1 := hx.2 i
    have c : 0 ≤ y i := hy.1 i
    have d : y i ≤ 1 := hy.2 i
    simp only [Pi.sub_apply, Pi.one_apply, norm_one, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hp : p = ∞
  · subst p
    rw [PiLp.norm_toLp, PiLp.norm_toLp]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (h i).trans (norm_le_pi_norm _ i)
  have hpos : 0 < p.toReal := ENNReal.toReal_pos
    (ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))) hp
  rw [PiLp.norm_eq_sum hpos, PiLp.norm_eq_sum hpos]
  exact Real.rpow_le_rpow (by positivity)
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hpos.le)
    (by positivity)

lemma slice (r : ℝ) (hr : 1/2 ≤ r) (z : V n) (S : Set (V n)) :
    volume ((fun x => r • x + z) ⁻¹' S) ≤ (2 : ℝ≥0∞)^n * volume S := by
  have hr' : 0 < r := by linarith
  change volume ((fun x => r • x) ⁻¹' ((fun u => u + z) ⁻¹' S)) ≤ _
  rw [Measure.addHaar_preimage_smul volume hr'.ne', measure_preimage_add_right]
  apply mul_le_mul_left
  simp only [V, Module.finrank_pi, Fintype.card_fin, ← inv_pow, abs_of_pos
    (pow_pos (inv_pos.mpr hr') n)]
  have h : r⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hr').mpr (by linarith)
  simpa using ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h n)

lemma sections (f : V n → V n → V n) (S : Set (V n))
    (h : ∀ x, volume (f x ⁻¹' S) ≤ (2 : ℝ≥0∞)^n * volume S)
    (s : V n → Set (V n)) (hs : ∀ x, s x ⊆ {y | x ∈ Q n ∧ f x y ∈ S}) :
    (∫⁻ x, volume (s x)) ≤ (2 : ℝ≥0∞)^n * volume S := by
  let c := (2 : ℝ≥0∞)^n * volume S
  calc
    _ ≤ ∫⁻ x, (Q n).indicator (fun _ => c) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Q n
      · rw [indicator_of_mem hx]
        exact (measure_mono (show s x ⊆ f x ⁻¹' S from fun _ hy => (hs x hy).2)).trans (h x)
      · rw [indicator_of_notMem hx]
        have he : s x = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hy => hx (hs x hy).1
        simp [he]
    _ = _ := by rw [lintegral_indicator_const (show MeasurableSet (Q n) from measurableSet_Icc),
                   unitVol, mul_one]

def event (t : ℝ) (S : Set (V n)) :=
  (Q n ×ˢ Q n) ∩ (fun z : V n × V n => path t z.1 z.2) ⁻¹' S

lemma eventBound (t : ℝ) {S : Set (V n)} (hS : MeasurableSet S) :
    (volume.prod volume) (event t S) ≤ (2 : ℝ≥0∞)^n * volume S := by
  have hm : MeasurableSet (Q n) := measurableSet_Icc
  have he : MeasurableSet (event t S) :=
    (hm.prod hm).inter (hS.preimage (by unfold path; fun_prop))
  rcases le_total (1/2 : ℝ) t with ht | ht
  · rw [Measure.prod_apply he]
    refine sections (path t) S (fun x => ?_) _ (fun x y hy => ⟨hy.1.1, hy.2⟩)
    change volume ((fun y => (1-t) • x + t • y) ⁻¹' S) ≤ _
    simp only [add_comm ((1-t) • x)]
    exact slice t ht ((1-t) • x) S
  · rw [Measure.prod_apply_symm he]
    exact sections (fun y x => path t x y) S
      (fun y => slice (1-t) (by linarith) (t • y) S) _ (fun y x hx => ⟨hx.1.2, hx.2⟩)

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Set (V n)) (ε : ℝ)
def blow := {x : V n | x ∈ Q n ∧ ∃ a ∈ A, ‖toLp p (x - a)‖ ≤ ε}

lemma smallBall (hA : A ⊆ Q n) (ha : A.Nonempty)
    (t : ℝ) (ht : t ∈ Icc 0 1) (he : t * ‖toLp p (1 : V n)‖ ≤ ε) :
    t^n ≤ (volume (blow p A ε)).toReal := by
  obtain ⟨a, ha⟩ := ha
  have hs : t • Q n ⊆ (fun u => u + (1-t) • a) ⁻¹' blow p A ε := by
    rintro _ ⟨y, hy, rfl⟩
    change t • y + (1-t) • a ∈ blow p A ε
    rw [add_comm]
    refine ⟨inside (hA ha) hy ht, a, ha, ?_⟩
    rw [show (1-t) • a + t • y - a = t • (y-a) by module,
      toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left (diameter p hy (hA ha)) ht.1).trans he
  have h := measure_mono (μ := volume) hs
  rw [measure_preimage_add_right, Measure.addHaar_smul, unitVol, mul_one] at h
  have hf : volume (blow p A ε) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [unitVol]; simp : volume (Q n) ≠ ∞)
      (measure_mono fun _ hx => hx.1)
  simpa [V, Module.finrank_pi, abs_of_nonneg (pow_nonneg ht.1 n),
    ENNReal.toReal_ofReal (pow_nonneg ht.1 n)] using ENNReal.toReal_mono hf h

lemma crossing (hA : A ⊆ Q n) (k : ℕ) (hk : 0 < k)
    (he : ‖toLp p (1 : V n)‖ ≤ k * ε) :
    volume A * volume (Q n \ A) ≤
      (k : ℝ≥0∞) * (2 ^ n * volume (blow p A ε \ A)) := by
  classical
  let S := toMeasurable volume (blow p A ε \ A)
  let E := fun i : Fin k => event (((i.val : ℝ)+1) / k) S
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have sub : A ×ˢ (Q n \ A) ⊆ ⋃ i, E i := by
    rintro ⟨x,y⟩ ⟨hx, hy, hy'⟩
    let f := fun i : ℕ => path ((i : ℝ)/k) x y
    have h0 : f 0 ∈ A := by simpa [f, path] using hx
    have hend : f k ∉ A := by simpa [f, path, div_self hk'.ne'] using hy'
    have ex : ∃ i, f i ∉ A := ⟨k, hend⟩
    have hm := Nat.find_spec ex
    have hmk := Nat.find_min' ex hend
    have hn : Nat.find ex ≠ 0 := fun h => hm (h.symm ▸ h0)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have prev : f j ∈ A := by
      exact not_not.mp (Nat.find_min ex (show j < Nat.find ex by omega))
    rw [hj] at hm hmk
    refine mem_iUnion.mpr ⟨⟨j, by omega⟩, ⟨hA hx, hy⟩, ?_⟩
    change path (((j : ℝ)+1)/k) x y ∈ S
    rw [← Nat.cast_succ]
    apply subset_toMeasurable volume (blow p A ε \ A)
    refine ⟨⟨inside (hA hx) hy ⟨by positivity, (div_le_one hk').mpr (by exact_mod_cast hmk)⟩,
      f j, prev, ?_⟩, hm⟩
    change ‖toLp p (path (((j+1 : ℕ) : ℝ)/k) x y - path ((j : ℝ)/k) x y)‖ ≤ ε
    rw [show path (((j+1 : ℕ) : ℝ)/k) x y - path ((j : ℝ)/k) x y =
        (k : ℝ)⁻¹ • (y-x) by unfold path; push_cast; simp only [div_eq_mul_inv]; module,
      toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk')]
    exact (inv_mul_le_iff₀ hk').mpr ((diameter p hy (hA hx)).trans he)
  calc
    _ = (volume.prod volume) (A ×ˢ (Q n \ A)) := (Measure.prod_prod _ _).symm
    _ ≤ _ := (measure_mono sub).trans ((measure_iUnion_fintype_le _ E).trans (by
      refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        eventBound (((i.val : ℝ)+1)/k) (show MeasurableSet S from measurableSet_toMeasurable _ _))).trans ?_
      simp [S, measure_toMeasurable]))

end CubeEstimate

open CubeEstimate

theorem OMA.solution : type_of% @OMA.S_mo_332592_c2.main := by
  intro n p hp A ε hε hm hA hpos
  change A ⊆ Q n at hA
  let B := blow p A ε
  have hab : A ⊆ B := fun a ha => ⟨hA ha, a, ha, by simpa using hε⟩
  have hb : B ⊆ Q n := fun _ hx => hx.1
  have fq : volume (Q n) ≠ ∞ := by rw [unitVol]; simp
  have fb := ne_top_of_le_ne_top fq (measure_mono hb)
  have fa := ne_top_of_le_ne_top fq (measure_mono hA)
  refine ⟨ENNReal.toReal_mono fb (measure_mono hab),
    smallBall p A ε hA (nonempty_of_measure_ne_zero hpos.ne'), ?_⟩
  intro k hk he
  have hc := crossing p A ε hA k hk he
  change volume A * volume (Q n \ A) ≤ (k : ℝ≥0∞) * (2 ^ n * volume (B \ A)) at hc
  rw [measure_sdiff hA hm fa, measure_sdiff hab hm fa] at hc
  have hfin : (k : ℝ≥0∞) * (2 ^ n * (volume B - volume A)) ≠ ∞ := by
    have : volume B - volume A ≠ ∞ := ne_top_of_le_ne_top fb tsub_le_self
    finiteness
  have hr := ENNReal.toReal_mono hfin hc
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ENNReal.toReal_sub_of_le (measure_mono hA) fq,
    ENNReal.toReal_sub_of_le (measure_mono hab) fb] at hr
  rw [unitVol, ENNReal.toReal_one] at hr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hC : (1 : ℝ) ≤ k * 2 ^ n := one_le_mul_of_one_le_of_one_le hk1
    (one_le_pow₀ (by norm_num))
  have hCp : (0 : ℝ) < k * 2 ^ n := zero_lt_one.trans_le hC
  let v := (volume A).toReal
  let w := (volume B).toReal
  have h : v * (1-v) ≤ (w-v) * (k * 2 ^ n) := by
    unfold v w
    linarith only [hr]
  refine ⟨by exact le_sub_iff_add_le'.mp ((div_le_iff₀ hCp).mpr h), ?_⟩
  intro hv
  change 1/2 ≤ v at hv
  change 1/2 + 1 / (4 * k * 2 ^ n) ≤ w
  have hv1 : v ≤ 1 := by simpa [unitVol] using ENNReal.toReal_mono fq (measure_mono hA)
  apply le_sub_iff_add_le'.mp
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * k * 2 ^ n)).mpr
  have haux := mul_le_mul_of_nonneg_left
    (show v - 1/2 ≤ k * 2 ^ n by linarith) (sub_nonneg.mpr hv)
  linarith only [haux, h]
