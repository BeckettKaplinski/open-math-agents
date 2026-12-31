import OMAStatements.S_mo_204275_c2

/-!
反例是仿射柱面 y² = x³ - 2，第三个坐标任意。下面用切线和割线
直接证明有理点稠密，再用多项式 Fermat 定理排除有理参数化。
-/

open Set Filter Topology OMA.S_mo_204275_c2
open scoped ContDiff

namespace MordellCylinder

noncomputable section

private abbrev K := (algebraMap ℚ ℝ).fieldRange

private def S : Set ℝ := {x | x ∈ K ∧ ∃ y ∈ K, y ^ 2 = x ^ 3 - 2}

private lemma twoK : (2 : ℝ) ∈ K := by exact ofNat_mem K 2
private lemma threeK : (3 : ℝ) ∈ K := by exact ofNat_mem K 3

private lemma cube_mono : StrictMono (fun x : ℝ => x ^ 3) :=
  (by decide : Odd 3).strictMono_pow

private lemma x_pos {x : ℝ} (hx : x ∈ S) : 0 < x := by
  obtain ⟨_, y, _, hy⟩ := hx
  apply cube_mono.lt_iff_lt.mp
  nlinarith [sq_nonneg y]

/- 第三个交点的横坐标，切线也包括在内。 -/
private lemma third {x y u m : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ K)
    (hm : m ∈ K) (he : y ^ 2 = x ^ 3 - 2)
    (hs : m ^ 2 * (u - x) + 2 * y * m = u ^ 2 + u*x + x ^ 2) :
    m ^ 2 - x - u ∈ S := by
  have hv := K.sub_mem (K.sub_mem (K.pow_mem hm 2) hx) hu
  refine ⟨hv, y + m * (m ^ 2 - x - u - x),
    K.add_mem hy (K.mul_mem hm (K.sub_mem hv hx)), ?_⟩
  linear_combination he + (m ^ 2 - x - u - x) * hs

private lemma tangent {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K)
    (he : y ^ 2 = x ^ 3 - 2) (hne : y ≠ 0) :
    (3*x^2 / (2*y))^2 - x - x ∈ S := by
  apply third hx hy hx (K.div_mem (K.mul_mem threeK (K.pow_mem hx 2))
    (K.mul_mem twoK hy)) he
  field_simp
  ring

private lemma chord {x y u v : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ K)
    (hv : v ∈ K) (he : y ^ 2 = x ^ 3 - 2) (hf : v ^ 2 = u ^ 3 - 2) (hne : u ≠ x) :
    ((v-y)/(u-x))^2 - x - u ∈ S := by
  apply third hx hy hu (K.div_mem (K.sub_mem hv hy) (K.sub_mem hu hx)) he
  have h := sub_ne_zero.mpr hne
  field_simp
  linear_combination hf - he

/- 从 (3,5) 出发反复作切线。横坐标的分子保持奇数，分母每次多出因子 4。 -/
private def T : Set ℝ := {x | x ∈ S ∧ 2 < x ^ 3}

private lemma odd_cube {x : ℝ} (h : x ∈ S) {a b : ℤ}
    (ha : Odd a) (hab : x * b = a) : x ∈ T := by
  refine ⟨h, ?_⟩
  obtain ⟨_, y, _, hy⟩ := h
  have hn : x ^ 3 ≠ 2 := by
    intro e
    have e' : a ^ 3 = 2 * b ^ 3 := by
      have : (a : ℝ) ^ 3 = 2 * (b : ℝ) ^ 3 := by rw [← hab, mul_pow, e]
      exact_mod_cast this
    have ho : Odd (a ^ 3) := ha.pow
    rw [Int.odd_iff, e'] at ho
    omega
  exact lt_of_le_of_ne (by nlinarith [sq_nonneg y]) hn.symm

private lemma large_den (n : ℕ) :
    ∃ x ∈ T, ∃ a b : ℤ, Odd a ∧ (2 : ℤ) ^ n ∣ b ∧ x * b = a := by
  induction n with
  | zero =>
    have h : (3 : ℝ) ∈ S := ⟨threeK, 5, ofNat_mem K 5, by norm_num⟩
    exact ⟨3, ⟨h, by norm_num⟩, 3, 1, by decide, by simp, by norm_num⟩
  | succ n ih =>
    obtain ⟨x, ⟨⟨hx, y, hy, he⟩, ht⟩, a, b, ha, hb, hab⟩ := ih
    have hne : y ≠ 0 := by intro e; rw [e] at he; nlinarith
    let z := (3*x^2 / (2*y))^2 - x - x
    have hz : z ∈ S := tangent hx hy he hne
    let A := a * (a^3 + 16*b^3)
    let B := 4*b*(a^3 - 2*b^3)
    have hA : Odd A := by
      apply ha.mul
      have ho : Odd (a ^ 3) := ha.pow
      rw [Int.odd_iff] at ho ⊢
      omega
    have hB : (2 : ℤ) ^ (n+1) ∣ B := by
      obtain ⟨k,hk⟩ := hb
      refine ⟨2*k*(a^3-2*b^3), ?_⟩
      dsimp [B]
      rw [hk, pow_succ]
      ring
    have heq : z * B = A := by
      have hz' : z * (4*(x^3-2)) = x*(x^3+16) := by
        dsimp [z]
        rw [← he]
        field_simp
        linear_combination -32*x*he
      dsimp [A, B]
      push_cast
      rw [← hab]
      linear_combination (b : ℝ)^4 * hz'
    exact ⟨z, odd_cube hz hA heq, A, B, hA, hB, heq⟩

private lemma T_infinite : T.Infinite := by
  have repr : ∀ t : T, ∃ q : ℚ, (q : ℝ) = t.val := by
    intro t
    simpa using (RingHom.mem_fieldRange.mp t.property.1.1)
  choose q hq using repr
  by_contra h
  have : Finite T := Set.finite_coe_iff.mpr (not_infinite.mp h)
  obtain ⟨N,hN⟩ := (Set.finite_range (fun t : T => (q t).den)).bddAbove
  obtain ⟨x,hx,a,b,ha,hb,hab⟩ := large_den N
  let t : T := ⟨x,hx⟩
  have hrel : (q t).num * b = a * ((q t).den : ℤ) := by
    have hh : ((q t).num : ℝ) / ((q t).den : ℝ) = x := by
      simpa only [← Rat.cast_def] using (hq t)
    have hd : ((q t).den : ℝ) ≠ 0 := by exact_mod_cast (q t).den_ne_zero
    have hh' := (div_eq_iff hd).mp hh
    have : ((q t).num : ℝ) * b = (a : ℝ) * (q t).den := by rw [hh', ← hab]; ring
    exact_mod_cast this
  have hcop : IsCoprime (2 : ℤ) a := by
    obtain ⟨k,hk⟩ := ha
    exact ⟨-k, 1, by rw [hk]; ring⟩
  have hdvd : (2 : ℤ)^N ∣ ((q t).den : ℤ) := by
    apply hcop.pow_left.dvd_of_dvd_mul_left
    rw [← hrel]
    exact dvd_mul_of_dvd_right hb _
  have hdvd' : (2 : ℕ)^N ∣ (q t).den := by exact_mod_cast hdvd
  exact (Nat.lt_two_pow_self (n := N)).not_ge
    ((Nat.le_of_dvd (q t).den_pos hdvd').trans (hN (mem_range_self t)))

private def Y (x : ℝ) := Real.sqrt (x^3 - 2)

private lemma Y_sq {x : ℝ} (h : 2 ≤ x^3) : Y x ^ 2 = x^3 - 2 :=
  Real.sq_sqrt (sub_nonneg.mpr h)

private lemma Y_mem {x : ℝ} (h : x ∈ S) : Y x ∈ K := by
  obtain ⟨_, y,hy,he⟩ := h
  rw [Y, ← he, Real.sqrt_sq_eq_abs]
  rcases le_total 0 y with e | e
  · rwa [abs_of_nonneg e]
  · rw [abs_of_nonpos e]
    exact K.neg_mem hy

private lemma pass_le {a : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∃ᶠ x in 𝓝 a, f x ≤ g x) : f a ≤ g a :=
  le_of_tendsto_of_tendsto_of_frequently hf.continuousAt hg.continuousAt h

/- 若横坐标有界，则割线斜率有界。取上下两支的点趋向同一横坐标，
得到聚点的纵坐标为零，这又和切线斜率有界矛盾。 -/
private lemma unbounded : ¬ BddAbove S := by
  rintro ⟨M,hM⟩
  obtain ⟨a,ha,hacc⟩ := T_infinite.exists_accPt_of_subset_isCompact
    (isCompact_Icc (a := 0) (b := M)) (fun x hx => ⟨(x_pos hx.1).le, hM hx.1⟩)
  have freq := accPt_iff_frequently.mp hacc
  have hc : ∀ x ∈ T, ∀ u ∈ T, u ≠ x → x^3 - 2 ≤ (M+x+u)*(u-x)^2 := by
    intro x hx u hu hne
    have hy := Y_sq hx.2.le
    have hv := Y_sq hu.2.le
    have h := hM (chord hx.1.1 (K.neg_mem (Y_mem hx.1)) hu.1.1 (Y_mem hu.1)
      (by rw [neg_sq, hy]) hv hne)
    have hh : ((Y u - -Y x)/(u-x))^2 ≤ M+x+u := by linarith
    rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))] at hh
    apply le_trans _ hh
    rw [← hy, sub_neg_eq_add]
    have hu0 : 0 ≤ Y u := Real.sqrt_nonneg _
    have hx0 : 0 ≤ Y x := Real.sqrt_nonneg _
    gcongr
    linarith
  have ha3 : a ^ 3 = 2 := by
    have low := pass_le (a := a) (f := fun _ => 2) (g := fun x => x^3)
      (by fun_prop) (by fun_prop) (freq.mono fun x hx => hx.2.2.le)
    have high := pass_le (a := a) (f := fun x => x^3 - 2)
      (g := fun x => (M+x+a)*(a-x)^2) (by fun_prop) (by fun_prop) (by
        refine freq.mono ?_
        intro x hx
        exact pass_le (a := a) (f := fun _ => x^3 - 2) (g := fun u => (M+x+u)*(u-x)^2)
          (by fun_prop) (by fun_prop)
          ((freq.and_eventually (eventually_ne_nhds hx.1.symm)).mono
            fun u hu => hc x hx.2 u hu.1.2 hu.2))
    nlinarith
  have ht := pass_le (a := a) (f := fun x => (3*x^2)^2)
    (g := fun x => (M+x+x)*(4*(x^3-2))) (by fun_prop) (by fun_prop) (by
      refine freq.mono ?_
      intro x hx
      have hy := Y_sq hx.2.2.le
      have hp : 0 < Y x := Real.sqrt_pos.mpr (sub_pos.mpr hx.2.2)
      have h := hM (tangent hx.2.1.1 (Y_mem hx.2.1) hy hp.ne')
      have hh : (3*x^2/(2*Y x))^2 ≤ M+x+x := by linarith
      rw [div_pow, div_le_iff₀ (by positivity), mul_pow 2 (Y x), hy] at hh
      norm_num only [show (2 : ℝ)^2 = 4 by norm_num] at hh
      exact hh)
  rw [ha3, sub_self, mul_zero, mul_zero] at ht
  have ha0 : a ≠ 0 := by intro h; rw [h] at ha3; norm_num at ha3
  exact (by positivity : 0 < (3*a^2)^2).not_ge ht

/- 从闭包中横坐标为 s 的点出发，取正支上足够远的有理点。
第三交点仍在闭包中，其横坐标严格落在任意指定的左邻域内。 -/
private lemma step_left {a s : ℝ} (ha : 2 ≤ a^3) (has : a < s) (hs : s ∈ closure S) :
    ∃ z ∈ closure S, a < z ∧ z < s := by
  have ha0 : 0 < a := cube_mono.lt_iff_lt.mp (by norm_num; linarith)
  have hs0 := ha0.trans has
  have hs3 : 2 < s^3 := ha.trans_lt (cube_mono has)
  have hy : 0 < Y s := Real.sqrt_pos.mpr (sub_pos.mpr hs3)
  have hd := sub_pos.mpr has
  obtain ⟨u,hu,ub⟩ := not_bddAbove_iff.mp unbounded
    (max ((3*s^2/(2*Y s))^2) (max (4*s) (s + 8*(Y s)^2/(s-a)^2)))
  rw [max_lt_iff, max_lt_iff] at ub
  have hsu : s < u := by linarith [ub.2.1]
  have hu3 : 2 < u^3 := hs3.trans (cube_mono hsu)
  have hd' := sub_pos.mpr hsu
  let m := (Y u - Y s)/(u-s)
  let z := m^2 - s - u
  have hz : z ∈ closure S := by
    let F := fun x => ((Y u - Y x)/(u-x))^2 - x - u
    have hF : ContinuousAt F s := by
      have hne : u-s ≠ 0 := hd'.ne'
      unfold F Y
      fun_prop (disch := assumption)
    apply isClosed_closure.mem_of_frequently_of_tendsto _ (show Tendsto F (𝓝 s) (𝓝 z) from hF)
    refine ((mem_closure_iff_frequently.mp hs).and_eventually
      (eventually_lt_nhds hsu)).mono ?_
    rintro x ⟨hx,hxu⟩
    obtain ⟨y,_,he⟩ := hx.2
    exact subset_closure (chord hx.1 (Y_mem hx) hu.1 (Y_mem hu)
      (Y_sq (by nlinarith [sq_nonneg y])) (Y_sq hu3.le) hxu.ne')
  have hm : 0 ≤ m := div_nonneg
    (sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_sub_right (cube_mono hsu).le 2))) hd'.le
  have key : (z-s)*(u-s) = 3*s^2 - 2*Y s*m := by
    dsimp [z,m]
    have hne := hd'.ne'
    field_simp
    linear_combination Y_sq hu3.le - Y_sq hs3.le
  have hzs : z < s := by
    by_contra! h
    have hm' : m ≤ 3*s^2/(2*Y s) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hd'.le]
    have he := pow_le_pow_left₀ hm hm' 2
    dsimp [z] at h
    linarith [ub.1]
  refine ⟨z,hz,?_,hzs⟩
  have hsmall : m^2 ≤ 2*(u-s) := by
    dsimp [z] at hzs
    linarith [ub.2.1]
  have hbig : 8*(Y s)^2 < (u-s)*(s-a)^2 := by
    rw [← div_lt_iff₀ (by positivity)]
    linarith [ub.2.2]
  have hsq : (2*Y s*m)^2 < ((s-a)*(u-s))^2 := calc
    _ = 4*(Y s)^2*m^2 := by ring
    _ ≤ 4*(Y s)^2*(2*(u-s)) := by gcongr
    _ = 8*(Y s)^2*(u-s) := by ring
    _ < (u-s)*(s-a)^2*(u-s) := mul_lt_mul_of_pos_right hbig hd'
    _ = _ := by ring
  have hlt : 2*Y s*m < (s-a)*(u-s) := by
    nlinarith [mul_pos hd hd']
  apply lt_of_mul_lt_mul_right _ hd'.le
  nlinarith [sq_nonneg s]

private lemma dense_x {a : ℝ} (ha : 2 ≤ a^3) : a ∈ closure S := by
  let D := closure S ∩ Ici a
  have hd : IsClosed D := isClosed_closure.inter isClosed_Ici
  have hb : BddBelow D := ⟨a, fun _ h => h.2⟩
  obtain ⟨u,hu,hau⟩ := not_bddAbove_iff.mp unbounded a
  have hs := hd.csInf_mem ⟨u,subset_closure hu,hau.le⟩ hb
  rcases (show a ≤ sInf D from hs.2).eq_or_lt with e|e
  · exact e.symm ▸ hs.1
  obtain ⟨z,hz,haz,hzs⟩ := step_left ha e hs.1
  exact (hzs.not_ge (csInf_le hb (show z ∈ D from ⟨hz,haz.le⟩))).elim

/- 用 (y,z) 作为全局光滑坐标。 -/
private def poly : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 - 2)

private lemma on_surface (p : Space) :
    p ∈ locus poly ↔ p 1 ^ 2 = p 0 ^ 3 - 2 := by
  simp [locus, value, poly, MvPolynomial.eval₂_sub, sub_eq_zero]

private def graphMap (p : Plane) : Space :=
  ![(p 0 ^ 2 + 2) ^ ((3 : ℝ)⁻¹), p 0, p 1]

private def proj (p : Space) : Plane := ![p 1, p 2]

private lemma graph_smooth : ContDiff ℝ ∞ graphMap := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun t : Plane => (t 0 ^ 2 + 2) ^ ((3 : ℝ)⁻¹))
    apply ContDiff.rpow_const_of_ne
    · fun_prop
    · intro x; positivity
  · change ContDiff ℝ ∞ (fun t : Plane => t 0)
    fun_prop
  · change ContDiff ℝ ∞ (fun t : Plane => t 1)
    fun_prop

private lemma graph_mem (t : Plane) : graphMap t ∈ locus poly := by
  rw [on_surface]
  change t 0 ^ 2 = ((t 0 ^ 2 + 2) ^ ((3 : ℝ)⁻¹)) ^ 3 - 2
  have h := Real.rpow_inv_natCast_pow (x := t 0 ^ 2 + 2) (n := 3)
    (by positivity) (by decide)
  push_cast at h
  rw [h, add_sub_cancel_right]

private lemma recover {p : Space} (hp : p ∈ locus poly) : graphMap (proj p) = p := by
  funext i
  fin_cases i
  · apply cube_mono.injective
    have h := (on_surface _).mp (graph_mem (proj p))
    change p 1 ^ 2 = graphMap (proj p) 0 ^ 3 - 2 at h
    change graphMap (proj p) 0 ^ 3 = p 0 ^ 3
    linarith [(on_surface p).mp hp]
  · rfl
  · rfl

private lemma smooth : smoothSurface (locus poly) := by
  refine ⟨⟨_, graph_mem 0⟩, fun p _ => ⟨univ,univ,graphMap,mem_univ p,
    isOpen_univ, isOpen_univ, graph_smooth.contDiffOn, fun t _ => ⟨graph_mem t,mem_univ _⟩,
    proj, ?_, fun _ _ => mem_univ _, ?_, fun _ h => recover h.1⟩⟩
  · apply ContDiff.contDiffOn
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun t : Space => t 1)
      fun_prop
    · change ContDiff ℝ ∞ (fun t : Space => t 2)
      fun_prop
  · intro t _
    funext i
    fin_cases i <;> rfl

private lemma rational_of_mem {x : ℝ} (h : x ∈ K) : ∃ q : ℚ, (q : ℝ) = x := by
  simpa using (RingHom.mem_fieldRange.mp h)

/- 同时逼近两支以及自由的第三坐标。 -/
private lemma dense : locus poly ⊆ closure (rationalPoints (locus poly)) := by
  intro p hp
  have he := (on_surface _).mp hp
  obtain ⟨e,heK,he2,hey⟩ : ∃ e ∈ K, e^2 = 1 ∧ e * Y (p 0) = p 1 := by
    rw [Y, ← he, Real.sqrt_sq_eq_abs]
    rcases le_total 0 (p 1) with h|h
    · exact ⟨1,K.one_mem,by norm_num,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,K.neg_mem K.one_mem,by norm_num,by simp [abs_of_nonpos h]⟩
  let F : ℝ × ℝ → Space := fun t => ![t.1, e * Y t.1, t.2]
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · change Continuous (fun t : ℝ × ℝ => e * Y t.1)
      unfold Y
      fun_prop
    · exact continuous_snd
  have him : F '' (S ×ˢ (K : Set ℝ)) ⊆ rationalPoints (locus poly) := by
    rintro _ ⟨⟨x,z⟩,⟨hx,hz⟩,rfl⟩
    refine ⟨(on_surface _).mpr ?_, ?_⟩
    · change (e * Y x)^2 = x^3 - 2
      obtain ⟨_, y, _, hy⟩ := hx
      rw [mul_pow, he2, one_mul]
      exact Y_sq (by nlinarith [sq_nonneg y])
    · intro i
      apply rational_of_mem
      fin_cases i
      · exact hx.1
      · exact K.mul_mem heK (Y_mem hx)
      · exact hz
  have hz : p 2 ∈ closure (K : Set ℝ) := by
    apply closure_mono _ (Rat.denseRange_cast (p 2))
    rintro _ ⟨q,rfl⟩
    exact RingHom.mem_fieldRange.mpr ⟨q, by simp⟩
  have hm : (p 0,p 2) ∈ closure (S ×ˢ (K : Set ℝ)) := by
    rw [closure_prod_eq]
    exact ⟨dense_x (by nlinarith [sq_nonneg (p 1)]), hz⟩
  have hfp : F (p 0,p 2) = p := by
    funext i
    fin_cases i
    · rfl
    · exact hey
    · rfl
  rw [← hfp]
  exact closure_mono him (mem_closure_image hF.continuousAt hm)

open Polynomial

/- 在直线上清除分母后，用多项式 Fermat 定理说明两个立方项成比例。
这一步不要求参数的两个端点处于同一连通分支。 -/
private lemma proportional (A B D : ℝ[X]) (hd : D ≠ 0) (h : A^3+B^3=D^3) :
    A.eval 0 * B.eval 1 = A.eval 1 * B.eval 0 := by
  by_cases ha : A = 0
  · simp [ha]
  by_cases hb : B = 0
  · simp [hb]
  obtain ⟨d,a,b,_,⟨ea,eb,_⟩,ua,ub,_⟩ :=
    fermatLastTheoremWith'_polynomial (k := ℝ) (n := 3) (by decide) (by norm_num)
      A B D ha hb hd h
  obtain ⟨r,_,er⟩ := Polynomial.isUnit_iff.mp ua
  obtain ⟨s,_,es⟩ := Polynomial.isUnit_iff.mp ub
  rw [ea,eb,← er,← es]
  simp only [eval_mul, eval_C]
  ring

private lemma cubic_identity {r x y : ℝ} (hr : r^2 = 6) (he : y^2 = x^3 - 2) :
    (r+y)^3 + (r-y)^3 = (r*x)^3 := by
  linear_combination (2*r - r*x^3)*hr + 6*r*he

private lemma rigid {I : Set ℝ} (hi : I.Infinite) (h0 : 0 ∈ I) (h1 : 1 ∈ I)
    (x y : ℝ → ℝ) (p q d : ℝ[X])
    (h : ∀ t ∈ I, d.eval t ≠ 0 ∧ p.eval t = x t * d.eval t ∧
      q.eval t = y t * d.eval t ∧ y t ^ 2 = x t ^ 3 - 2) :
    y 0 = y 1 := by
  let r := Real.sqrt 6
  have hr : r^2 = 6 := Real.sq_sqrt (by norm_num)
  have hr0 : r ≠ 0 := by unfold r; positivity
  let A := C r * d + q
  let B := C r * d - q
  let D := C r * p
  have hA : ∀ t ∈ I, A.eval t = (r + y t)*d.eval t := by
    intro t ht
    simp only [A,eval_add,eval_mul,eval_C,(h t ht).2.2.1,add_mul]
  have hB : ∀ t ∈ I, B.eval t = (r - y t)*d.eval t := by
    intro t ht
    simp only [B,eval_sub,eval_mul,eval_C,(h t ht).2.2.1,sub_mul]
  have hD : ∀ t ∈ I, D.eval t = (r * x t)*d.eval t := by
    intro t ht
    simp only [D,eval_mul,eval_C,(h t ht).2.1,mul_assoc]
  have hd : D ≠ 0 := by
    have hx : x 0 ≠ 0 := by
      have he := (h 0 h0).2.2.2
      intro e
      rw [e] at he
      nlinarith [sq_nonneg (y 0)]
    intro e
    have he := hD 0 h0
    rw [e,eval_zero] at he
    exact (mul_ne_zero (mul_ne_zero hr0 hx) (h 0 h0).1) he.symm
  have hid : A^3+B^3 = D^3 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hi.mono
    intro t ht
    change (A^3+B^3).eval t = (D^3).eval t
    simp only [eval_add,eval_pow,hA t ht,hB t ht,hD t ht]
    rw [mul_pow, mul_pow (r - y t), mul_pow (r*x t), ← add_mul,
      cubic_identity hr (h t ht).2.2.2]
  have e := proportional A B D hd hid
  rw [hA 0 h0, hB 1 h1, hA 1 h1, hB 0 h0] at e
  have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero' ℝ) hr0)
    (h 0 h0).1) (h 1 h1).1
  apply mul_left_cancel₀ hn
  linear_combination e

/- 二元多项式限制到过两个参数点的直线。 -/
private def line (v w : Plane) (t : ℝ) : Plane := fun i => v i + t*(w i - v i)

private lemma line_zero (v w : Plane) : line v w 0 = v := by
  ext i
  simp [line]

private lemma line_one (v w : Plane) : line v w 1 = w := by
  ext i
  simp [line]

private lemma restrict_poly (v w : Plane) (f : MvPolynomial (Fin 2) ℚ) :
    ∃ p : ℝ[X], ∀ t, p.eval t = value f (line v w t) := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨C (a : ℝ), fun t => by simp [value]⟩
  | add f g hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p+q, fun t => by rw [eval_add,hp,hq]; simp [value]⟩
  | mul_X f i hf =>
    obtain ⟨p,hp⟩ := hf
    refine ⟨p * (C (v i) + X*C (w i - v i)), fun t => ?_⟩
    rw [eval_mul,hp]
    simp [value,line,MvPolynomial.eval₂_mul]

private lemma constant_y {V : Set Plane} (ho : IsOpen V) (g : Plane → Space)
    (hg : MapsTo g V (locus poly)) (P Q : Fin 3 → MvPolynomial (Fin 2) ℚ)
    (hr : ∀ t ∈ V, ∀ i, value (Q i) t ≠ 0 ∧ g t i = value (P i) t / value (Q i) t)
    {v w : Plane} (hv : v ∈ V) (hw : w ∈ V) : g v 1 = g w 1 := by
  let I := line v w ⁻¹' V
  have h0 : 0 ∈ I := by simpa [I, line_zero] using hv
  have h1 : 1 ∈ I := by simpa [I, line_one] using hw
  have hI : I.Infinite := by
    have hc : Continuous (line v w) := by unfold line; fun_prop
    exact infinite_of_mem_nhds 0 ((ho.preimage hc).mem_nhds h0)
  obtain ⟨p,hp⟩ := restrict_poly v w (P 0)
  obtain ⟨q,hq⟩ := restrict_poly v w (P 1)
  obtain ⟨a,ha⟩ := restrict_poly v w (Q 0)
  obtain ⟨b,hb⟩ := restrict_poly v w (Q 1)
  suffices g (line v w 0) 1 = g (line v w 1) 1 by rwa [line_zero,line_one] at this
  refine rigid hI h0 h1 (fun t => g (line v w t) 0) (fun t => g (line v w t) 1)
    (p*b) (q*a) (a*b) ?_
  intro t ht
  have ht' : line v w t ∈ V := ht
  obtain ⟨ha0,hx⟩ := hr _ ht' 0
  obtain ⟨hb0,hy⟩ := hr _ ht' 1
  simp only [eval_mul,ha,hb,hp,hq]
  refine ⟨mul_ne_zero ha0 hb0, ?_, ?_, (on_surface _).mp (hg ht')⟩
  · rw [← mul_assoc, ← (eq_div_iff ha0).mp hx]
  · rw [mul_comm (value (Q 0) _), ← mul_assoc, ← (eq_div_iff hb0).mp hy]

private lemma no_chart : ¬ rationalChart (locus poly) := by
  rintro ⟨W,V,g,⟨v,hv⟩,⟨ho,hV,_,hg,h,_,hh,_,hinv⟩,P,Q,hr⟩
  let f : ℝ → Space := fun t => graphMap ![t,g v 2]
  have hcont : Continuous f := by
    refine graph_smooth.continuous.comp (f := fun t : ℝ => ![t,g v 2]) ?_
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have hmem : g v 1 ∈ f ⁻¹' W := by
    change graphMap (proj (g v)) ∈ W
    rw [recover (hg hv).1]
    exact (hg hv).2
  obtain ⟨a,ha,b,hb,hne⟩ :=
    (infinite_of_mem_nhds _ ((ho.preimage hcont).mem_nhds hmem)).nontrivial
  have fa : f a ∈ locus poly ∩ W := ⟨graph_mem _,ha⟩
  have fb : f b ∈ locus poly ∩ W := ⟨graph_mem _,hb⟩
  have he := constant_y hV g (fun _ ht => (hg ht).1) P Q hr (hh fa) (hh fb)
  rw [hinv fa,hinv fb] at he
  exact hne he

end

end MordellCylinder

open MordellCylinder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204275_c2.main) := by
  intro h
  exact no_chart (h poly smooth dense)
