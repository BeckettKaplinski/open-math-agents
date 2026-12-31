import OMAStatements.S_mo_282899_c2

open Metric Set
open scoped RealInnerProductSpace
open OMA.S_mo_282899_c2

namespace BallSections

variable {n : ℕ} {ι : Type} {u : ι → Space n} {r : ι → ℝ}

/- 在单位方向上配方，得到一维闭区间。 -/
private theorem on_line {v a : Space n} {R : ℝ} (hv : ‖v‖ = 1) (hR : 0 ≤ R) (t : ℝ) :
    t • v ∈ closedBall a R ↔ 0 ≤ discr v a R ∧ lo v a R ≤ t ∧ t ≤ hi v a R := by
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hR,
    norm_sub_sq_real, real_inner_smul_left, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  have hq : t ^ 2 - 2 * (t * ⟪v, a⟫) + ‖a‖ ^ 2 ≤ R ^ 2 ↔
      (t - ⟪v, a⟫) ^ 2 ≤ discr v a R := by
    unfold discr
    constructor <;> intro h <;> linarith
  rw [hq]
  unfold lo hi
  constructor
  · intro ht
    have hd := (sq_nonneg _).trans ht
    obtain ⟨hl, hu⟩ := (Real.sq_le hd).mp ht
    exact ⟨hd, by linarith, by linarith⟩
  · rintro ⟨hd, hl, hu⟩
    exact (Real.sq_le hd).mpr ⟨by linarith, by linarith⟩

private theorem common_interval [Nonempty ι] {l b : ι → ℝ}
    (h : ∀ i j, l i ≤ b j) :
    (∀ i, l i ≤ ⨆ j, l j) ∧ (⨆ j, l j) ≤ (⨅ j, b j) ∧ (∀ i, (⨅ j, b j) ≤ b i) := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  have hl : BddAbove (range l) := ⟨b k, by rintro _ ⟨i, rfl⟩; exact h i k⟩
  have hb : BddBelow (range b) := ⟨l k, by rintro _ ⟨i, rfl⟩; exact h k i⟩
  exact ⟨le_ciSup hl, ciSup_le fun i => le_ciInf (h i), ciInf_le hb⟩

private theorem endpoints_subset [Nonempty ι] (hr : ∀ i, 0 ≤ r i) :
    endpoints u r ⊆ ⋂ i, closedBall (u i) (r i) := by
  rintro x (⟨rfl, hx⟩ | ⟨v, hv, hd, h, hpos⟩)
  · exact mem_iInter.mpr fun i => by simpa [mem_closedBall] using hx i
  obtain ⟨hl, hlb, hb⟩ := common_interval h
  refine mem_iInter.mpr fun i => ?_
  rcases hpos with rfl | rfl
  · exact (on_line hv (hr i) _).mpr ⟨hd i, hl i, hlb.trans (hb i)⟩
  · exact (on_line hv (hr i) _).mpr ⟨hd i, (hl i).trans hlb, hb i⟩

private theorem sections_hull [Nonempty ι] (hr : ∀ i, 0 ≤ r i) :
    convexHull ℝ (endpoints u r) = ⋂ i, closedBall (u i) (r i) := by
  refine Subset.antisymm (convexHull_min (endpoints_subset hr)
    (convex_iInter fun i => convex_closedBall _ _)) ?_
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    exact subset_convexHull ℝ _ (Or.inl ⟨rfl, fun i => by
      simpa [mem_closedBall] using mem_iInter.mp hx i⟩)
  let v := NormedSpace.normalize x
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize hx0
  have hline (i : ι) := (on_line (a := u i) hv (hr i) ‖x‖).mp
    (by rw [show ‖x‖ • v = x from NormedSpace.norm_smul_normalize x]
        exact mem_iInter.mp hx i)
  let L := ⨆ i, lo v (u i) (r i)
  let U := ⨅ i, hi v (u i) (r i)
  have hL : L ≤ ‖x‖ := ciSup_le fun i => (hline i).2.1
  have hU : ‖x‖ ≤ U := le_ciInf fun i => (hline i).2.2
  have hd := fun i => (hline i).1
  have hcross := fun i j => (hline i).2.1.trans (hline j).2.2
  have el : L • v ∈ endpoints u r := Or.inr ⟨v, hv, hd, hcross, Or.inl rfl⟩
  have eu : U • v ∈ endpoints u r := Or.inr ⟨v, hv, hd, hcross, Or.inr rfl⟩
  obtain ⟨a, b, ha, hb, hab, ht⟩ := (Convex.mem_Icc (hL.trans hU)).mp ⟨hL, hU⟩
  have hm := (convex_convexHull ℝ (endpoints u r)) (subset_convexHull ℝ _ el)
    (subset_convexHull ℝ _ eu) ha hb hab
  rw [smul_smul, smul_smul, ← add_smul, ht, show ‖x‖ • v = x from
    NormedSpace.norm_smul_normalize x] at hm
  exact hm

variable {S P : Set (Space n)}

/- 先在紧的交集上取最大值，再移到一个端点，无需假设端点集闭。 -/
private theorem fixed_center (hK : IsCompact S) (hne : S.Nonempty)
    (hull : convexHull ℝ P = S) (c : Space n) :
    g S c = sSup ((fun x => dist x c) '' P) ∧
    (∃ x ∈ P, g S c = dist x c) ∧ (∀ R, S ⊆ closedBall c R ↔ g S c ≤ R) := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne
    (f := fun x => dist x c) (by fun_prop)
  have hsub : P ⊆ S := hull ▸ subset_convexHull ℝ P
  have hleast : IsLeast {R : ℝ | S ⊆ closedBall c R} (dist x c) :=
    ⟨fun _ hy => mem_closedBall.mpr (hmax hy), fun _ h => mem_closedBall.mp (h hx)⟩
  have hg : g S c = dist x c := hleast.csInf_eq
  obtain ⟨y, hy, hxy⟩ := convexHull_exists_dist_ge
    (show x ∈ convexHull ℝ P by rwa [hull]) c
  have heq : dist y c = dist x c := le_antisymm (hmax (hsub hy)) hxy
  have hgreat : IsGreatest ((fun p => dist p c) '' P) (dist x c) := by
    refine ⟨⟨y, hy, heq⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hmax (hsub hp)
  rw [hg, hgreat.csSup_eq]
  exact ⟨rfl, ⟨y, hy, heq.symm⟩, fun _ =>
    ⟨fun h => mem_closedBall.mp (h hx), fun h _ hp => mem_closedBall.mpr ((hmax hp).trans h)⟩⟩

private theorem radius_lipschitz
    (h : ∀ c R, S ⊆ closedBall c R ↔ g S c ≤ R) : LipschitzWith 1 (g S) := by
  have aux (c d : Space n) : g S c ≤ g S d + dist d c := by
    refine (h c _).mp fun x hx => mem_closedBall.mpr ?_
    exact (dist_triangle x d c).trans (add_le_add_left
      (mem_closedBall.mp (((h d _).mpr le_rfl) hx)) _)
  apply LipschitzWith.of_dist_le_mul
  intro c d
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have hcd := aux c d
  rw [dist_comm d c] at hcd
  constructor <;> linarith [aux d c]

/- 闭凸包中每个点编码一阶矩和二阶矩。对固定的 c，方差加上
均值到 c 的距离平方是这两个矩的仿射函数。 -/
private theorem compact_moments (hK : IsCompact S) (hsub : P ⊆ S) :
    IsCompact (momentHull P) := by
  have h := hK.image (f := fun x => (x, ‖x‖ ^ 2)) (by fun_prop)
  exact (isBounded_convexHull.mpr (h.isBounded.subset (image_mono hsub))).isCompact_closure

private theorem lift_mem {x : Space n} (hx : x ∈ P) : (x, ‖x‖ ^ 2) ∈ momentHull P :=
  subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hx))

private theorem moment_bound {c : Space n} {R : ℝ} (h : P ⊆ closedBall c R)
    {z : Space n × ℝ} (hz : z ∈ momentHull P) :
    variance z + dist z.1 c ^ 2 ≤ R ^ 2 := by
  let T := {w : Space n × ℝ | w.2 - 2 * ⟪w.1, c⟫ + ‖c‖ ^ 2 ≤ R ^ 2}
  have ht : IsClosed T := isClosed_le (by fun_prop) continuous_const
  have hc : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    change x.2 - 2 * ⟪x.1, c⟫ + ‖c‖ ^ 2 ≤ R ^ 2 at hx
    change y.2 - 2 * ⟪y.1, c⟫ + ‖c‖ ^ 2 ≤ R ^ 2 at hy
    change a * x.2 + b * y.2 - 2 * ⟪a • x.1 + b • y.1, c⟫ + ‖c‖ ^ 2 ≤ R ^ 2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun t : ℝ => t * (‖c‖ ^ 2 - R ^ 2)) hab]
  have hi : (fun x => (x, ‖x‖ ^ 2)) '' P ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    change ‖x‖ ^ 2 - 2 * ⟪x, c⟫ + ‖c‖ ^ 2 ≤ R ^ 2
    rw [← norm_sub_sq_real, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp (h hx)) 2
  have hw : z ∈ T := closure_minimal (convexHull_min hi hc) ht hz
  change z.2 - 2 * ⟪z.1, c⟫ + ‖c‖ ^ 2 ≤ R ^ 2 at hw
  rw [variance, dist_eq_norm, norm_sub_sq_real]
  linarith

/- 将权重 t 分给一个新端点后的方差增量。 -/
private theorem variance_step (z : Space n × ℝ) (x : Space n) (t : ℝ) :
    variance ((1 - t) • z + t • (x, ‖x‖ ^ 2)) =
      variance z + t * (dist x z.1 ^ 2 - variance z - dist x z.1 ^ 2 * t) := by
  change (1 - t) * z.2 + t * ‖x‖ ^ 2 - ‖(1 - t) • z.1 + t • x‖ ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x z.1, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, variance]
  ring

/- 若有端点在候选包围球外，分给它足够小的正权重就会严格增大方差。 -/
private theorem max_encloses {z : Space n × ℝ} (hz : z ∈ momentHull P)
    (hmax : IsMaxOn variance (momentHull P) z) {x : Space n} (hx : x ∈ P) :
    dist x z.1 ^ 2 ≤ variance z := by
  by_contra! h
  obtain ⟨s, hs, hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr h) (dist x z.1 ^ 2)
  let t := min s 1
  have ht : 0 < t := lt_min hs zero_lt_one
  have h1 : t ≤ 1 := min_le_right _ _
  have htiny : dist x z.1 ^ 2 * t < dist x z.1 ^ 2 - variance z :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)) hsmall
  have hc : Convex ℝ (momentHull P) := (convex_convexHull ℝ _).closure
  have hw := hc hz (lift_mem hx) (sub_nonneg.mpr h1) ht.le (sub_add_cancel 1 t)
  have hle : variance ((1 - t) • z + t • (x, ‖x‖ ^ 2)) ≤ variance z := hmax hw
  rw [variance_step] at hle
  exact (lt_add_of_pos_right _ (mul_pos ht (sub_pos.mpr htiny))).not_ge hle

private theorem optimize (hK : IsCompact S) (hsub : P ⊆ S)
    (hfar : ∀ c, ∃ x ∈ P, g S c = dist x c)
    (hcover : ∀ c, S ⊆ closedBall c (g S c)) :
    let H := momentHull P
    let V := sSup (variance '' H)
    sInf (range (g S)) = Real.sqrt V ∧
    (∃ z ∈ H, variance z = V) ∧
    (∀ z ∈ H, variance z = V →
      (∀ c, V + dist z.1 c ^ 2 ≤ g S c ^ 2) ∧
      (∀ c, g S c = Real.sqrt V ↔ c = z.1)) := by
  intro H V
  obtain ⟨p, hp, -⟩ := hfar 0
  have hne : H.Nonempty := ⟨_, lift_mem hp⟩
  have hcont : Continuous (variance (n := n)) := by unfold variance; fun_prop
  obtain ⟨w, hw, hmax⟩ := (compact_moments hK hsub).exists_isMaxOn hne hcont.continuousOn
  have hgreat : IsGreatest (variance '' H) (variance w) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  have hwV : variance w = V := hgreat.csSup_eq.symm
  have hV : 0 ≤ V := by
    rw [← hwV]
    have hb : variance (p, ‖p‖ ^ 2) ≤ variance w := hmax (lift_mem hp)
    simpa [variance] using hb
  have bound (z : Space n × ℝ) (hz : z ∈ H) (he : variance z = V) (c : Space n) :
      V + dist z.1 c ^ 2 ≤ g S c ^ 2 := by
    rw [← he]
    exact moment_bound (hsub.trans (hcover c)) hz
  have lower (c : Space n) : Real.sqrt V ≤ g S c := by
    obtain ⟨x, _, hx⟩ := hfar c
    have hn : 0 ≤ g S c := hx.symm ▸ dist_nonneg
    exact (Real.sqrt_le_left hn).mpr
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (bound w hw hwV c))
  have optimal (z : Space n × ℝ) (hz : z ∈ H) (he : variance z = V) :
      g S z.1 = Real.sqrt V := by
    have hm : IsMaxOn variance H z := by
      intro y hy
      exact (hmax hy).trans_eq (hwV.trans he.symm)
    obtain ⟨x, hx, hdist⟩ := hfar z.1
    refine le_antisymm ?_ (lower z.1)
    rw [hdist]
    exact (Real.le_sqrt dist_nonneg hV).mpr ((max_encloses hz hm hx).trans_eq he)
  have hleast : IsLeast (range (g S)) (Real.sqrt V) := by
    refine ⟨⟨w.1, optimal w hw hwV⟩, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact lower c
  refine ⟨hleast.csInf_eq, ⟨w, hw, hwV⟩, fun z hz he => ⟨bound z hz he, ?_⟩⟩
  intro c
  constructor
  · intro hc
    have hb := bound z hz he c
    rw [hc, Real.sq_sqrt hV] at hb
    by_contra hne'
    have hd : 0 < dist z.1 c ^ 2 := pow_pos (dist_pos.mpr (Ne.symm hne')) 2
    exact (lt_add_of_pos_right V hd).not_ge hb
  · rintro rfl
    exact optimal z hz he

end BallSections

open BallSections

theorem OMA.solution : type_of% @OMA.S_mo_282899_c2.main := by
  intro n ι hι u r S P H V hne
  obtain ⟨p, hp⟩ := hne
  have hr (i : ι) : 0 ≤ r i := dist_nonneg.trans (mem_closedBall.mp (mem_iInter.mp hp i))
  let k : ι := Classical.choice hι
  have hK : IsCompact S := (isCompact_closedBall (u k) (r k)).of_isClosed_subset
    (isClosed_iInter fun _ => isClosed_closedBall) (iInter_subset _ k)
  have hull : convexHull ℝ P = S := sections_hull hr
  have hfixed := fixed_center hK ⟨p, hp⟩ hull
  have hrad := fun c => (hfixed c).2.2
  exact ⟨hull, hfixed, radius_lipschitz hrad, optimize hK (endpoints_subset hr)
    (fun c => (hfixed c).2.1) (fun c => (hrad c _).mpr le_rfl)⟩
