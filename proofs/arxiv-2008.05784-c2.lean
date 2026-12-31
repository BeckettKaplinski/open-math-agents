import OMAStatements.S_arxiv_2008_05784_c2

open OMA.S_arxiv_2008_05784_c2
open Set Filter Topology

namespace RobustLCP

variable {n k : ℕ} {M : Mat n} {B : Fin k → Mat n} {q : Vec n}
  {p : Policy n k} {h : ℕ} {x : Vec k} {i : Fin n}

lemma boxZero : Box (0 : Vec k) := by simp [Box]

lemma boxNeg (hx : Box x) : Box (-x) := by
  intro l
  simpa using hx l

lemma boxHalf (hx : Box x) : Box ((1/2 : ℝ) • x) := by
  intro l
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  norm_num
  linarith [hx l]

lemma boxCompact : IsCompact {x : Vec k | Box x} := by
  have he : {x : Vec k | Box x} = Icc (-1) 1 := by
    ext x
    simp [Box, abs_le, Pi.le_def, forall_and]
  rw [he]
  exact isCompact_Icc

/- 二次项在 x·g 中恰好出现两次。 -/
lemma polar (M : Mat n) (B : Fin k → Mat n) (q : Vec n) (p : Policy n k)
    (i : Fin n) (x : Vec k) :
    c M B q p i x + ∑ l, x l * g M B p i x l = 2 * w M B q p x i := by
  have hs : ∑ l, x l * g M B p i x l =
      ∑ j, ((entry M B x i j - M i j) * z p x j +
        entry M B x i j * (z p x j - p.1 j)) := by
    simp only [g, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have he : entry M B x i j - M i j = ∑ l, x l * B l i j := by
      simp [entry]
    have hz : z p x j - p.1 j = ∑ l, p.2 j l * x l := by simp [z]
    rw [he, hz, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hs]
  unfold c w
  rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg (2 * q i + ·) (Finset.sum_congr rfl fun j _ => by ring)

noncomputable def shift (x : Vec k) (l : Fin k) (t : ℝ) : Vec k :=
  fun b => x b + if b = l then t else 0

lemma shiftEntry (M : Mat n) (B : Fin k → Mat n) (x : Vec k) (l : Fin k)
    (t : ℝ) (i j : Fin n) :
    entry M B (shift x l t) i j = entry M B x i j + t * B l i j := by
  simp [entry, shift, add_mul, ite_mul, Finset.sum_add_distrib, add_assoc]

lemma shiftZ (p : Policy n k) (x : Vec k) (l : Fin k) (t : ℝ) (i : Fin n) :
    z p (shift x l t) i = z p x i + t * p.2 i l := by
  simp [z, shift, mul_add, mul_ite, Finset.sum_add_distrib, add_assoc, mul_comm t]

lemma derivRow (M : Mat n) (B : Fin k → Mat n) (q : Vec n) (p : Policy n k)
    (x : Vec k) (l : Fin k) (i : Fin n) :
    HasDerivAt (fun t => w M B q p (shift x l t) i) (g M B p i x l) 0 := by
  unfold w g
  simp_rw [shiftEntry, shiftZ]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro j _
  simpa using! ((((hasDerivAt_id' (0 : ℝ)).mul_const (B l i j)).const_add
    (entry M B x i j)).mul (((hasDerivAt_id' (0 : ℝ)).mul_const (p.2 j l)).const_add
      (z p x j)))

lemma stationary {σ : ℝ} (hσ : σ ≠ 0) (hx : Box x)
    (hm : IsMinOn (fun u => σ * w M B q p u i) {u | Box u} x)
    (l : Fin k) (hl : |x l| < 1) : g M B p i x l = 0 := by
  have hloc : IsLocalMin (fun t => σ * w M B q p (shift x l t) i) 0 := by
    have hs : shift x l 0 = x := by ext; simp [shift]
    have he : ∀ᶠ t : ℝ in 𝓝 0, |x l + t| < 1 :=
      (show Continuous (fun t : ℝ => |x l + t|) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using hl))
    filter_upwards [he] with t ht
    change σ * w M B q p (shift x l 0) i ≤ σ * w M B q p (shift x l t) i
    rw [hs]
    apply hm
    intro b
    by_cases hb : b = l
    · subst b
      simpa [shift] using ht.le
    · simpa [shift, hb] using hx b
  exact (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero
    ((derivRow M B q p x l i).const_mul σ))).resolve_left hσ

lemma faceIff {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ badFace M B q p i σ ↔ ∀ u, Box u → 0 ≤ σ * w M B q p u i := by
  constructor
  · intro hgood u hu
    by_contra! hneg
    have hc : Continuous (fun v => σ * w M B q p v i) := by
      unfold w entry z
      fun_prop
    obtain ⟨v, hv, hm⟩ := boxCompact.exists_isMinOn ⟨u, hu⟩ hc.continuousOn
    apply hgood
    refine ⟨v, fun l => v l * g M B p i v l, ?_, ?_⟩
    · intro l
      by_cases a : v l = 1
      · exact Or.inl ⟨a, by simp [a]⟩
      by_cases b : v l = -1
      · exact Or.inr (Or.inl ⟨b, by simp [b]⟩)
      have hb : Box v := hv
      have hl : |v l| < 1 := abs_lt.mpr
        ⟨lt_of_le_of_ne (abs_le.mp (hb l)).1 (Ne.symm b),
         lt_of_le_of_ne (abs_le.mp (hb l)).2 a⟩
      have hgl := stationary hσ hb hm l hl
      exact Or.inr (Or.inr ⟨hb l, hgl, by simp [hgl]⟩)
    · rw [polar]
      have hvneg : σ * w M B q p v i < 0 := lt_of_le_of_lt (hm hu) hneg
      linarith
  · rintro hnon ⟨v, s, hvs, hv⟩
    have hb : Box v := by
      intro l
      rcases hvs l with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · simp [e]
      · simp [e]
      · exact e
    have hs : s = fun l => v l * g M B p i v l := by
      funext l
      rcases hvs l with ⟨a, b⟩ | ⟨a, b⟩ | ⟨_, a, b⟩
      · rw [b, a, one_mul]
      · rw [b, a, neg_one_mul]
      · rw [b, a, mul_zero]
    rw [hs, polar] at hv
    linarith [hnon v hb]

lemma zScale (p : Policy n k) (x : Vec k) (a : ℝ) (i : Fin n) :
    z p (a • x) i = p.1 i + a * (z p x i - p.1 i) := by
  simp [z, Finset.mul_sum, mul_left_comm a]

lemma entryScale (M : Mat n) (B : Fin k → Mat n) (x : Vec k) (a : ℝ) (i j : Fin n) :
    entry M B (a • x) i j = M i j + a * (entry M B x i j - M i j) := by
  simp [entry, Finset.mul_sum, mul_assoc]

lemma affineBound :
    (∀ x : Vec k, Box x → 0 ≤ z p x i) ↔ (∑ l, |p.2 i l|) ≤ p.1 i := by
  constructor
  · intro hz
    let v : Vec k := fun l => if 0 ≤ p.2 i l then -1 else 1
    have hv : Box v := by intro l; unfold v; split <;> norm_num
    have he : ∑ l, p.2 i l * v l = -∑ l, |p.2 i l| := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : 0 ≤ p.2 i l
      · simp [v, hl, abs_of_nonneg hl]
      · simp [v, hl, abs_of_neg (not_le.mp hl)]
    have := hz v hv
    unfold z at this
    linarith
  · intro h x hx
    have he : -(∑ l, |p.2 i l|) ≤ ∑ l, p.2 i l * x l := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro l _
      apply (abs_le.mp ?_).1
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx l)
    unfold z
    linarith

lemma zeroRow (hz : ∀ u : Vec k, Box u → 0 ≤ z p u i)
    (hr : p.1 i = 0) (hx : Box x) : z p x i = 0 := by
  have he := zScale p x (-1) i
  rw [neg_one_smul] at he
  linarith [hz x hx, hz (-x) (boxNeg hx)]

/- 由沿直线的二次插值，从三个内点恢复边界上的残差。 -/
lemma interp (M : Mat n) (B : Fin k → Mat n) (q : Vec n) (p : Policy n k)
    (x : Vec k) (i : Fin n) :
    w M B q p x i + 3 * w M B q p 0 i =
      3 * w M B q p ((1/2:ℝ) • x) i + w M B q p ((1/2:ℝ) • (-x)) i := by
  have hneg : (1/2:ℝ) • (-x) = (-(1/2):ℝ) • x := by simp
  rw [hneg]
  unfold w
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) (ι := Fin n) rfl
    (f := fun j => entry M B x i j * z p x j + 3 * (entry M B 0 i j * z p 0 j))
    (g := fun j => 3 * (entry M B ((1/2:ℝ) • x) i j * z p ((1/2:ℝ) • x) j) +
      entry M B ((-(1/2):ℝ) • x) i j * z p ((-(1/2):ℝ) • x) j)
    (by
      intro j _
      simp only [entryScale, zScale, show entry M B 0 i j = M i j by simp [entry],
        show z p 0 j = p.1 j by simp [z]]
      ring)
  simp only [Finset.sum_add_distrib] at hs
  linarith only [hs]

lemma active (hp : p ∈ policies M B q h) (hr : p.1 i ≠ 0)
    (hx : Box x) : w M B q p x i = 0 := by
  have h0 : z p 0 i = p.1 i := by simp [z]
  have hw0 := (mul_eq_zero.mp (hp.2 0 boxZero i).2.2).resolve_left (h0 ▸ hr)
  have hrp : 0 < p.1 i := lt_of_le_of_ne (h0 ▸ (hp.2 0 boxZero i).1) (Ne.symm hr)
  have half : ∀ u, Box u → w M B q p ((1/2 : ℝ) • u) i = 0 := by
    intro u hu
    have hz : 0 < z p ((1/2 : ℝ) • u) i := by
      rw [zScale]
      linarith [(hp.2 u hu i).1]
    exact (mul_eq_zero.mp (hp.2 _ (boxHalf hu) i).2.2).resolve_left hz.ne'
  linarith only [interp M B q p x i, hw0, half x hx, half (-x) (boxNeg hx)]

lemma characterize : p ∈ policies M B q h ↔ passes M B q h p := by
  constructor
  · intro hp
    refine ⟨hp.1, fun i => ⟨affineBound.mp (fun u hu => (hp.2 u hu i).1), ?_, ?_⟩⟩
    · apply (faceIff one_ne_zero).mpr
      intro u hu
      simpa using (hp.2 u hu i).2.1
    · by_cases hr : p.1 i = 0
      · exact Or.inl hr
      refine Or.inr ((faceIff (by norm_num : (-1:ℝ) ≠ 0)).mpr ?_)
      intro u hu
      rw [active hp hr hu, mul_zero]
  · rintro ⟨hh, hp⟩
    refine ⟨hh, fun u hu i => ?_⟩
    obtain ⟨hb, hg, hd⟩ := hp i
    have hz := affineBound.mpr hb
    have hw := (faceIff one_ne_zero).mp hg u hu
    rw [one_mul] at hw
    refine ⟨hz u hu, hw, ?_⟩
    rcases hd with hr | hd
    · rw [zeroRow hz hr hu, zero_mul]
    · have hneg := (faceIff (by norm_num : (-1:ℝ) ≠ 0)).mp hd u hu
      have he : w M B q p u i = 0 := by linarith
      rw [he, mul_zero]

lemma difference (M : Mat n) (B : Fin k → Mat n) (q : Vec n) (p r : Policy n k)
    (x : Vec k) (i : Fin n) :
    w M B q p x i - w M B q r x i =
      ∑ j, entry M B x i j * (z p x j - z r x j) := by
  simp [w, mul_sub, Finset.sum_sub_distrib]

lemma nominal {r : Policy n k} (hM : PSign M) (hp : p ∈ policies M B q h)
    (hr : r ∈ policies M B q h) : p.1 = r.1 := by
  have he : z p 0 - z r 0 = 0 := by
    apply hM
    intro i
    have hd := difference M B q p r 0 i
    have he0 (j : Fin n) : entry M B 0 i j = M i j := by simp [entry]
    simp only [he0] at hd
    simp only [Pi.sub_apply]
    rw [← hd]
    obtain ⟨a,b,c₁⟩ := hp.2 0 boxZero i
    obtain ⟨d,e,c₂⟩ := hr.2 0 boxZero i
    nlinarith only [c₁, c₂, mul_nonneg a e, mul_nonneg d b]
  funext i
  simpa [z] using congrFun (sub_eq_zero.mp he) i

/- 在 x 和 -x 相减，消去扰动矩阵乘策略斜率产生的二次项。 -/
lemma symmetricDiff {r : Policy n k} (he : p.1 = r.1) (M : Mat n)
    (B : Fin k → Mat n) (q : Vec n) (x : Vec k) (i : Fin n) :
    (w M B q p x i - w M B q r x i) - (w M B q p (-x) i - w M B q r (-x) i) =
      2 * ∑ j, M i j * (z p x j - z r x j) := by
  rw [difference, difference, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← neg_one_smul ℝ x, entryScale, zScale, zScale, he]
  ring

lemma uniqueVec {r : Policy n k} (hM : PSign M) (hp : p ∈ policies M B q h)
    (hr : r ∈ policies M B q h) (hx : Box x) : z p x = z r x := by
  have he := nominal hM hp hr
  apply sub_eq_zero.mp
  apply hM
  intro i
  simp only [Pi.sub_apply]
  by_cases hi : p.1 i = 0
  · have hz := zeroRow (p := p) (fun u hu => (hp.2 u hu i).1) hi hx
    have hz' := zeroRow (p := r) (fun u hu => (hr.2 u hu i).1) (he ▸ hi) hx
    simp [hz, hz']
  · have hi' : r.1 i ≠ 0 := by rw [← he]; exact hi
    have hd := symmetricDiff he M B q x i
    rw [active hp hi hx, active hr hi' hx, active hp hi (boxNeg hx),
      active hr hi' (boxNeg hx)] at hd
    have hz : (∑ j, M i j * (z p x j - z r x j)) = 0 := by linarith
    rw [hz, mul_zero]

lemma uniquePolicy (hM : PSign M) : (policies M B q h).Subsingleton := by
  intro p hp r hr
  have he := nominal hM hp hr
  refine Prod.ext he ?_
  funext i l
  let v : Vec k := fun b => if b = l then 1 else 0
  have hv : Box v := by intro b; unfold v; split <;> norm_num
  have hz := congrFun (uniqueVec hM hp hr hv) i
  simpa [z, v, he, mul_ite] using hz

/- 三维及以上可选取一行非零扰动，同时消去两个候选向量。 -/
lemma commonKernel (hn : 3 ≤ n) (u v : Vec n) :
    ∃ b : Vec n, b ≠ 0 ∧ (∑ j, b j * u j) = 0 ∧ (∑ j, b j * v j) = 0 := by
  let F : Vec n →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun b => (∑ j, b j * u j, ∑ j, b j * v j)
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }
  have hi : ¬ Function.Injective F := by
    intro hf
    have hle := LinearMap.finrank_le_finrank_of_injective hf
    simp [Vec, Module.finrank_prod] at hle
    omega
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨x,y,he,hnz⟩ := hi
  have hzero : F (x - y) = 0 := by rw [map_sub, he, sub_self]
  exact ⟨x - y, sub_ne_zero.mpr hnz, congrArg Prod.fst hzero, congrArg Prod.snd hzero⟩

lemma staticMem {u b : Vec n} (hb : (∑ j, b j * u j) = 0)
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ q i + ∑ j, M i j * u j)
    (hc : ∀ i, u i * (q i + ∑ j, M i j * u j) = 0) :
    (u, 0) ∈ policies M (fun _ : Fin 1 => Matrix.of (fun _ j => b j)) q h := by
  refine ⟨by simp, fun x _ i => ?_⟩
  have he : (∑ j, (M i j + x 0 * b j) * u j) = ∑ j, M i j * u j := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hb,
      mul_zero, add_zero]
  simpa [w, entry, z, he] using And.intro (hu i) (And.intro (hw i) (hc i))

lemma splitPair {a b : ℝ} (hab : a * b ≤ 0) :
    max a 0 * max b 0 = 0 := by
  rcases le_or_gt a 0 with ha | ha
  · simp [max_eq_right ha]
  · have hb : b ≤ 0 := le_of_not_gt fun hb => hab.not_gt (mul_pos ha hb)
    simp [max_eq_right hb]

lemma converse (hn : 3 ≤ n)
    (hall : ∀ B : Fin 1 → Mat n, B 0 ≠ 0 → ∀ q, (policies M B q h).Subsingleton) :
    PSign M := by
  intro d hd
  let u : Vec n := fun i => max (d i) 0
  let v : Vec n := fun i => max (-d i) 0
  let a : Vec n := fun i => ∑ j, M i j * d j
  let q₀ : Vec n := fun i => max (a i) 0 - ∑ j, M i j * u j
  have huv (j : Fin n) : u j - v j = d j := by
    unfold u v
    rcases le_total (d j) 0 with hj | hj
    · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj)]; ring
    · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj)]; ring
  have hw (i : Fin n) : q₀ i + ∑ j, M i j * u j = max (a i) 0 := by
    unfold q₀
    ring
  have hw' (i : Fin n) : q₀ i + ∑ j, M i j * v j = max (-a i) 0 := by
    have ha : (∑ j, M i j * u j) - (∑ j, M i j * v j) = a i := by
      rw [← Finset.sum_sub_distrib]
      simp only [← mul_sub, huv, a]
    have hh := hw i
    rcases le_total (a i) 0 with hi | hi
    · rw [max_eq_left (neg_nonneg.mpr hi)]
      rw [max_eq_right hi] at hh
      linarith
    · rw [max_eq_right (neg_nonpos.mpr hi)]
      rw [max_eq_left hi] at hh
      linarith
  obtain ⟨b, hb, hbu, hbv⟩ := commonKernel hn u v
  let B₀ : Fin 1 → Mat n := fun _ => Matrix.of (fun _ j => b j)
  have hB : B₀ 0 ≠ 0 := by
    intro he
    apply hb
    funext j
    exact congrArg (fun R : Mat n => R j j) he
  have hu : (u, 0) ∈ policies M B₀ q₀ h := by
    apply staticMem hbu (fun _ => le_max_right _ _)
    · intro i
      rw [hw]
      exact le_max_right _ _
    · intro i
      rw [hw]
      exact splitPair (hd i)
  have hv : (v, 0) ∈ policies M B₀ q₀ h := by
    apply staticMem hbv (fun _ => le_max_right _ _)
    · intro i
      rw [hw']
      exact le_max_right _ _
    · intro i
      rw [hw']
      exact splitPair (by rw [neg_mul_neg]; exact hd i)
  have he : u = v := congrArg Prod.fst (hall B₀ hB q₀ hu hv)
  funext i
  rw [← huv i, he, sub_self]
  rfl

/- 有限 MILP 的几何限制。固定整数证书和取等的约束集后，
   两个可行提升之间的线段能向任一端外延一小段。 -/
lemma extendLift {E : Type} [AddCommGroup E] [Module ℝ E]
    {a b m : ℕ} (L : Fin m → E →ₗ[ℝ] ℝ) (A : Fin m → Vec a →ₗ[ℝ] ℝ)
    (T : Fin m → Vec b →ₗ[ℝ] ℝ) (u : Vec m) (v : Fin b → ℤ)
    (p r : E) (y y' : Vec a)
    (hp : ∀ i, L i p + A i y + T i (fun j => (v j : ℝ)) ≤ u i)
    (he : ∀ i, L i p + A i y + T i (fun j => (v j : ℝ)) = u i →
      L i r + A i y' + T i (fun j => (v j : ℝ)) = u i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i,
      L i (p + t • (p - r)) + A i (y + t • (y - y')) +
        T i (fun j => (v j : ℝ)) ≤ u i := by
  let f (i : Fin m) (t : ℝ) := L i p + t * (L i p - L i r) +
    (A i y + t * (A i y - A i y')) + T i (fun j => (v j : ℝ))
  have ha : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, f i t ≤ u i := by
    apply eventually_all.mpr
    intro i
    rcases (hp i).eq_or_lt with hi | hi
    · exact Eventually.of_forall fun t => by
        unfold f
        have hs := he i hi
        have hd : L i p - L i r = -(A i y - A i y') := by linarith
        rw [hd]
        linarith only [hi]
    · have hc : Continuous (f i) := by unfold f; fun_prop
      have h0 : f i 0 < u i := by simpa [f] using hi
      exact (hc.continuousAt.eventually (gt_mem_nhds h0)).mono fun _ ht => le_of_lt ht
  obtain ⟨t, ht, hft⟩ := (eventually_mem_nhdsWithin.and
    (ha.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  refine ⟨t, ht, fun i => ?_⟩
  simpa only [map_add, map_smul, map_sub, smul_eq_mul] using hft i

lemma obstruction {E : Type} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {a b : ℝ} (hab : a < b) (P : ℝ → E)
    (hp : ∀ t ∈ Ioo a b, P t ∈ S)
    (hex : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b, s ≤ t → ∀ d : ℝ, 0 < d →
      P t + d • (P t - P s) ∈ S → t = s) : ¬ HasMILP S := by
  classical
  rintro ⟨u, v, m, L, A, T, c₀, rep⟩
  have hs (t : Ioo a b) := (rep (P t)).mp (hp t t.property)
  choose y z₀ hz using hs
  let act (t : Ioo a b) : Set (Fin m) :=
    {i | L i (P t) + A i (y t) + T i (fun j => (z₀ t j : ℝ)) = c₀ i}
  let code := fun t : Ioo a b => (z₀ t, act t)
  have ord (t s : Ioo a b) (hst : s ≤ t) (he : code t = code s) : t = s := by
    have hz₀ : z₀ t = z₀ s := congrArg Prod.fst he
    have hact : act t = act s := congrArg Prod.snd he
    obtain ⟨d, hd, hd'⟩ := extendLift L A T c₀ (z₀ t) (P t) (P s) (y t) (y s)
      (hz t) (by
        intro i hi
        rw [hz₀]
        exact (show i ∈ act s from hact ▸ (show i ∈ act t from hi)))
    apply Subtype.ext
    exact hex t t.property s s.property hst d hd ((rep _).mpr ⟨_, _, hd'⟩)
  have inj : Function.Injective code := by
    intro t s he
    rcases le_total s t with hst | hts
    · exact ord t s hst he
    · exact (ord s t hts he.symm).symm
  have hc := Cardinal.mk_le_aleph0_iff.mpr inj.countable
  rw [Cardinal.mk_Ioo_real hab] at hc
  exact Cardinal.aleph0_lt_continuum.not_ge hc

/- 固定的二维实例。曲线上的残差为 (1 + t x)²，在 x = -1/t 处取零。 -/
noncomputable def M₂ : Mat 2 := !![-1, 0; 1, 0]
noncomputable def B₂ : Fin 1 → Mat 2 := fun _ => !![0, 1; 0, 0]
noncomputable def q₂ : Vec 2 := ![1, 0]
noncomputable def curve (t : ℝ) : Policy 2 1 :=
  (![0, 2*t], ![![0], ![t^2]])

lemma curveMem (t : ℝ) (ht : t ∈ Ioo (1 : ℝ) 2) :
    curve t ∈ policies M₂ B₂ q₂ 1 := by
  constructor
  · intro i hi l
    fin_cases i <;> simp [curve] at *
  intro x hx i
  have hv : 0 ≤ 2*t + t^2*x 0 := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hx 0)).1 (sq_nonneg t)
    have h2 := mul_nonneg (show 0 ≤ t by linarith [ht.1]) (sub_nonneg.mpr ht.2.le)
    linarith
  fin_cases i
  · simp [w, z, entry, M₂, B₂, q₂, curve, Fin.sum_univ_two]
    nlinarith only [sq_nonneg (1 + t*x 0)]
  · simpa [w, z, entry, M₂, B₂, q₂, curve, Fin.sum_univ_two] using hv

lemma curveExtreme (t : ℝ) (ht : t ∈ Ioo (1 : ℝ) 2)
    (s : ℝ) (_hs : s ∈ Ioo (1 : ℝ) 2) (_hst : s ≤ t) (d : ℝ) (hd : 0 < d)
    (hp : curve t + d • (curve t - curve s) ∈ policies M₂ B₂ q₂ 1) : t = s := by
  have ht' : 0 < t := by linarith [ht.1]
  have hb : Box (![-1/t] : Vec 1) := by
    intro l
    fin_cases l
    simp [abs_div, abs_of_pos ht']
    exact inv_le_one_of_one_le₀ ht.1.le
  have hw := (hp.2 _ hb 0).2.1
  simp [w, z, entry, M₂, B₂, q₂, curve, Fin.sum_univ_two] at hw
  field_simp at hw
  by_contra hne
  have hpos := mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith only [hpos, hw]

lemma fixedFailure :
    ∃ (M : Mat 2) (B : Fin 1 → Mat 2) (q : Vec 2),
      NotPSD M ∧ B 0 ≠ 0 ∧ ¬ HasMILP (policies M B q 1) := by
  refine ⟨M₂, B₂, q₂, ⟨![1, 0], ?_⟩, ?_, obstruction (by norm_num : (1:ℝ) < 2)
    curve curveMem curveExtreme⟩
  · norm_num [M₂, Fin.sum_univ_two]
  · intro he
    have := congrArg (fun m : Mat 2 => m 0 1) he
    norm_num [B₂] at this

/- 三维实例。名义矩阵是 P 矩阵。第二、三行强制 z₂ = -q₂ + x 和 z₃ = 1，
   第一行的静态变量必须为零。 -/
noncomputable def M₃ : Mat 3 := !![1, 0, 3; 0, 1, 0; 0, 0, 1]
noncomputable def B₃ : Fin 1 → Mat 3 := fun _ => !![0, 1, 0; 0, 0, -1; 0, 0, 0]
noncomputable def rhs (t : ℝ) : Vec 3 := ![t^2 - 3, -2*t, -1]
noncomputable def rule (t : ℝ) : Policy 3 1 :=
  (![0, 2*t, 1], ![![0], ![1], ![0]])

def feasible : Set (Vec 3) := {q | (policies M₃ B₃ q 1).Nonempty}

lemma signThree : PSign M₃ := by
  intro d hd
  have h2 := hd 2
  have h1 := hd 1
  have h0 := hd 0
  simp [M₃, Fin.sum_univ_three] at h0 h1 h2
  have e2 : d 2 = 0 := by nlinarith
  rw [e2] at h0
  funext i
  fin_cases i <;> simp <;> nlinarith

lemma rhsMem (t : ℝ) (ht : t ∈ Ioo (1/2 : ℝ) 1) : rhs t ∈ feasible := by
  refine ⟨rule t, ?_, ?_⟩
  · intro i hi l
    fin_cases i <;> simp [rule] at *
  · intro x hx i
    have hxb := (abs_le.mp (hx 0)).1
    fin_cases i
    · simp [w, z, entry, M₃, B₃, rhs, rule, Fin.sum_univ_three]
      nlinarith only [sq_nonneg (t + x 0)]
    · simp [w, z, entry, M₃, B₃, rhs, rule, Fin.sum_univ_three]
      linarith [ht.1]
    · simp [w, z, entry, M₃, B₃, rhs, rule, Fin.sum_univ_three]

lemma forced {q : Vec 3} {p : Policy 3 1} (h2 : q 2 = -1) (h1 : q 1 ≤ -1)
    (hp : p ∈ policies M₃ B₃ q 1) (x : Vec 1) (hx : Box x) :
    z p x 2 = 1 ∧ z p x 1 = -q 1 + x 0 := by
  obtain ⟨_, hw2, he2⟩ := hp.2 x hx 2
  simp [w, entry, M₃, B₃, Fin.sum_univ_three, h2] at hw2 he2
  have hz2 : z p x 2 = 1 := by
    rcases he2 with h | h <;> linarith
  refine ⟨hz2, ?_⟩
  obtain ⟨_, hw1, he1⟩ := hp.2 x hx 1
  simp [w, entry, M₃, B₃, Fin.sum_univ_three, hz2] at hw1 he1
  have hxb := (abs_le.mp (hx 0)).1
  rcases he1 with h | h <;> linarith

lemma rhsBound {q : Vec 3} (hq : q ∈ feasible) (h2 : q 2 = -1) (h1 : q 1 ≤ -1)
    (x : Vec 1) (hx : Box x) :
    0 ≤ q 0 + 3 + x 0 * (-q 1 + x 0) := by
  obtain ⟨p, hp⟩ := hq
  have hz (v : Vec 1) : z p v 0 = p.1 0 := by
    simp [z, hp.1 0 (by decide)]
  have hw (v : Vec 1) (hv : Box v) :
      w M₃ B₃ q p v 0 = q 0 + p.1 0 + 3 + v 0 * (-q 1 + v 0) := by
    obtain ⟨he2, he1⟩ := forced h2 h1 hp v hv
    simp [w, entry, M₃, B₃, Fin.sum_univ_three, he1, he2, hz]
    ring
  have hzero : p.1 0 = 0 := by
    by_contra hn
    have h0 := active hp hn boxZero
    have hb : Box (1 : Vec 1) := by simp [Box]
    have ho := active hp hn hb
    rw [hw _ boxZero] at h0
    rw [hw _ hb] at ho
    simp at h0 ho
    linarith
  have he := (hp.2 x hx 0).2.1
  rwa [hw x hx, hzero, add_zero] at he

lemma rhsExtreme (t : ℝ) (ht : t ∈ Ioo (1/2 : ℝ) 1)
    (s : ℝ) (_hs : s ∈ Ioo (1/2 : ℝ) 1) (hst : s ≤ t) (d : ℝ) (hd : 0 < d)
    (hp : rhs t + d • (rhs t - rhs s) ∈ feasible) : t = s := by
  have hb : Box (![-t] : Vec 1) := by
    intro l
    fin_cases l
    simp [abs_of_pos (show 0 < t by linarith [ht.1]), ht.2.le]
  have h2 : (rhs t + d • (rhs t - rhs s)) 2 = -1 := by simp [rhs]
  have h1 : (rhs t + d • (rhs t - rhs s)) 1 ≤ -1 := by
    simp [rhs]
    nlinarith [ht.1]
  have hw := rhsBound hp h2 h1 _ hb
  simp [rhs] at hw
  by_contra hne
  have hpos := mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith only [hpos, hw]

lemma rhsFailure :
    ∃ (M : Mat 3) (B : Fin 1 → Mat 3),
      NotPSD M ∧ PSign M ∧ B 0 ≠ 0 ∧
      ¬ HasMILP {q : Vec 3 | (policies M B q 1).Nonempty} := by
  refine ⟨M₃, B₃, ⟨![1, 0, -1], ?_⟩, signThree, ?_,
    obstruction (by norm_num : (1/2:ℝ) < 1) rhs rhsMem rhsExtreme⟩
  · simp [M₃, Fin.sum_univ_three]
    norm_num
  · intro he
    have := congrArg (fun m : Mat 3 => m 0 1) he
    norm_num [B₃] at this

end RobustLCP

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_05784_c2.main := by
  refine ⟨?_, ?_, RobustLCP.fixedFailure, RobustLCP.rhsFailure⟩
  · intro n k M B q h _
    exact ⟨fun _ => RobustLCP.characterize, RobustLCP.uniquePolicy⟩
  · intro n hn M h _
    exact ⟨fun hM _ _ _ => RobustLCP.uniquePolicy hM, RobustLCP.converse hn⟩
