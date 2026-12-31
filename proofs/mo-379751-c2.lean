import OMAStatements.S_mo_379751_c2

/-!
证明采用局部坐标。先沿浸入芽构造局部左逆，再把切向的一阶数据延拓为
线性映射。高阶余项沿左逆延拓，因其微分为零，不会破坏可逆性。

用 Sard 引理取得任意小的正则值。实情形通过计算符号跳跃求和，复情形在
半径比为 8 的同心圆上应用 Jensen 公式。两圆上对数均值的误差各至多 log 2，
而总重数每变化一，均值之差就改变 3 log 2。
-/

open Filter Topology
open scoped ContDiff

namespace OMA.S_mo_379751_c2

variable {𝕜 : Type} [RCLike 𝕜] {r : WithTop ℕ∞}
variable {E P N : Type}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N]

section Germs

variable {f : E → P} {g : P → N}

private lemma Pointed.tends (hf : Pointed 𝕜 r f) : Tendsto f (𝓝 0) (𝓝 0) := by
  simpa only [hf.1] using hf.2.self_of_nhds.continuousAt.tendsto

private lemma Pointed.der (hf : Pointed 𝕜 r f) (hr : r ≠ 0) :
    HasFDerivAt f (fderiv 𝕜 f 0) 0 :=
  (hf.2.self_of_nhds.differentiableAt hr).hasFDerivAt

private lemma Pointed.after (hg : Pointed 𝕜 r g) (hf : Pointed 𝕜 r f) :
    Pointed 𝕜 r (g ∘ f) := by
  refine ⟨by simp only [Function.comp_apply, hf.1, hg.1], ?_⟩
  filter_upwards [hf.2, hf.tends.eventually hg.2] with x hx hy
  exact hy.comp x hx

private lemma Pointed.chain (hg : Pointed 𝕜 r g) (hf : Pointed 𝕜 r f) (hr : r ≠ 0) :
    ∀ x, fderiv 𝕜 (g ∘ f) 0 x = fderiv 𝕜 g 0 (fderiv 𝕜 f 0 x) := by
  have h : HasFDerivAt g (fderiv 𝕜 g 0) (f 0) := by rw [hf.1]; exact hg.der hr
  intro x
  rw [(h.comp 0 (hf.der hr)).fderiv]
  rfl

private lemma Pointed.pair {u : E → N} (hf : Pointed 𝕜 r f) (hu : Pointed 𝕜 r u) :
    Pointed 𝕜 r (fun x => (f x, u x)) := by
  refine ⟨Prod.ext hf.1 hu.1, ?_⟩
  filter_upwards [hf.2, hu.2] with x hx hy
  exact hx.prodMk hy

private lemma Pointed.left {u : E → P × N} (hu : Pointed 𝕜 r u) :
    Pointed 𝕜 r (fun x => (u x).1) :=
  ⟨congrArg Prod.fst hu.1, hu.2.mono fun _ h => h.fst⟩

private lemma Pointed.right {u : E → P × N} (hu : Pointed 𝕜 r u) :
    Pointed 𝕜 r (fun x => (u x).2) :=
  ⟨congrArg Prod.snd hu.1, hu.2.mono fun _ h => h.snd⟩

private lemma pointedLin (A : E →L[𝕜] P) : Pointed 𝕜 r A :=
  ⟨map_zero A, Eventually.of_forall fun _ => A.contDiff.contDiffAt⟩

private lemma pointedId : Pointed 𝕜 r (id : E → E) :=
  ⟨rfl, Eventually.of_forall fun _ => contDiffAt_id⟩

private lemma Pointed.dpair {u : E → N} (hf : Pointed 𝕜 r f) (hu : Pointed 𝕜 r u)
    (hr : r ≠ 0) (x : E) :
    fderiv 𝕜 (fun y => (f y, u y)) 0 x = (fderiv 𝕜 f 0 x, fderiv 𝕜 u 0 x) := by
  rw [((hf.der hr).prodMk (hu.der hr)).fderiv]
  rfl

private lemma Pointed.dleft {u : E → P × N} (hu : Pointed 𝕜 r u) (hr : r ≠ 0) (x : E) :
    fderiv 𝕜 (fun y => (u y).1) 0 x = (fderiv 𝕜 u 0 x).1 := by
  rw [(hu.der hr).fst.fderiv]
  rfl

private lemma Pointed.dright {u : E → P × N} (hu : Pointed 𝕜 r u) (hr : r ≠ 0) (x : E) :
    fderiv 𝕜 (fun y => (u y).2) 0 x = (fderiv 𝕜 u 0 x).2 := by
  rw [(hu.der hr).snd.fderiv]
  rfl

end Germs

section Inverse

variable [FiniteDimensional 𝕜 E]

/-- 逆函数定理同时给出邻域上的正则性。 -/
private lemma inverseGerm (hr : r ≠ 0) {u : E → E} (hu : Diffeo 𝕜 r u) :
    ∃ v : E → E, Pointed 𝕜 r v ∧ ∀ᶠ x in 𝓝 0, v (u x) = x := by
  let : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  let A : E ≃L[𝕜] E :=
    (LinearEquiv.ofBijective (fderiv 𝕜 u 0).toLinearMap hu.2).toContinuousLinearEquiv
  have hd : HasFDerivAt u (A : E →L[𝕜] E) 0 := hu.1.der hr
  have hs := hu.1.2.self_of_nhds
  let e := hs.toOpenPartialHomeomorph u hd hr
  have he : (e : E → E) = u := rfl
  have h0 : (0 : E) ∈ e.source := hs.mem_toOpenPartialHomeomorph_source hd hr
  have hz : e 0 = 0 := hu.1.1
  have ht : (0 : E) ∈ e.target := hz ▸ e.map_source h0
  have hv : e.symm 0 = 0 := by simpa only [hz] using e.left_inv h0
  refine ⟨e.symm, ⟨hv, ?_⟩, e.eventually_left_inverse h0⟩
  have hc : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [hv] using (e.continuousAt_symm ht).tendsto
  have hopen : ∀ᶠ x in 𝓝 (0 : E),
      fderiv 𝕜 u x ∈ Set.range (fun a : E ≃L[𝕜] E => (a : E →L[𝕜] E)) := by
    apply (hs.continuousAt_fderiv hr).tendsto.eventually
    exact A.nhds
  filter_upwards [e.open_target.mem_nhds ht, hc.eventually hu.1.2, hc.eventually hopen]
    with y hy hreg hbij
  obtain ⟨a, ha⟩ := hbij
  apply e.contDiffAt_symm (f₀' := a) hy
  · change (a : E →L[𝕜] E) = fderiv 𝕜 u (e.symm y) at ha
    rw [he, ha]
    exact (hreg.differentiableAt hr).hasFDerivAt
  · exact hreg

/-- 用微分的线性左逆把浸入芽化为同维局部微分同胚。 -/
private lemma retractGerm [FiniteDimensional 𝕜 P] (hr : r ≠ 0) {f : E → P}
    (hf : Immersion 𝕜 r f) :
    ∃ R : P → E, Pointed 𝕜 r R ∧ ∀ᶠ x in 𝓝 0, R (f x) = x := by
  obtain ⟨L, hL⟩ := (fderiv 𝕜 f 0).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf.2)
  let A : P →L[𝕜] E := L.toContinuousLinearMap
  have hA : Pointed 𝕜 r A := pointedLin A
  have h : Diffeo 𝕜 r (A ∘ f) := by
    refine ⟨hA.after hf.1, ?_⟩
    have he : ⇑(fderiv 𝕜 (A ∘ f) 0) = id := by
      funext x
      rw [hA.chain hf.1 hr, A.hasFDerivAt.fderiv]
      exact DFunLike.congr_fun hL x
    rw [he]
    exact Function.bijective_id
  obtain ⟨v, hv, hi⟩ := inverseGerm hr h
  exact ⟨v ∘ A, hv.after hA, hi⟩

end Inverse

section LinearExtension

variable {V W T : Type} [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [AddCommGroup T] [Module 𝕜 T]

/-- 两个线性嵌入之间的同构，选取补空间后可延拓为环境自同构。 -/
private lemma matchEmbeddings [FiniteDimensional 𝕜 W]
    (a b : V →ₗ[𝕜] W) (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ U : W ≃ₗ[𝕜] W, ∀ x, U (a x) = b x := by
  obtain ⟨S, hs⟩ := a.range.exists_isCompl
  obtain ⟨T', ht⟩ := b.range.exists_isCompl
  let i := LinearEquiv.ofInjective a ha
  let j := LinearEquiv.ofInjective b hb
  let u := i.symm.trans j
  have he : Module.finrank 𝕜 S = Module.finrank 𝕜 T' := by
    have h₁ := Submodule.finrank_add_eq_of_isCompl hs
    have h₂ := Submodule.finrank_add_eq_of_isCompl ht
    rw [u.finrank_eq] at h₁
    exact Nat.add_left_cancel (h₁.trans h₂.symm)
  obtain ⟨v⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he
  refine ⟨(a.range.prodEquivOfIsCompl S hs).symm.trans
    ((u.prodCongr v).trans (b.range.prodEquivOfIsCompl T' ht)), ?_⟩
  intro x
  change (b.range.prodEquivOfIsCompl T' ht)
    ((u.prodCongr v) ((a.range.prodEquivOfIsCompl S hs).symm ↑(i x))) = b x
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  change (↑(j (i.symm (i x))) : W) + ↑(v 0) = b x
  rw [i.symm_apply_apply, map_zero, Submodule.coe_zero, add_zero]
  rfl

private lemma extendFactor (a : V →ₗ[𝕜] T) (b : V →ₗ[𝕜] W)
    (h : a.ker ≤ b.ker) : ∃ L : T →ₗ[𝕜] W, ∀ x, L (a x) = b x := by
  let u := (a.ker.liftQ b h).comp a.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := u.exists_extend
  refine ⟨L, fun x => ?_⟩
  have e := DFunLike.congr_fun hL (a.quotKerEquivRange (Submodule.Quotient.mk x))
  change L ↑(a.quotKerEquivRange (Submodule.Quotient.mk x)) =
    a.ker.liftQ b h (a.quotKerEquivRange.symm (a.quotKerEquivRange (Submodule.Quotient.mk x))) at e
  rw [LinearMap.quotKerEquivRange_apply_mk, LinearEquiv.symm_apply_apply] at e
  exact e

/-- 在共同切向上匹配两浸入的一阶数据，再通过法向变量补足其余部分。 -/
private lemma tangentExtension [FiniteDimensional 𝕜 P] [FiniteDimensional 𝕜 N]
    (F G : E →L[𝕜] P × N) (hF : Function.Injective F) (hG : Function.Injective G)
    (h : ∀ x, (F x).2 = 0 → (G x).2 = 0) :
    ∃ A : P × N →L[𝕜] P, (∀ x, A (F x) = (G x).1) ∧
      ∀ y, A (y, 0) = 0 → y = 0 := by
  let n := (LinearMap.snd 𝕜 P N).comp F.toLinearMap
  let a := (LinearMap.fst 𝕜 P N).comp F.toLinearMap
  let b := (LinearMap.fst 𝕜 P N).comp G.toLinearMap
  have ha : Function.Injective (a.comp n.ker.subtype) := by
    intro x y he
    exact Subtype.ext (hF (Prod.ext he ((show (F x).2 = 0 from x.property).trans
      (show (F y).2 = 0 from y.property).symm)))
  have hb : Function.Injective (b.comp n.ker.subtype) := by
    intro x y he
    exact Subtype.ext (hG (Prod.ext he ((h x x.property).trans (h y y.property).symm)))
  obtain ⟨U, hU⟩ := matchEmbeddings _ _ ha hb
  have hk : n.ker ≤ (b - U.toLinearMap.comp a).ker := by
    intro x hx
    exact sub_eq_zero.mpr (hU ⟨x, hx⟩).symm
  obtain ⟨L, hL⟩ := extendFactor n _ hk
  refine ⟨(U.toLinearMap.coprod L).toContinuousLinearMap, ?_, ?_⟩
  · intro x
    change U (a x) + L (n x) = b x
    rw [hL]
    exact add_sub_cancel _ _
  · intro y he
    change U y + L 0 = 0 at he
    rw [map_zero, add_zero] at he
    exact U.injective (he.trans (map_zero U).symm)

end LinearExtension

section Plane

variable [FiniteDimensional 𝕜 P]

/-- 保持平面的局部微分同胚在法向商空间上诱导同构。
先对零截面上的恒等式求导，再用有限维性得到反向蕴含。 -/
private lemma normalKer (hr : r ≠ 0) {H : P × N → P × N} (hH : Diffeo 𝕜 r H)
    (hp : ∀ᶠ p in 𝓝 0, (H p).2 = 0 ↔ p.2 = 0) :
    ∀ p, (fderiv 𝕜 H 0 p).2 = 0 ↔ p.2 = 0 := by
  let I := ContinuousLinearMap.inl 𝕜 P N
  have hI : Pointed 𝕜 r I := pointedLin I
  have hzero : (fun p => (H p).2) ∘ I =ᶠ[𝓝 0] fun _ => (0 : N) := by
    filter_upwards [hI.tends.eventually hp] with x hx
    exact hx.mpr rfl
  let D := fderiv 𝕜 H 0
  have hD : ∀ x, (D (x, 0)).2 = 0 := by
    intro x
    have eq := hH.1.right.chain hI hr x
    rw [hzero.fderiv_eq, (hasFDerivAt_const (𝕜 := 𝕜) (0 : N) (0 : P)).fderiv,
      I.hasFDerivAt.fderiv, hH.1.dright hr] at eq
    exact eq.symm
  let L := ((LinearMap.fst 𝕜 P N).comp D.toLinearMap).comp I.toLinearMap
  have hL : Function.Injective L := by
    intro x y he
    have hxy : (x, (0 : N)) = (y, 0) := hH.2.1 (Prod.ext he ((hD x).trans (hD y).symm))
    exact congrArg Prod.fst hxy
  have hs := LinearMap.injective_iff_surjective.mp hL
  rintro ⟨x, y⟩
  constructor
  · intro hy
    obtain ⟨z, hz⟩ := hs (D (x, y)).1
    have he : (z, (0 : N)) = (x, y) := hH.2.1 (Prod.ext hz ((hD z).trans hy.symm))
    exact congrArg Prod.snd he.symm
  · intro hy
    change y = 0 at hy
    subst y
    exact hD x

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 N]

/-- 将 H 的法向坐标变换沿 (t, snd) 拉回，配以切向分量 a。
只需检验 a 的微分在水平方向上单射。 -/
private lemma assemble (hr : r ≠ 0) {H : P × N → P × N} (hH : Diffeo 𝕜 r H)
    (hp : ∀ᶠ p in 𝓝 0, (H p).2 = 0 ↔ p.2 = 0)
    {a : E × N → E} {t : E × N → P} (ha : Pointed 𝕜 r a) (ht : Pointed 𝕜 r t)
    (hi : ∀ x, fderiv 𝕜 a 0 (x, 0) = 0 → x = 0) :
    Diffeo 𝕜 r (fun z : E × N => (a z, (H (t z, z.2)).2)) ∧
    (∀ᶠ z : E × N in 𝓝 0, (H (t z, z.2)).2 = 0 ↔ z.2 = 0) := by
  have hs : Pointed 𝕜 r (Prod.snd : E × N → N) := pointedLin (ContinuousLinearMap.snd 𝕜 E N)
  let q := fun z : E × N => (t z, z.2)
  have hq : Pointed 𝕜 r q := ht.pair hs
  let b := (fun p => (H p).2) ∘ q
  have hb : Pointed 𝕜 r b := hH.1.right.after hq
  refine ⟨⟨ha.pair hb, ?_⟩, hq.tends.eventually hp⟩
  let J := fderiv 𝕜 (fun z => (a z, b z)) 0
  have hinj : Function.Injective J.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x, y⟩ he
    change fderiv 𝕜 (fun z => (a z, b z)) 0 (x, y) = 0 at he
    rw [ha.dpair hb hr] at he
    have hby : fderiv 𝕜 b 0 (x, y) = 0 := congrArg Prod.snd he
    rw [hH.1.right.chain hq hr, hH.1.dright hr, normalKer hr hH hp] at hby
    change (fderiv 𝕜 (fun z : E × N => (t z, z.2)) 0 (x, y)).2 = 0 at hby
    rw [ht.dpair hs hr, hasFDerivAt_snd.fderiv] at hby
    change y = 0 at hby
    subst y
    exact Prod.ext (hi x (congrArg Prod.fst he)) rfl
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end Plane

section Contact

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 P] [FiniteDimensional 𝕜 N]
  {f g : E → P × N}

/-- 从环境变换 H 读出法向变换 B(x,y) = H₂(f₁(x),y)。 -/
private lemma toNormal (hr : r ≠ 0) (hf : Immersion 𝕜 r f) (h : SameContact 𝕜 r f g) :
    KEquivalent 𝕜 r (fun x => (f x).2) (fun x => (g x).2) := by
  obtain ⟨σ, H, hσ, hH, hp, he⟩ := h
  have hfst : Pointed 𝕜 r (Prod.fst : E × N → E) := pointedLin (ContinuousLinearMap.fst 𝕜 E N)
  have hi : ∀ x, fderiv 𝕜 (σ ∘ (Prod.fst : E × N → E)) 0 (x, 0) = 0 → x = 0 := by
    intro x hx
    rw [hσ.1.chain hfst hr, hasFDerivAt_fst.fderiv] at hx
    exact hσ.2.1 (hx.trans (map_zero _).symm)
  obtain ⟨hd, hz⟩ := assemble hr hH hp (hσ.1.after hfst) (hf.1.left.after hfst) hi
  refine ⟨σ, fun p => (H ((f p.1).1, p.2)).2, hσ, hd, hz, ?_⟩
  filter_upwards [he] with x hx
  exact congrArg Prod.snd hx

end Contact

section Lift

variable {f g : E → P × N}

/-- 法向变换把两张图对应起来，故切向交的原像也对应。 -/
private lemma kernelTransfer [FiniteDimensional 𝕜 E] (hr : r ≠ 0) (hf : Pointed 𝕜 r f) (hg : Pointed 𝕜 r g)
    {H : E × N → E × N} (hH : Diffeo 𝕜 r H)
    (hp : ∀ᶠ p in 𝓝 0, (H p).2 = 0 ↔ p.2 = 0)
    (he : ∀ᶠ x in 𝓝 0, (H (x, (f x).2)).2 = (g x).2) :
    ∀ x, (fderiv 𝕜 f 0 x).2 = 0 → (fderiv 𝕜 g 0 x).2 = 0 := by
  let j := fun x => (x, (f x).2)
  have hI : Pointed 𝕜 r (id : E → E) := pointedId
  have hj : Pointed 𝕜 r j := hI.pair hf.right
  have eq : (fun p => (H p).2) ∘ j =ᶠ[𝓝 0] fun x => (g x).2 := he
  intro x hx
  rw [← hg.dright hr, ← eq.fderiv_eq, hH.1.right.chain hj hr, hH.1.dright hr,
    normalKer hr hH hp]
  change (fderiv 𝕜 (fun y => (id y, (f y).2)) 0 x).2 = 0
  rw [hI.dpair hf.right hr, hf.dright hr]
  exact hx

/-- 线性项 A 保证水平微分可逆。把沿 f 的误差 g₁ − A ∘ f 通过 R 延拓，
得到在 f 的像上精确取值 g₁ 的切向分量。 -/
private lemma liftTangent [FiniteDimensional 𝕜 P] [FiniteDimensional 𝕜 N]
    (hr : r ≠ 0) (hf : Immersion 𝕜 r f) (hg : Immersion 𝕜 r g)
    (hk : ∀ x, (fderiv 𝕜 f 0 x).2 = 0 → (fderiv 𝕜 g 0 x).2 = 0)
    {R : P × N → E} (hR : Pointed 𝕜 r R) (hRf : ∀ᶠ x in 𝓝 0, R (f x) = x) :
    ∃ a : P × N → P, Pointed 𝕜 r a ∧
      (∀ x, fderiv 𝕜 a 0 (x, 0) = 0 → x = 0) ∧
      ∀ᶠ x in 𝓝 0, a (f x) = (g x).1 := by
  obtain ⟨A, hA, hinj⟩ := tangentExtension _ _ hf.2 hg.2 hk
  have hlin : Pointed 𝕜 r A := pointedLin A
  let b := fun x => (g x).1 - A (f x)
  have hb : Pointed 𝕜 r b := by
    refine ⟨by simp [b, hg.1.1, hf.1.1], ?_⟩
    filter_upwards [hg.1.left.2, (hlin.after hf.1).2] with x hx hy
    exact hx.sub hy
  have hdb : ∀ x, fderiv 𝕜 b 0 x = 0 := by
    intro x
    have h := (hg.1.left.der hr).sub ((hlin.after hf.1).der hr)
    change fderiv 𝕜 ((fun z => (g z).1) - (A ∘ f)) 0 x = 0
    rw [h.fderiv, sub_apply, hg.1.dleft hr, hlin.chain hf.1 hr,
      A.hasFDerivAt.fderiv, hA, sub_self]
  let a := fun p => A p + b (R p)
  refine ⟨a, ⟨by simp [a, hR.1, hb.1], ?_⟩, ?_, ?_⟩
  · filter_upwards [hlin.2, (hb.after hR).2] with p hx hy
    exact hx.add hy
  · intro x hx
    have h := (hlin.der hr).add ((hb.after hR).der hr)
    change fderiv 𝕜 (⇑A + (b ∘ R)) 0 (x, 0) = 0 at hx
    rw [h.fderiv, add_apply, hb.chain hR hr, hdb,
      add_zero, A.hasFDerivAt.fderiv] at hx
    exact hinj x hx
  · filter_upwards [hRf] with x hx
    dsimp only [a, b]
    rw [hx, add_sub_cancel]

/-- 保留源坐标变换 σ，将 𝓚 等价提升为保持固定平面的环境坐标变换。 -/
private lemma fromNormal [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 P] [FiniteDimensional 𝕜 N]
    (hr : r ≠ 0) (hf : Immersion 𝕜 r f) (hg : Immersion 𝕜 r g)
    (h : KEquivalent 𝕜 r (fun x => (f x).2) (fun x => (g x).2)) :
    SameContact 𝕜 r f g := by
  obtain ⟨σ, B, hσ, hB, hp, he⟩ := h
  have hg' : Immersion 𝕜 r (g ∘ σ) := by
    refine ⟨hg.1.after hσ.1, ?_⟩
    intro x y hxy
    rw [hg.1.chain hσ.1 hr, hg.1.chain hσ.1 hr] at hxy
    exact hσ.2.1 (hg.2 hxy)
  have hk := kernelTransfer hr hf.1 hg'.1 hB hp he
  obtain ⟨R, hR, hRf⟩ := retractGerm hr hf
  obtain ⟨a, ha, hi, hae⟩ := liftTangent hr hf hg' hk hR hRf
  obtain ⟨hd, hz⟩ := assemble hr hB hp ha hR hi
  refine ⟨σ, fun p => (a p, B (R p, p.2)), hσ, hd, hz, ?_⟩
  filter_upwards [hae, he, hRf] with x hx hy hz'
  exact Prod.ext hx (by change B (R (f x), (f x).2) = (g (σ x)).2; rw [hz']; exact hy)

end Lift

open Metric MeasureTheory MeromorphicOn

/-- Sard 引理排除临界值。复情形把复微分限制到实数域。 -/
private lemma smallShift [MeasureSpace 𝕜] [BorelSpace 𝕜]
    [Measure.IsAddHaarMeasure (volume : Measure 𝕜)] {f : 𝕜 → 𝕜} {ρ ε : ℝ}
    (hf : ∀ x, ‖x‖ ≤ ρ → DifferentiableAt 𝕜 f x) (hε : 0 < ε) :
    ∃ t : 𝕜, 0 < ‖t‖ ∧ ‖t‖ < ε ∧
      TransversePerturbation 𝕜 f (fun x => f x - t) ρ ε := by
  let S := {x : 𝕜 | ‖x‖ ≤ ρ ∧ deriv f x = 0}
  have hz : volume (f '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : 𝕜 →L[ℝ] 𝕜))
    · intro x hx
      have hd : HasDerivAt f 0 x := hx.2 ▸ (hf x hx.1).hasDerivAt
      have hd' : HasFDerivAt f (0 : 𝕜 →L[𝕜] 𝕜) x := by simpa using hd.hasFDerivAt
      exact (hd'.restrictScalars ℝ).hasFDerivWithinAt
    · intro _ _
      change LinearMap.det (0 : 𝕜 →ₗ[ℝ] 𝕜) = 0
      rw [LinearMap.det_zero, zero_pow (show 0 < Module.finrank ℝ 𝕜 from Module.finrank_pos).ne']
  have hu : volume (f '' S ∪ {0}) = 0 := measure_union_null hz (measure_singleton 0)
  have hnot : ¬ ball (0 : 𝕜) ε ⊆ f '' S ∪ {0} := by
    intro h
    exact (measure_ball_pos volume (0 : 𝕜) hε).not_ge ((measure_mono h).trans_eq hu)
  obtain ⟨t, ht, hbad⟩ := Set.not_subset.mp hnot
  have hne : t ≠ 0 := fun h => hbad (Or.inr h)
  have hlt : ‖t‖ < ε := by simpa using ht
  refine ⟨t, norm_pos_iff.mpr hne, hlt, ?_, ?_⟩
  · intro x _
    simpa [sub_right_comm (f x) t (f x)] using hlt
  · intro x hx
    rw [deriv_sub_const]
    exact fun h => hbad (Or.inl ⟨x, ⟨hx.1, h⟩, sub_eq_zero.mp hx.2⟩)

section RealCount

private noncomputable def bitPos (u : ℝ) : ℤ := if 0 < u then 1 else 0

private noncomputable def rightBit (g : ℝ → ℝ) (x : ℝ) : ℤ :=
  if g x = 0 then bitPos (deriv g x) else bitPos (g x)

private noncomputable def jump (g : ℝ → ℝ) (z x : ℝ) : ℤ :=
  if z ≤ x then (if 0 < deriv g z then 1 else -1) else 0

private lemma stableBit {u : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt u x) (hu : u x ≠ 0) :
    ∀ᶠ y in 𝓝 x, u y ≠ 0 ∧ bitPos (u y) = bitPos (u x) := by
  rcases hu.lt_or_gt with h | h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
    exact ⟨ne_of_lt hy, by simp [bitPos, not_lt.mpr (le_of_lt hy), h.not_gt]⟩
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
    exact ⟨ne_of_gt hy, by simp [bitPos, show 0 < u y from hy, h]⟩

/-- 在横截零点，右侧正号指示函数的跳跃就是导数的符号。 -/
private lemma rootJump {g : ℝ → ℝ} {x : ℝ} (hd : DifferentiableAt ℝ g x)
    (hx : g x = 0) (h : deriv g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, rightBit g y - jump g x y = rightBit g x - jump g x x := by
  have hs := hd.hasDerivAt.tendsto_slope
  rcases h.lt_or_gt with hn | hp
  · have he : ∀ᶠ y in 𝓝[≠] x, slope g x y < 0 := hs.eventually (gt_mem_nhds hn)
    filter_upwards [eventually_nhdsWithin_iff.mp he] with y hy
    by_cases heq : y = x
    · rw [heq]
    have hy' := hy heq
    rw [slope_def_field, hx, sub_zero, div_neg_iff] at hy'
    rcases hy' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hlt : y < x := sub_neg.mp h₂
      norm_num [rightBit, bitPos, jump, hx, hn.not_gt, hlt.not_ge, h₁.ne', h₁]
    · have hlt : x < y := sub_pos.mp h₂
      norm_num [rightBit, bitPos, jump, hx, hn.not_gt, hlt.le, h₁.ne, h₁.not_gt]
  · have he : ∀ᶠ y in 𝓝[≠] x, 0 < slope g x y := hs.eventually (lt_mem_nhds hp)
    filter_upwards [eventually_nhdsWithin_iff.mp he] with y hy
    by_cases heq : y = x
    · rw [heq]
    have hy' := hy heq
    rw [slope_def_field, hx, sub_zero, div_pos_iff] at hy'
    rcases hy' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hlt : x < y := sub_pos.mp h₂
      norm_num [rightBit, bitPos, jump, hx, hp, hlt.le, h₁.ne', h₁]
    · have hlt : y < x := sub_neg.mp h₂
      norm_num [rightBit, bitPos, jump, hx, hp, hlt.not_ge, h₁.ne, h₁.not_gt]

private lemma otherJumps (g : ℝ → ℝ) (s : Finset ℝ) (x : ℝ) (hx : x ∉ s) :
    ∀ᶠ y in 𝓝 x, ∑ z ∈ s, jump g z y = ∑ z ∈ s, jump g z x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ s, jump g z y = jump g z x := by
    rw [Filter.eventually_all_finset]
    intro z hz
    rcases lt_or_gt_of_ne (show z ≠ x from fun e => hx (e ▸ hz)) with h | h
    · filter_upwards [lt_mem_nhds h] with y hy
      simp [jump, h.le, (show z < y from hy).le]
    · filter_upwards [gt_mem_nhds h] with y hy
      simp [jump, h.not_ge, (show y < z from hy).not_ge]
  exact h.mono fun _ he => Finset.sum_congr rfl he

private lemma realFinite {g : ℝ → ℝ} {ρ : ℝ}
    (hg : ∀ x, |x| ≤ ρ → DifferentiableAt ℝ g x)
    (ht : ∀ x ∈ zerosIn ℝ g ρ, deriv g x ≠ 0) : (zerosIn ℝ g ρ).Finite := by
  have hc : IsClosed (zerosIn ℝ g ρ) ∧ IsDiscrete (zerosIn ℝ g ρ) := by
    apply isClosed_and_discrete_iff.mpr
    intro x
    rw [disjoint_iff, inf_principal_eq_bot]
    change ∀ᶠ y in 𝓝[≠] x, y ∉ zerosIn ℝ g ρ
    by_cases hx : ‖x‖ ≤ ρ
    · have hd := hg x (by simpa using hx)
      have hn : ∀ᶠ y in 𝓝[≠] x, g y ≠ 0 := by
        by_cases hz : g x = 0
        · exact hd.hasDerivAt.eventually_ne (ht x ⟨hx, hz⟩)
        · exact (hd.continuousAt.tendsto.eventually_ne hz).filter_mono nhdsWithin_le_nhds
      exact hn.mono fun _ hy h => hy h.2
    · have he : ∀ᶠ y in 𝓝 x, ρ < ‖y‖ := continuousAt_id.norm.eventually (lt_mem_nhds (not_le.mp hx))
      exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ hy h => hy.not_ge h.1
  apply IsCompact.finite _ hc.2
  exact (isCompact_closedBall (0 : ℝ) ρ).of_isClosed_subset hc.1 fun x hx => by
    simpa only [mem_closedBall, dist_zero_right] using hx.1

/-- 扣除所有跳跃后得到区间上连续的整数值函数，故其两端的值相等。 -/
private lemma signedSum {g : ℝ → ℝ} {ρ : ℝ} (hr : 0 < ρ)
    (hg : ∀ x, |x| ≤ ρ → DifferentiableAt ℝ g x)
    (ht : ∀ x ∈ zerosIn ℝ g ρ, deriv g x ≠ 0) (hl : g (-ρ) ≠ 0) (hu : g ρ ≠ 0) :
    ∃ s : Finset ℝ, (s : Set ℝ) = zerosIn ℝ g ρ ∧
      (∑ x ∈ s, if 0 < deriv g x then (1 : ℤ) else -1) = bitPos (g ρ) - bitPos (g (-ρ)) := by
  classical
  let s := (realFinite hg ht).toFinset
  have hs : (s : Set ℝ) = zerosIn ℝ g ρ := Set.Finite.coe_toFinset _
  refine ⟨s, hs, ?_⟩
  have hm : ∀ z, z ∈ s ↔ |z| ≤ ρ ∧ g z = 0 := by
    intro z
    rw [← Finset.mem_coe, hs]
    simp [zerosIn]
  let D := fun x => rightBit g x - ∑ z ∈ s, jump g z x
  have hc : ContinuousOn D (Set.Icc (-ρ) ρ) := by
    intro x hx
    have hle : |x| ≤ ρ := abs_le.mpr hx
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := D x)).congr
    by_cases hz : g x = 0
    · have hxs := (hm x).mpr ⟨hle, hz⟩
      have hj := rootJump (hg x hle) hz (ht x (hs ▸ (show x ∈ (s : Set ℝ) from hxs)))
      filter_upwards [hj, otherJumps g (s.erase x) x (Finset.notMem_erase _ _)] with y hy he
      dsimp only [D]
      rw [← s.sum_erase_add (fun z => jump g z x) hxs,
        ← s.sum_erase_add (fun z => jump g z y) hxs, he]
      omega
    · have hxs : x ∉ s := fun h => hz ((hm x).mp h).2
      filter_upwards [stableBit (hg x hle).continuousAt hz, otherJumps g s x hxs] with y hy he
      simp only [D, rightBit, if_neg hz, if_neg hy.1, he, hy.2]
  have hab : -ρ ≤ ρ := by linarith
  have eq := isPreconnected_Icc.constant hc (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  have h₁ : (∑ z ∈ s, jump g z (-ρ)) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨h₁, h₂⟩ := (hm z).mp hz
    have hlt : -ρ < z := lt_of_le_of_ne (abs_le.mp h₁).1 (fun e => hl (e.symm ▸ h₂))
    simp [jump, hlt.not_ge]
  have h₂ : (∑ z ∈ s, jump g z ρ) = ∑ z ∈ s, if 0 < deriv g z then (1 : ℤ) else -1 := by
    refine Finset.sum_congr rfl fun z hz => ?_
    simp [jump, (abs_le.mp ((hm z).mp hz).1).2]
  simp only [D, h₁, h₂, rightBit, if_neg hl, if_neg hu] at eq
  omega

private lemma realParity (f : ℝ → ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ m : ℕ, AnalyticAt ℝ f 0 → analyticOrderAt f 0 = m →
      bitPos (f ρ) - bitPos (f (-ρ)) = if Even m then 0 else if 0 < f ρ then 1 else -1 := by
  by_cases h : ∃ m : ℕ, AnalyticAt ℝ f 0 ∧ analyticOrderAt f 0 = m
  · obtain ⟨m, hf, hm⟩ := h
    obtain ⟨u, hu, hn, he⟩ := hf.analyticOrderAt_eq_natCast.mp hm
    have hc := stableBit hu.continuousAt hn
    have hneg : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.neg_def, Function.id_def] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (continuousAt_id.neg (x := (0 : ℝ))).tendsto)
    filter_upwards [self_mem_nhdsWithin, (hc.and he).filter_mono nhdsWithin_le_nhds,
      hneg.eventually (hc.and he)] with ρ hρ hr hl
    intro n _ hen
    have heq : m = n := by exact_mod_cast hm.symm.trans hen
    subst n
    have hrp := pow_pos (show 0 < ρ from hρ) m
    have hs := hr.1.2.trans hl.1.2.symm
    have hs' : 0 < u ρ ↔ 0 < u (-ρ) := by
      unfold bitPos at hs
      split_ifs at hs <;> simp_all only [iff_self,
        Int.one_ne_zero, zero_ne_one]
    rw [hr.2, hl.2, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul]
    by_cases hpos : 0 < u ρ
    · have hpos' := hs'.mp hpos
      by_cases hm' : Even m
      · simp [hm', hm'.neg_pow, bitPos, mul_pos hrp hpos, mul_pos hrp hpos']
      · have ho := Nat.not_even_iff_odd.mp hm'
        rw [ho.neg_pow]
        norm_num [hm', bitPos, mul_pos hrp hpos, neg_mul, (mul_pos hrp hpos').not_gt]
    · have hneg₁ : u ρ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hr.1.1
      have hneg₂ : u (-ρ) < 0 := lt_of_le_of_ne (not_lt.mp (mt hs'.mpr hpos)) hl.1.1
      have he₁ := mul_neg_of_pos_of_neg hrp hneg₁
      have he₂ := mul_neg_of_pos_of_neg hrp hneg₂
      by_cases hm' : Even m
      · simp [hm', hm'.neg_pow, bitPos, he₁.not_gt, he₂.not_gt]
      · have ho := Nat.not_even_iff_odd.mp hm'
        rw [ho.neg_pow]
        norm_num [hm', bitPos, he₁.not_gt, neg_mul, he₂]
  · exact Eventually.of_forall fun _ n hf he => (h ⟨n, hf, he⟩).elim

private lemma realCount : RealIntersectionNumber := by
  intro f hf hiso
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), ContinuousAt f x ∧ (x ≠ 0 → f x ≠ 0) :=
    (hf.2.mono fun _ h => h.continuousAt).and (eventually_nhdsWithin_iff.mp hiso)
  obtain ⟨a, ha, h⟩ := Metric.eventually_nhds_iff.mp he
  let D := fun ρ => bitPos (f ρ) - bitPos (f (-ρ))
  have hboth (x : ℝ) (hx : x ∈ Set.Ioo 0 a) :
      (ContinuousAt f x ∧ f x ≠ 0) ∧ (ContinuousAt f (-x) ∧ f (-x) ≠ 0) := by
    have h₁ := h (y := x) (by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2)
    have h₂ := h (y := -x) (by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2)
    exact ⟨⟨h₁.1, h₁.2 hx.1.ne'⟩, h₂.1, h₂.2 (neg_ne_zero.mpr hx.1.ne')⟩
  have hc : ContinuousOn D (Set.Ioo 0 a) := by
    intro x hx
    obtain ⟨⟨hc₁, hn₁⟩, hc₂, hn₂⟩ := hboth x hx
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := D x)).congr
    filter_upwards [stableBit hc₁ hn₁,
      (continuousAt_id.neg (x := x)).tendsto.eventually (stableBit hc₂ hn₂)] with y hy hz
    exact congrArg₂ (· - ·) hy.2.symm hz.2.symm
  obtain ⟨b, hb, hsmooth⟩ := Metric.eventually_nhds_iff.mp hf.2
  refine ⟨D (a/2), ?_⟩
  filter_upwards [(nhdsGT_basis 0).mem_of_mem ha, (nhdsGT_basis 0).mem_of_mem hb,
    realParity f] with ρ hρ hρ' hpar
  have hd := isPreconnected_Ioo.constant hc
    (show a/2 ∈ Set.Ioo 0 a from ⟨by linarith, by linarith⟩) hρ
  rw [hd]
  refine ⟨rfl, hpar, ?_, ?_⟩
  · intro ε hε
    have hs (x : ℝ) (hx : ‖x‖ ≤ ρ) : ContDiffAt ℝ ∞ f x :=
      hsmooth (by rw [dist_zero_right]; exact hx.trans_lt hρ'.2)
    obtain ⟨t, ht, hlt, htr⟩ := smallShift
      (fun x hx => (hs x hx).differentiableAt (by simp)) hε
    exact ⟨t, by simpa using ht, by simpa using hlt,
      fun x hx => (hs x (by simpa using hx)).sub contDiffAt_const, htr⟩
  obtain ⟨⟨_, hr⟩, _, hl⟩ := hboth ρ hρ
  refine ⟨min |f ρ| |f (-ρ)|, lt_min (abs_pos.mpr hr) (abs_pos.mpr hl), ?_⟩
  intro g hg hgt
  have hs (x : ℝ) (hx : |x| ≤ ρ) (hm : min |f ρ| |f (-ρ)| ≤ |f x|) :
      g x ≠ 0 ∧ bitPos (g x) = bitPos (f x) := by
    have hdist := hgt.1 x (by simpa using hx)
    simp only [Real.norm_eq_abs] at hdist
    have hb := abs_lt.mp (hdist.trans_le hm)
    rcases lt_or_ge (f x) 0 with hn | hp
    · rw [abs_of_neg hn] at hb
      have hneg : g x < 0 := by linarith
      exact ⟨hneg.ne, by simp [bitPos, hn.not_gt, hneg.not_gt]⟩
    · rw [abs_of_nonneg hp] at hb
      have hpos : 0 < g x := by linarith
      have hpos' : 0 < f x := by linarith
      exact ⟨hpos.ne', by simp [bitPos, hpos, hpos']⟩
  have h₁ := hs ρ (le_of_eq (abs_of_pos hρ.1)) (min_le_left _ _)
  have h₂ := hs (-ρ) (by rw [abs_neg, abs_of_pos hρ.1]) (min_le_right _ _)
  dsimp only [D]
  rw [← h₁.2, ← h₂.2]
  exact signedSum hρ.1 hg hgt.2 h₂.1 h₁.1

end RealCount

section ComplexCount

open Real

private noncomputable def meanLog (f : ℂ → ℂ) (R : ℝ) :=
  circleAverage (fun z => log ‖f z‖) 0 R

private lemma divisorOrder {f : ℂ → ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {z : ℂ} (hz : ‖z‖ ≤ R) {m : ℕ} (hm : analyticOrderAt f z = m) :
    divisor f (closedBall 0 R) z = (m : ℤ) := by
  rw [hf.divisor_apply (by simpa using hz), hm]
  simp

/-- 把 Jensen 公式中的除子和写为闭圆盘内零点的有限和。 -/
private lemma jensenFin {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {s : Finset ℂ} (hs : ∀ z, z ∈ s ↔ ‖z‖ ≤ R ∧ f z = 0)
    {m : ℕ} (hm : ∀ z ∈ s, analyticOrderAt f z = m) :
    meanLog f R = (∑ z ∈ s, (m : ℝ) * (log R - log ‖(0 : ℂ) - z‖)) +
      log ‖meromorphicTrailingCoeffAt f 0‖ := by
  let D : ℂ → ℤ := divisor f (closedBall 0 R)
  have hd : Function.HasFiniteSupport D :=
    (divisor f (closedBall 0 R)).finiteSupport (isCompact_closedBall ..)
  have hj := MeromorphicOn.circleAverage_log_norm (c := 0) (f := f) hR.ne'
    (by rw [abs_of_pos hR]; exact hf.meromorphicOn)
  rw [abs_of_pos hR, ← countingFunction_finsum_eq_finsum_add hR.ne' hd] at hj
  have hsub : Function.support (fun z => (D z : ℝ) * (log R - log ‖(0 : ℂ) - z‖)) ⊆
      (s : Set ℂ) := by
    intro z hz
    have hn : D z ≠ 0 := by
      intro he
      exact hz (by simp [he])
    have hz' : z ∈ closedBall (0 : ℂ) R := by
      by_contra h
      exact hn ((divisor f _).apply_eq_zero_of_notMem h)
    have hle : ‖z‖ ≤ R := by simpa using hz'
    refine (hs z).mpr ⟨hle, ?_⟩
    by_contra h
    have h0 := (hf z hz').analyticOrderAt_eq_zero.mpr h
    exact hn (by simpa using divisorOrder hf hle (m := 0) (by simpa using h0))
  unfold meanLog
  rw [hj, finsum_eq_sum_of_support_subset _ hsub]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  have hdz : D z = (m : ℤ) := divisorOrder hf ((hs z).mp hz).1 (hm z hz)
  rw [hdz, Int.cast_natCast]

/-- 环域上无零点时，两个同心圆的对数均值之差精确给出零点总重数。 -/
private lemma meanGap {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) {s : Finset ℂ}
    (hs : ∀ z, z ∈ s ↔ ‖z‖ ≤ R ∧ f z = 0)
    (hin : ∀ z ∈ s, ‖z‖ ≤ R / 8)
    {m : ℕ} (hm : ∀ z ∈ s, analyticOrderAt f z = m) :
    meanLog f R - meanLog f (R / 8) = (s.card : ℝ) * (m : ℝ) * (3 * log 2) := by
  have hs' : ∀ z, z ∈ s ↔ ‖z‖ ≤ R / 8 ∧ f z = 0 := fun z =>
    ⟨fun hz => ⟨hin z hz, ((hs z).mp hz).2⟩, fun hz =>
      (hs z).mpr ⟨hz.1.trans (by linarith), hz.2⟩⟩
  have hf' := hf.mono (closedBall_subset_closedBall (show R / 8 ≤ R by linarith))
  rw [jensenFin hR hf hs hm, jensenFin (by positivity) hf' hs' hm,
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  have he : log 8 = 3 * log 2 := by
    have hl := Real.log_pow 2 3
    norm_num at hl
    exact hl
  calc
    _ = ∑ _z ∈ s, (m : ℝ) * (3 * log 2) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Real.log_div hR.ne' (by norm_num), he]
      ring
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma complexFinite {g : ℂ → ℂ} {R : ℝ} (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (ht : ∀ x ∈ zerosIn ℂ g R, deriv g x ≠ 0) : (zerosIn ℂ g R).Finite := by
  apply ((divisor g (closedBall 0 R)).finiteSupport (isCompact_closedBall ..)).subset
  intro z hz
  have ha := hg z (by simpa using hz.1)
  have ho := ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz.2 (ht z hz)
  have hd := divisorOrder hg hz.1 (m := 1) (by simpa using ho)
  exact show divisor g _ z ≠ 0 by rw [hd]; norm_num

private lemma meanDiff {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (h : ∀ z, ‖z‖ = R → 0 < ‖f z‖ ∧ 0 < ‖g z‖ ∧ ‖f z‖ ≤ 2 * ‖g z‖) :
    meanLog f R - meanLog g R ≤ log 2 := by
  have hf' : CircleIntegrable (fun z => log ‖f z‖) 0 R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    rw [abs_of_pos hR]
    exact (hf.mono sphere_subset_closedBall).meromorphicOn
  have hg' : CircleIntegrable (fun z => log ‖g z‖) 0 R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    rw [abs_of_pos hR]
    exact (hg.mono sphere_subset_closedBall).meromorphicOn
  unfold meanLog
  rw [← circleAverage_fun_sub hf' hg']
  apply circleAverage_mono_on_of_le_circle (hf'.sub hg')
  intro z hz
  obtain ⟨h₁, h₂, h₃⟩ := h z (by simpa [mem_sphere, abs_of_pos hR] using hz)
  have hl := Real.log_le_log h₁ h₃
  rw [Real.log_mul (by norm_num) h₂.ne'] at hl
  exact sub_le_iff_le_add.mpr hl

/-- 选取原函数在紧环域上的最小模的一半作为扰动容限。 -/
private lemma annulusBound {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hzero : ∀ z, ‖z‖ ≤ R → z ≠ 0 → f z ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ g : ℂ → ℂ, TransversePerturbation ℂ f g R δ →
      ∀ z, R / 8 ≤ ‖z‖ → ‖z‖ ≤ R →
        0 < ‖f z‖ ∧ 0 < ‖g z‖ ∧ ‖f z‖ ≤ 2 * ‖g z‖ ∧ ‖g z‖ ≤ 2 * ‖f z‖ := by
  let A := closedBall (0 : ℂ) R ∩ {z : ℂ | R / 8 ≤ ‖z‖}
  have hc : IsCompact A :=
    (isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous_norm)
  have hn : A.Nonempty := by
    refine ⟨(R : ℂ), ?_, ?_⟩
    · simp [mem_closedBall, abs_of_pos hR]
    · change R / 8 ≤ ‖(R : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      linarith
  obtain ⟨w, hw, hm⟩ := hc.exists_isMinOn hn (hf.continuousOn.norm.mono Set.inter_subset_left)
  have hwp : 0 < ‖w‖ := lt_of_lt_of_le (by positivity : 0 < R / 8) hw.2
  have hwf : 0 < ‖f w‖ :=
    norm_pos_iff.mpr (hzero w (by simpa using hw.1) (norm_pos_iff.mp hwp))
  refine ⟨‖f w‖ / 2, by positivity, ?_⟩
  intro g ht z hz hz'
  have hlow : ‖f w‖ ≤ ‖f z‖ := hm (show z ∈ A from ⟨by simpa using hz', hz⟩)
  have he := ht.1 z hz'
  have h₁ := norm_sub_norm_le (g z) (f z)
  have h₂ := norm_sub_norm_le (f z) (g z)
  rw [norm_sub_rev] at h₂
  refine ⟨hwf.trans_le hlow, ?_, ?_, ?_⟩ <;> linarith

private lemma complexCount : ComplexIntersectionNumber := by
  classical
  intro f m hf hf0 hm
  have hn : ∀ᶠ z in 𝓝[≠] 0, f z ≠ 0 := by
    refine hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he => ?_
    have ht := analyticOrderAt_eq_top.mpr he
    rw [hm] at ht
    simp at ht
  obtain ⟨a, ha, he⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp hn))
  filter_upwards [(nhdsGT_basis 0).mem_of_mem ha] with R hR
  have hr : 0 < R := hR.1
  have hf' : AnalyticOnNhd ℂ f (closedBall 0 R) := by
    intro z hz
    exact (he ((mem_closedBall.mp hz).trans_lt hR.2)).1
  have hz : ∀ z, ‖z‖ ≤ R → z ≠ 0 → f z ≠ 0 := by
    intro z h
    exact (he (y := z) (by rw [dist_zero_right]; exact h.trans_lt hR.2)).2
  have hsf : ∀ z, z ∈ ({0} : Finset ℂ) ↔ ‖z‖ ≤ R ∧ f z = 0 := by
    intro z
    rw [Finset.mem_singleton]
    exact ⟨fun h => h.symm ▸ (show ‖(0 : ℂ)‖ ≤ R ∧ f 0 = 0 from
      ⟨by simpa using hr.le, hf0⟩), fun h => by_contra fun hne => hz z h.1 hne h.2⟩
  have hg₁ := meanGap hr hf' hsf
    (by intro z h; simp only [Finset.mem_singleton] at h; subst z; simp; positivity)
    (m := m) (by simpa using hm)
  simp only [Finset.card_singleton, Nat.cast_one, one_mul] at hg₁
  constructor
  · intro ε hε
    have hd : ∀ z, ‖z‖ ≤ R → DifferentiableAt ℂ f z := fun z h =>
      (hf' z (by simpa using h)).differentiableAt
    obtain ⟨t, ht, hlt, htr⟩ := smallShift hd hε
    exact ⟨t, ht, hlt, fun z h => (hf' z h).sub analyticAt_const, htr⟩
  obtain ⟨δ, hδ, hclose⟩ := annulusBound hr hf' hz
  refine ⟨δ, hδ, ?_⟩
  intro g hg hgt
  have hfin := complexFinite hg hgt.2
  let s := hfin.toFinset
  have hs : ∀ z, z ∈ s ↔ ‖z‖ ≤ R ∧ g z = 0 := fun z => hfin.mem_toFinset
  have hinner : ∀ z ∈ s, ‖z‖ ≤ R / 8 := by
    intro z hz'
    obtain ⟨hle, heq⟩ := (hs z).mp hz'
    by_contra! h
    exact (norm_pos_iff.mp (hclose g hgt z h.le hle).2.1) heq
  have hone : ∀ z ∈ s, analyticOrderAt g z = ((1 : ℕ) : ℕ∞) := by
    intro z hz'
    have hmem : z ∈ zerosIn ℂ g R := (hs z).mp hz'
    have ha' := hg z (by simpa using hmem.1)
    simpa using ha'.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hmem.2 (hgt.2 z hmem)
  have hg₂ := meanGap hr hg hs hinner hone
  simp only [Nat.cast_one, mul_one] at hg₂
  have hb (r : ℝ) (hl : R / 8 ≤ r) (hu : r ≤ R) :
      meanLog f r - meanLog g r ≤ log 2 ∧ meanLog g r - meanLog f r ≤ log 2 := by
    have hp : 0 < r := by linarith
    have hsub := closedBall_subset_closedBall (x := (0 : ℂ)) hu
    constructor
    · apply meanDiff hp (hf'.mono hsub) (hg.mono hsub)
      intro z h
      obtain ⟨h₁, h₂, h₃, _⟩ := hclose g hgt z (h.symm ▸ hl) (h.symm ▸ hu)
      exact ⟨h₁, h₂, h₃⟩
    · apply meanDiff hp (hg.mono hsub) (hf'.mono hsub)
      intro z h
      obtain ⟨h₁, h₂, _, h₄⟩ := hclose g hgt z (h.symm ▸ hl) (h.symm ▸ hu)
      exact ⟨h₂, h₁, h₄⟩
  have hle : R / 8 ≤ R := by linarith
  obtain ⟨hu₁, hu₂⟩ := hb R hle le_rfl
  obtain ⟨hl₁, hl₂⟩ := hb (R / 8) le_rfl hle
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  change s.card = m
  rcases lt_trichotomy s.card m with hlt | heq | hgt'
  · have hc : (s.card : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    linarith [mul_le_mul_of_nonneg_right hc hlog.le]
  · exact heq
  · have hc : (m : ℝ) + 1 ≤ s.card := by exact_mod_cast hgt'
    linarith [mul_le_mul_of_nonneg_right hc hlog.le]

end ComplexCount

end OMA.S_mo_379751_c2

open OMA.S_mo_379751_c2

theorem OMA.solution : type_of% @OMA.S_mo_379751_c2.main := by
  refine ⟨?_, realCount, complexCount⟩
  intro 𝕜 _ r hr k l c f g hf hg
  have h : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
  exact ⟨toNormal h hf, fromNormal h hf hg⟩
