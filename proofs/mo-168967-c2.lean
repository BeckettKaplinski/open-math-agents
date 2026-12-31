import OMAStatements.S_mo_168967_c2

namespace OMA.S_mo_168967_c2

variable {M N K : Type} [Monoid M] [Monoid N] [Monoid K]

/-- 将乘法封闭且不同元素的代表集互不相交的关系，转为子幺半群上的满同态。 -/
private theorem realize (p : M →* N) (R : M → Wreath K N → Prop)
    (total : ∀ a, ∃ w, R a w) (unit : R 1 1)
    (prod : ∀ {a b w z}, R a w → R b z → R (a * b) (w * z))
    (sep : ∀ {a b w}, R a w → R b w → a = b)
    (proj : ∀ {a w}, R a w → w.base = p a) :
    WreathDivision p K := by
  let D : Submonoid (Wreath K N) :=
    { carrier := {w | ∃ a, R a w}
      one_mem' := ⟨1, unit⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a * b, prod ha hb⟩ }
  have exists_rep : ∀ d : D, ∃ a, R a d.val := fun d => d.property
  choose q hq using exists_rep
  let Q : D →* M :=
    { toFun := q
      map_one' := sep (hq 1) unit
      map_mul' := fun d e => sep (hq (d * e)) (prod (hq d) (hq e)) }
  refine ⟨D, Q, ?_, fun d => proj (hq d)⟩
  intro a
  obtain ⟨w, h⟩ := total a
  let d : D := ⟨w, a, h⟩
  exact ⟨d, sep (hq d) h⟩

private def rightArrow (p : M →* N) (a : M) (u v : N) (h : u * p a = v) :
    Arrow p u v :=
  ⟨fun x => ⟨x.val * a, by rw [map_mul, x.property, h]⟩, a, h, fun _ => rfl⟩

/-- 对每个起点独立选标记。花环积的坐标平移恰使第二条箭头从第一条的终点出发。 -/
private theorem toWreath (p : M →* N) (h : CategoryDivides (derived p) K) :
    WreathDivision p K := by
  obtain ⟨L, total, unit, prod, sep⟩ := h
  let R (a : M) (w : Wreath K N) : Prop :=
    w.base = p a ∧ ∀ u v (e : u * p a = v), w.coeff u ∈ L u v (rightArrow p a u v e)
  apply realize p R
  · intro a
    choose f hf using fun u => total u (u * p a) (rightArrow p a u _ rfl)
    refine ⟨⟨f, p a⟩, rfl, ?_⟩
    rintro u _ rfl
    exact hf u
  · refine ⟨p.map_one.symm, ?_⟩
    intro u v e
    have hv : u = v := by simpa using e
    cases hv
    have hid : rightArrow p 1 u u e = (derived p).id u := by
      apply Subtype.ext
      funext x
      exact Subtype.ext (mul_one x.val)
    rw [hid]
    exact unit u
  · intro a b w z ha hb
    refine ⟨?_, ?_⟩
    · change w.base * z.base = p (a * b)
      rw [ha.1, hb.1, map_mul]
    intro u v e
    have e' : u * p a * p b = v := by rw [mul_assoc, ← map_mul, e]
    have hc : rightArrow p (a * b) u v e =
        (derived p).comp (rightArrow p a u (u * p a) rfl)
          (rightArrow p b (u * p a) v e') := by
      apply Subtype.ext
      funext x
      exact Subtype.ext (mul_assoc x.val a b).symm
    change w.coeff u * z.coeff (u * w.base) ∈ _
    rw [ha.1, hc]
    exact prod u (u * p a) v _ _ _ _ (ha.2 u _ rfl) (hb.2 _ _ e')
  · intro a b w ha hb
    have ea : 1 * p a = w.base := (one_mul _).trans ha.1.symm
    have eb : 1 * p b = w.base := (one_mul _).trans hb.1.symm
    have he := sep 1 w.base _ _ _ (ha.2 _ _ ea) (hb.2 _ _ eb)
    have hh := congrArg (fun f : Arrow p 1 w.base => (f.val ⟨1, p.map_one⟩).val) he
    change 1 * a = 1 * b at hh
    simpa using hh
  · exact fun h => h.1

/-- 反向取整列平移后的坐标作为标记。这样任取起点纤维中的元素左乘，
两个标记相等的代表在花环积中的乘积都相等。 -/
private theorem fromWreath (p : M →* N) (h : WreathDivision p K) :
    CategoryDivides (derived p) (N → K) := by
  obtain ⟨D, q, onto, proj⟩ := h
  let L (u v : N) (f : Arrow p u v) : Set (N → K) :=
    {k | ∃ d : D, u * d.val.base = v ∧
      (∀ x : Fiber p u, (f.val x).val = x.val * q d) ∧
      ∀ i, k i = d.val.coeff (i * u)}
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro u v f
    obtain ⟨a, ha, hf⟩ := f.property
    obtain ⟨d, rfl⟩ := onto a
    exact ⟨fun i => d.val.coeff (i * u), d, by rw [proj, ha], hf, fun _ => rfl⟩
  · intro u
    refine ⟨1, mul_one u, ?_, fun _ => rfl⟩
    intro x
    change x.val = x.val * q 1
    rw [map_one, mul_one]
  · rintro u v w f g k l ⟨d, hd, hf, hk⟩ ⟨e, he, hg, hl⟩
    refine ⟨d * e, ?_, ?_, ?_⟩
    · change u * (d.val.base * e.val.base) = w
      rw [← mul_assoc, hd, he]
    · intro x
      change (g.val (f.val x)).val = x.val * q (d * e)
      rw [hg, hf, map_mul, mul_assoc]
    · intro i
      change k i * l i = d.val.coeff (i * u) * e.val.coeff (i * u * d.val.base)
      rw [hk, hl, mul_assoc, hd]
  · rintro u v f g k ⟨d, hd, hf, hkd⟩ ⟨e, he, hg, hke⟩
    apply Subtype.ext
    funext x
    apply Subtype.ext
    obtain ⟨c, hc⟩ := onto x.val
    have hu : c.val.base = u := by rw [proj, hc, x.property]
    have hce : c * d = c * e := by
      apply Subtype.ext
      change Wreath.mk (fun i => c.val.coeff i * d.val.coeff (i * c.val.base))
          (c.val.base * d.val.base) =
        Wreath.mk (fun i => c.val.coeff i * e.val.coeff (i * c.val.base))
          (c.val.base * e.val.base)
      rw [hu, hd, he]
      exact congrArg (fun F => Wreath.mk F v)
        (funext fun i => congrArg (c.val.coeff i * ·) ((hkd i).symm.trans (hke i)))
    rw [hf, hg, ← hc, ← map_mul, ← map_mul, hce]

/-- 把每条纤维中的点编码到同一个集合。取所有在编码点上实现指定箭头的变换。 -/
private theorem byFibers (p : M →* N) (X : Type) (h : ∀ u, Nonempty (Fiber p u ↪ X)) :
    WreathDivision p (Function.End X)ᵐᵒᵖ := by
  let e : ∀ u, Fiber p u ↪ X := fun u => Classical.choice (h u)
  let L (u v : N) (f : Arrow p u v) : Set (Function.End X)ᵐᵒᵖ :=
    {k | ∀ x, k.unop (e u x) = e v (f.val x)}
  apply toWreath
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro u v f
    let g : Fiber p u → X := fun x => e v (f.val x)
    exact ⟨MulOpposite.op (Function.extend (e u) g id : Function.End X),
      fun x => (e u).injective.extend_apply g id x⟩
  · exact fun _ _ => rfl
  · intro u v w f g k l hk hl x
    change l.unop (k.unop (e u x)) = e w (g.val (f.val x))
    rw [hk x, hl (f.val x)]
  · intro u v f g k hf hg
    exact Subtype.ext (funext fun x => (e v).injective ((hf x).symm.trans (hg x)))

variable {S T : Type} [Semigroup S] [Semigroup T]

/-- 在添加单位元的分解中，取原半群 S 的逆像。 -/
private theorem restrictDivision (p : S →ₙ* T) (h : WreathDivision (WithOne.mapMulHom p) K) :
    SemigroupDivision p K := by
  obtain ⟨D, q, onto, proj⟩ := h
  let B : Subsemigroup (Wreath K (WithOne T)) :=
    { carrier := {w | ∃ hw : w ∈ D, ∃ a : S, q ⟨w, hw⟩ = ↑a}
      mul_mem' := by
        rintro w z ⟨hw, a, ha⟩ ⟨hz, b, hb⟩
        refine ⟨D.mul_mem hw hz, a * b, ?_⟩
        change q (⟨w, hw⟩ * ⟨z, hz⟩) = _
        rw [map_mul, ha, hb, WithOne.coe_mul] }
  have mem : ∀ b : B, b.val ∈ D := by
    intro b
    obtain ⟨hw, _⟩ := b.property
    exact hw
  let i (b : B) : D := ⟨b.val, mem b⟩
  have hi : ∀ b : B, ∃ a : S, q (i b) = ↑a := by
    intro b
    obtain ⟨_, a, ha⟩ := b.property
    exact ⟨a, ha⟩
  choose g hg using hi
  let Q : B →ₙ* S :=
    { toFun := g
      map_mul' := by
        intro b c
        apply WithOne.coe_injective
        rw [← hg, WithOne.coe_mul, ← hg, ← hg]
        exact q.map_mul (i b) (i c) }
  refine ⟨B, Q, ?_, ?_⟩
  · intro a
    obtain ⟨d, hd⟩ := onto (a : WithOne S)
    let b : B := ⟨d.val, d.property, a, hd⟩
    exact ⟨b, WithOne.coe_injective ((hg b).symm.trans hd)⟩
  · intro b
    have hb := proj (i b)
    rw [hg, WithOne.mapMulHom_coe] at hb
    exact hb

/-- 原分解中每个底坐标都来自 T，所以可用花环积的单位元单独代表新单位元。 -/
private theorem adjoinDivision (p : S →ₙ* T) (h : SemigroupDivision p K) :
    WreathDivision (WithOne.mapMulHom p) K := by
  obtain ⟨D, q, onto, proj⟩ := h
  have ne (d : D) : d.val ≠ 1 := by
    intro he
    have hb := proj d
    rw [he] at hb
    exact WithOne.one_ne_coe hb
  let R (a : WithOne S) (w : Wreath K (WithOne T)) : Prop :=
    (a = 1 ∧ w = 1) ∨ ∃ d : D, a = ↑(q d) ∧ w = d.val
  apply realize (WithOne.mapMulHom p) R
  · intro a
    cases a with
    | one => exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    | coe x =>
      obtain ⟨d, rfl⟩ := onto x
      exact ⟨d.val, Or.inr ⟨d, rfl, rfl⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · intro a b w z ha hb
    rcases ha with ⟨rfl, rfl⟩ | ⟨d, rfl, rfl⟩
    · simpa only [one_mul] using hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · rw [mul_one, mul_one]
      exact Or.inr ⟨d, rfl, rfl⟩
    · exact Or.inr ⟨d * e, by rw [map_mul, WithOne.coe_mul], rfl⟩
  · intro a b w ha hb
    rcases ha with ⟨rfl, rfl⟩ | ⟨d, rfl, rfl⟩
    · rcases hb with ⟨rfl, _⟩ | ⟨e, _, he⟩
      · rfl
      · exact (ne e he.symm).elim
    · rcases hb with ⟨_, hd⟩ | ⟨e, rfl, he⟩
      · exact (ne d hd).elim
      · exact congrArg (fun x : D => (q x : WithOne S)) (Subtype.ext he)
  · rintro _ _ (⟨rfl, rfl⟩ | ⟨d, rfl, rfl⟩)
    · exact (WithOne.mapMulHom p).map_one.symm
    · exact proj d

end OMA.S_mo_168967_c2

open OMA.S_mo_168967_c2

theorem OMA.solution : type_of% @OMA.S_mo_168967_c2.main := by
  constructor
  · intro M N _ _ p
    exact ⟨fun K _ => ⟨toWreath p, fromWreath p⟩, byFibers p⟩
  · intro S T _ _ p K _
    exact ⟨fun h => restrictDivision p (toWreath _ h),
      fun h => fromWreath _ (adjoinDivision p h)⟩
