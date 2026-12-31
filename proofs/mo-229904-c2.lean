import OMAStatements.S_mo_229904_c2

open OMA.S_mo_229904_c2
open commutatorElement Subgroup

noncomputable section
namespace FiveProof

/-- 平移作用在四个矩上的半直积。 -/
def prod (g h : N) : N :=
  ⟨g.t + h.t, g.m₀ + h.m₀,
   g.m₁ + h.m₁ + g.t*h.m₀,
   g.m₂ + h.m₂ + 2*g.t*h.m₁ + g.t^2*h.m₀,
   g.m₃ + h.m₃ + 3*g.t*h.m₂ + 3*g.t^2*h.m₁ + g.t^3*h.m₀⟩

def inverse (g : N) : N :=
  ⟨-g.t, -g.m₀, -g.m₁ + g.t*g.m₀,
    -g.m₂ + 2*g.t*g.m₁ - g.t^2*g.m₀,
    -g.m₃ + 3*g.t*g.m₂ - 3*g.t^2*g.m₁ + g.t^3*g.m₀⟩

instance model : Group N where
  mul := prod
  one := ⟨0,0,0,0,0⟩
  inv := inverse
  mul_assoc := by
    intro a b c
    change prod (prod a b) c = prod a (prod b c)
    simp only [prod, N.mk.injEq]
    (repeat' apply And.intro) <;> ring1
  one_mul := by
    rintro ⟨t,a,b,c,d⟩
    change prod ⟨0,0,0,0,0⟩ _ = _
    simp [prod]
  mul_one := by
    rintro ⟨t,a,b,c,d⟩
    change prod _ ⟨0,0,0,0,0⟩ = _
    simp [prod]
  inv_mul_cancel := by
    intro g
    change prod (inverse g) g = ⟨0,0,0,0,0⟩
    simp only [prod, inverse, N.mk.injEq]
    (repeat' apply And.intro) <;> ring1

lemma mulN (g h : N) : g*h = prod g h := rfl
lemma invN (g : N) : g⁻¹ = inverse g := rfl
lemma oneN : (1 : N) = ⟨0,0,0,0,0⟩ := rfl

lemma nil : Group.IsNilpotent N := by
  have firstStep (g h : N) : (⁅g,h⁆ : N).t = 0 ∧ (⁅g,h⁆ : N).m₀ = 0 := by
    simp only [commutatorElement_def, mulN, invN, prod, inverse]
    constructor <;> ring
  have secondStep (g h : N) (ht : g.t = 0) (ha : g.m₀ = 0) :
      (⁅g,h⁆ : N).m₁ = 0 := by
    simp only [commutatorElement_def, mulN, invN, prod, inverse, ht, ha]
    ring
  have thirdStep (g h : N) (ht : g.t = 0) (ha : g.m₀ = 0) (hb : g.m₁ = 0) :
      (⁅g,h⁆ : N).m₂ = 0 := by
    simp only [commutatorElement_def, mulN, invN, prod, inverse, ht, ha, hb]
    ring
  have lastStep (g : N) (ht : g.t = 0) (ha : g.m₀ = 0) (hb : g.m₁ = 0)
      (hc : g.m₂ = 0) : g ∈ Subgroup.upperCentralSeries N 1 := by
    rw [Subgroup.upperCentralSeries_one, Subgroup.mem_center_iff]
    intro h
    simp only [mulN, prod, ht, ha, hb, hc, N.mk.injEq]
    (repeat' apply And.intro) <;> ring1
  refine ⟨⟨4, top_unique ?_⟩⟩
  intro g _
  rw [Subgroup.mem_upperCentralSeries_succ_iff (n := 3)]
  intro h
  obtain ⟨ht,ha⟩ := firstStep g h
  rw [Subgroup.mem_upperCentralSeries_succ_iff (n := 2)]
  intro k
  obtain ⟨kt,ka⟩ := firstStep ⁅g,h⁆ k
  have kb := secondStep _ k ht ha
  rw [Subgroup.mem_upperCentralSeries_succ_iff (n := 1)]
  intro l
  obtain ⟨lt,la⟩ := firstStep ⁅⁅g,h⁆,k⁆ l
  exact lastStep _ lt la (secondStep _ l kt ka) (thirdStep _ l kt ka kb)

lemma faithful : Function.Injective ρ := by
  rintro ⟨t,a,b,c,d⟩ ⟨u,e,f,g,h⟩ H
  have get (i j : Fin 5) := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ => M i j) H
  exact N.mk.injEq .. |>.mpr ⟨get 2 3, get 3 4, get 2 4, get 1 4, get 0 4⟩

lemma repOne : ρ 1 = 1 := by
  rw [oneN]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ρ, Matrix.one_apply]

set_option maxHeartbeats 1200000 in
lemma repMul (g h : N) : ρ (g*h) = ρ g * ρ h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mulN, prod, ρ, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma addX : AdditiveLaw x₁ := by
  intro a b
  simp [mulN, prod, x₁]

lemma addY : AdditiveLaw x₂ := by
  intro a b
  simp [mulN, prod, x₂]

lemma leftWord (a b c d e : ℂ) :
    word x₁ x₂ a b c d e = ⟨a+c+e, b+d, b*a+d*(a+c),
      b*a^2+d*(a+c)^2, b*a^3+d*(a+c)^3⟩ := by
  simp only [word, mulN, prod, x₁, x₂, N.mk.injEq]
  (repeat' apply And.intro) <;> ring1

lemma rightWord (A B C D E : ℂ) :
    word x₂ x₁ A B C D E = ⟨B+D, A+C+E, C*B+E*(B+D),
      C*B^2+E*(B+D)^2, C*B^3+E*(B+D)^3⟩ := by
  simp only [word, mulN, prod, x₁, x₂, N.mk.injEq]
  (repeat' apply And.intro) <;> ring1

/- 用 s 乘一次矩减去二次矩，端点 0、s 的贡献都消失。
再对二次矩和三次矩做同样的运算，两式之比就是内点 B。 -/
set_option maxHeartbeats 1800000 in
lemma swapFive : Five x₁ x₂ := by
  intro a b c d e
  dsimp only
  intro hs hu hv hw
  have hsum : q a b c d e / p a b c d e + r a b c d e / p a b c d e =
      total a c e := by
    rw [← add_div, div_eq_iff hu]
    unfold q r total p
    ring
  rw [leftWord, rightWord, hsum, N.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    field_simp
    simp only [total, p, q, r]
    ring1

/- 以三个点为根的三次多项式可以从四个矩中分离出第四个点。 -/
set_option maxHeartbeats 900000 in
lemma leftFibre (a b c d e a' b' c' d' e' : ℂ) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    word x₁ x₂ a b c d e = word x₁ x₂ a' b' c' d' e' ↔
      (a' = a ∧ b' = b ∧ c' = c ∧ d' = d ∧ e' = e) ∨
      (a' = a+c ∧ b' = d ∧ c' = -c ∧ d' = b ∧ e' = c+e) := by
  rw [leftWord, leftWord, N.mk.injEq]
  constructor
  · rintro ⟨hs,h₀,h₁,h₂,h₃⟩
    have test (z : ℂ) :
        b*(a-z)*(a-a')*(a-(a'+c')) +
        d*(a+c-z)*(a+c-a')*(a+c-(a'+c')) = 0 := by
      linear_combination h₃ - (z+a'+(a'+c')) * h₂ +
        (z*a'+z*(a'+c')+a'*(a'+c')) * h₁ - z*a'*(a'+c') * h₀
    have ha : a = a' ∨ a = a'+c' := by
      have h := test (a+c)
      simpa [hb, hc, sub_eq_zero] using h
    have hac : a+c = a' ∨ a+c = a'+c' := by
      have h := test a
      simpa [hd, hc, sub_eq_zero] using h
    rcases ha with h|h <;> rcases hac with k|k
    · exact (hc (by linear_combination k - h)).elim
    · left
      have ha' : a' = a := h.symm
      have hc' : c' = c := by linear_combination h - k
      subst a' c'
      have hd' : d' = d := by
        apply mul_left_cancel₀ hc
        linear_combination a * h₀ - h₁
      exact ⟨rfl, by linear_combination -h₀ - hd', rfl, hd', by linear_combination -hs⟩
    · right
      have ha' : a' = a+c := k.symm
      have hc' : c' = -c := by linear_combination k - h
      subst a' c'
      have hb' : b' = d := by
        apply mul_left_cancel₀ hc
        linear_combination a * h₀ - h₁
      exact ⟨rfl, hb', rfl, by linear_combination -h₀ - hb', by linear_combination -hs⟩
    · exact (hc (by linear_combination k - h)).elim
  · rintro (⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩) <;>
      (repeat' apply And.intro) <;> ring1

lemma rightFibre (A B C D E A' B' C' D' E' : ℂ) (hb : B ≠ 0) (hc : C ≠ 0)
    (hd : D ≠ 0) (hs : B+D ≠ 0)
    (h : word x₂ x₁ A B C D E = word x₂ x₁ A' B' C' D' E') :
    A' = A ∧ B' = B ∧ C' = C ∧ D' = D ∧ E' = E := by
  rw [rightWord, rightWord, N.mk.injEq] at h
  obtain ⟨ht,h₀,h₁,h₂,h₃⟩ := h
  rw [← ht] at h₁ h₂ h₃
  have hb' : B' = B := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc hb) hd)
    linear_combination h₃ - (B+D+B') * h₂ + (B+D)*B' * h₁
  subst B'
  have hd' : D' = D := by linear_combination -ht
  have hc' : C' = C := by
    apply mul_left_cancel₀ (mul_ne_zero hb hd)
    linear_combination h₂ - (B+D) * h₁
  subst C'
  have he' : E' = E := by
    apply mul_left_cancel₀ hs
    linear_combination -h₁
  exact ⟨by linear_combination -h₀ - he', rfl, rfl, hd', he'⟩

/- 由四个矩恢复两个带权点。位置是二次方程 δX²-zX+u=0 的两个根。 -/
set_option maxHeartbeats 650000 in
lemma recover (g : N) (hg : RegularMoments g) :
    ∃ a b c d e, g = word x₁ x₂ a b c d e := by
  let δ := g.m₀*g.m₂ - g.m₁^2
  let z := g.m₀*g.m₃ - g.m₁*g.m₂
  let u := g.m₁*g.m₃ - g.m₂^2
  have hδ : δ ≠ 0 := hg.1
  have hdisc : z^2 - 4*δ*u ≠ 0 := hg.2.1
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq (z^2 - 4*δ*u) zero_lt_two
  have hk0 : k ≠ 0 := by
    intro h
    apply hdisc
    rw [← hk, h]
    norm_num
  let a := (z-k)/(2*δ)
  let l := (z+k)/(2*δ)
  have hsum : δ*(a+l) = z := by dsimp only [a,l]; field_simp; ring
  have hprod : δ*a*l = u := by
    calc
      _ = (z^2-k^2)/(4*δ) := by dsimp only [a,l]; field_simp; ring
      _ = u := by rw [hk]; field_simp; ring
  have hdiff : l-a ≠ 0 := by
    have he : l-a = k/δ := by dsimp only [a,l]; field_simp; ring
    rw [he]
    exact div_ne_zero hk0 hδ
  let d := (g.m₁-g.m₀*a)/(l-a)
  let b := g.m₀-d
  have h₀ : b+d = g.m₀ := sub_add_cancel _ _
  have h₁ : b*a+d*l = g.m₁ := by
    calc
      _ = g.m₀*a+d*(l-a) := by dsimp only [b]; ring
      _ = _ := by rw [show d*(l-a) = g.m₁-g.m₀*a from div_mul_cancel₀ _ hdiff]; ring
  have h₂ : b*a^2+d*l^2 = g.m₂ := by
    have he : δ*g.m₂ - z*g.m₁ + u*g.m₀ = 0 := by dsimp only [δ,z,u]; ring
    rw [← hsum, ← hprod, ← h₀, ← h₁] at he
    apply mul_left_cancel₀ hδ
    linear_combination -he
  have h₃ : b*a^3+d*l^3 = g.m₃ := by
    have he : δ*g.m₃ - z*g.m₂ + u*g.m₁ = 0 := by dsimp only [δ,z,u]; ring
    rw [← hsum, ← hprod, ← h₁, ← h₂] at he
    apply mul_left_cancel₀ hδ
    linear_combination -he
  refine ⟨a,b,l-a,d,g.t-l,?_⟩
  rw [leftWord, show a+(l-a) = l by ring, show l+(g.t-l) = g.t by ring, h₀, h₁, h₂, h₃]

lemma atZero {H : Type} [Group H] {x : ℂ → H} (hx : AdditiveLaw x) : x 0 = 1 := by
  apply mul_left_cancel (a := x 0)
  rw [← hx, add_zero, mul_one]

lemma full : FullLength := by
  refine ⟨by norm_num [RegularMoments], ?_⟩
  intro g hg
  obtain ⟨a,b,c,d,e,he⟩ := recover g hg
  obtain ⟨_,_,hu,hl,hs,hp,hq,hr⟩ := hg
  refine ⟨⟨a,b,c,d,e,he⟩, ?_, ?_⟩
  · have hm := he.trans (leftWord a b c d e)
    rw [hm] at hs hp hq hr
    have hp' : p a b c d e ≠ 0 := by
      intro h
      apply hp
      unfold p at h
      linear_combination h
    have hq' : q a b c d e ≠ 0 := by
      intro h
      apply hq
      unfold q at h
      linear_combination h
    have hr' : r a b c d e ≠ 0 := by
      intro h
      apply hr
      unfold r at h
      linear_combination h
    exact ⟨_,_,_,_,_,he.trans (swapFive a b c d e hs hp' hq' hr')⟩
  · intro i j k l
    constructor
    · intro h
      have hw : g = word x₁ x₂ i j k l 0 := by rw [word, atZero addX, mul_one, h]
      rw [hw, leftWord] at hl
      apply hl
      dsimp only
      ring
    · intro h
      have hw : g = word x₁ x₂ 0 i j k l := by rw [word, atZero addX, one_mul, h]
      rw [hw, leftWord] at hu
      apply hu
      dsimp only
      ring

section Abstract
variable {H : Type} [Group H] {x y : ℂ → H}

/-- 任意目标群中位于 t 的带权点。 -/
def node (x y : ℂ → H) (t a : ℂ) := x t * y a * (x t)⁻¹

lemma nodeOrigin (hx : AdditiveLaw x) (y : ℂ → H) (a : ℂ) :
    node x y 0 a = y a := by simp [node, atZero hx]

lemma nodeZero (hy : AdditiveLaw y) (x : ℂ → H) (t : ℂ) :
    node x y t 0 = 1 := by simp [node, atZero hy]

lemma nodeAdd (hy : AdditiveLaw y) (x : ℂ → H) (t a b : ℂ) :
    node x y t (a+b) = node x y t a * node x y t b := by
  simp [node, hy a b, mul_assoc]

lemma nodePush (x y : ℂ → H) (t a : ℂ) :
    node x y t a * x t = x t * y a := by simp [node, mul_assoc]

lemma leftNodes (hx : AdditiveLaw x) (y : ℂ → H) (a b c d e : ℂ) :
    word x y a b c d e = node x y a b * node x y (a+c) d * x (total a c e) := by
  rw [word, ← nodePush x y a b, mul_assoc _ (x a) (x c), ← hx,
    mul_assoc _ _ (y d), ← nodePush x y (a+c) d, ← mul_assoc,
    mul_assoc _ _ (x e), ← hx]
  rfl

lemma rightNodes (hx : AdditiveLaw x) (y : ℂ → H) (A B C D E : ℂ) :
    word y x A B C D E =
      node x y 0 A * node x y B C * node x y (B+D) E * x (B+D) := by
  rw [word, mul_assoc (y A) (x B) (y C), ← nodePush x y B C, ← mul_assoc,
    mul_assoc _ (x B) (x D), ← hx, mul_assoc _ _ (y E), ← nodePush x y (B+D) E, ← mul_assoc,
    nodeOrigin hx]

lemma exchange (hx : AdditiveLaw x) (h : Five x y) (a b c d e : ℂ)
    (hs : total a c e ≠ 0) (hp : p a b c d e ≠ 0)
    (hq : q a b c d e ≠ 0) (hr : r a b c d e ≠ 0) :
    node x y a b * node x y (a+c) d =
    node x y 0 (b*d*(c+e)*e*c^2 / (total a c e*q a b c d e)) *
    node x y (q a b c d e/p a b c d e) (p a b c d e^3 / (q a b c d e*r a b c d e)) *
    node x y (total a c e) (b*d*a*(a+c)*c^2 / (total a c e*r a b c d e)) := by
  have hsum : q a b c d e / p a b c d e + r a b c d e / p a b c d e =
      total a c e := by
    rw [← add_div, div_eq_iff hp]
    unfold q r total p
    ring
  have h' := h a b c d e hs hp hq hr
  rw [leftNodes hx, rightNodes hx, hsum] at h'
  exact mul_right_cancel h'

/- 取第二个点在原点，右端最后一个权重消失，关系变成交换律。 -/
lemma commuteOrigin (hx : AdditiveLaw x) (hy : AdditiveLaw y) (h : Five x y)
    (t b d : ℂ) : node x y t b * node x y 0 d = node x y 0 d * node x y t b := by
  by_cases ht : t = 0
  · subst t
    rw [← nodeAdd hy, ← nodeAdd hy, add_comm]
  by_cases hb : b = 0
  · subst b
    rw [nodeZero hy, one_mul, mul_one]
  have hs : total t (-t) (2*t) = 2*t := by unfold total; ring
  have hp : p t b (-t) d (2*t) = b*t^2 := by unfold p; ring
  have hq : q t b (-t) d (2*t) = b*t^3 := by unfold q; ring
  have hr : r t b (-t) d (2*t) = b*t^3 := by unfold r; ring
  have h' := exchange hx h t b (-t) d (2*t)
    (by rw [hs]; exact mul_ne_zero (by norm_num) ht)
    (by rw [hp]; exact mul_ne_zero hb (pow_ne_zero _ ht))
    (by rw [hq]; exact mul_ne_zero hb (pow_ne_zero _ ht))
    (by rw [hr]; exact mul_ne_zero hb (pow_ne_zero _ ht))
  rw [hs, hp, hq, hr, add_neg_cancel] at h'
  have ha : b*d*(-t+2*t)*(2*t)*(-t)^2 / (2*t*(b*t^3)) = d := by field_simp; ring
  have hc : b*t^3 / (b*t^2) = t := by field_simp
  have hw : (b*t^2)^3 / (b*t^3*(b*t^3)) = b := by field_simp
  rw [ha, hc, hw, mul_zero, zero_mul, zero_div, nodeZero hy, mul_one] at h'
  exact h'

lemma nodeComm (hx : AdditiveLaw x) (hy : AdditiveLaw y) (h : Five x y)
    (s a t b : ℂ) : Commute (node x y s a) (node x y t b) := by
  have shift (u v : ℂ) : MulAut.conj (x t) (node x y u v) = node x y (t+u) v := by
    simp [MulAut.conj_apply, node, hx t u, mul_assoc]
  have h' := congrArg (MulAut.conj (x t)) (commuteOrigin hx hy h (s-t) a b)
  rw [map_mul, map_mul, shift, shift, add_zero, show t + (s-t) = s by ring] at h'
  exact h'

/- 选择插值点 0、1、2、3。将第 1 点放在最后以便消去辅助权重。 -/
def pack (x y : ℂ → H) (a b c d : ℂ) :=
  node x y 0 a * node x y 2 c * node x y 3 d * node x y 1 b

lemma shuffle (a b c d : H) (h : Commute b c) :
    a * b * (c * d) = a * c * (b * d) := by
  rw [← mul_assoc, mul_assoc a b c, h.eq, ← mul_assoc, mul_assoc _ b d]

lemma packAdd (hx : AdditiveLaw x) (hy : AdditiveLaw y) (h : Five x y)
    (a b c d a' b' c' d' : ℂ) :
    pack x y (a+a') (b+b') (c+c') (d+d') = pack x y a b c d * pack x y a' b' c' d' := by
  have comm := nodeComm hx hy h
  unfold pack
  rw [shuffle _ (node x y 1 b) _ (node x y 1 b')
        (((comm 1 b 0 a').mul_right (comm 1 b 2 c')).mul_right (comm 1 b 3 d')),
      shuffle _ (node x y 3 d) _ (node x y 3 d')
        ((comm 3 d 0 a').mul_right (comm 3 d 2 c')),
      shuffle _ (node x y 2 c) _ (node x y 2 c') (comm 2 c 0 a')]
  rw [nodeAdd hy, nodeAdd hy, nodeAdd hy, nodeAdd hy]

def w₀ (g : N) := (6*g.m₀ - 11*g.m₁ + 6*g.m₂ - g.m₃)/6
def w₁ (g : N) := (6*g.m₁ - 5*g.m₂ + g.m₃)/2
def w₂ (g : N) := (-3*g.m₁ + 4*g.m₂ - g.m₃)/2
def w₃ (g : N) := (2*g.m₁ - 3*g.m₂ + g.m₃)/6

def atom (t b : ℂ) : N := ⟨0, b, b*t, b*t^2, b*t^3⟩

def expand (x y : ℂ → H) (g : N) := pack x y (w₀ g) (w₁ g) (w₂ g) (w₃ g)

/- 令 a=t，a+c=1，s=3。辅助权重取为 -w₁，使 q=2p、r=p。
由此直接从五项关系推出三次 Lagrange 插值公式。 -/
set_option maxHeartbeats 1400000 in
lemma interpolate (hx : AdditiveLaw x) (hy : AdditiveLaw y) (h : Five x y) (t b : ℂ) :
    expand x y (atom t b) = node x y t b := by
  by_cases hb : b = 0
  · subst b
    simp [expand, pack, w₀, w₁, w₂, w₃, atom, nodeZero hy]
  by_cases ht : t = 0
  · subst t
    norm_num [expand, pack, w₀, w₁, w₂, w₃, atom, nodeZero hy]
  by_cases h₁ : t = 1
  · subst t
    have hw : w₀ (atom 1 b) = 0 ∧ w₁ (atom 1 b) = b ∧ w₂ (atom 1 b) = 0 ∧
        w₃ (atom 1 b) = 0 := by
      simp only [w₀,w₁,w₂,w₃,atom]
      (repeat' apply And.intro) <;> ring1
    simp [expand, pack, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, nodeZero hy]
  by_cases h₃ : t = 3
  · subst t
    have hw : w₀ (atom 3 b) = 0 ∧ w₁ (atom 3 b) = 0 ∧ w₂ (atom 3 b) = 0 ∧
        w₃ (atom 3 b) = b := by
      simp only [w₀,w₁,w₂,w₃,atom]
      (repeat' apply And.intro) <;> ring1
    simp [expand, pack, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, nodeZero hy]
  let d := -w₁ (atom t b)
  let u := b*t*(t-1)*(3-t)
  have h31 : 3-t ≠ 0 := sub_ne_zero.mpr (Ne.symm h₃)
  have h10 : t-1 ≠ 0 := sub_ne_zero.mpr h₁
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb ht) h10) h31
  have hs : total t (1-t) 2 = 3 := by unfold total; ring
  have hp : p t b (1-t) d 2 = u := by simp only [p,d,u,w₁,atom]; ring
  have hq : q t b (1-t) d 2 = 2*u := by simp only [q,d,u,w₁,atom]; ring
  have hr : r t b (1-t) d 2 = u := by simp only [r,d,u,w₁,atom]; ring
  have he := exchange hx h t b (1-t) d 2
    (by rw [hs]; norm_num) (hp ▸ hu)
    (by rw [hq]; exact mul_ne_zero (by norm_num) hu) (hr ▸ hu)
  rw [hs, hp, hq, hr, show t+(1-t) = 1 by ring] at he
  have ha : b*d*(1-t+2)*2*(1-t)^2 / (3*(2*u)) = w₀ (atom t b) := by
    field_simp
    simp only [d,u,w₀,w₁,atom]
    ring
  have hc : u^3 / (2*u*u) = w₂ (atom t b) := by
    field_simp
    simp only [u,w₂,atom]
    ring
  have hz : b*d*t*1*(1-t)^2 / (3*u) = w₃ (atom t b) := by
    field_simp
    simp only [d,u,w₁,w₃,atom]
    ring
  rw [ha, hc, hz, mul_div_cancel_right₀ _ hu] at he
  unfold expand pack
  rw [← he, mul_assoc, ← nodeAdd hy, show d+w₁ (atom t b) = 0 by exact neg_add_cancel _,
    nodeZero hy, mul_one]

def interpret (x y : ℂ → H) (g : N) := expand x y g * x g.t

lemma interpretOne (hx : AdditiveLaw x) (hy : AdditiveLaw y) :
    interpret x y 1 = 1 := by
  rw [oneN]
  simp [interpret, expand, pack, w₀, w₁, w₂, w₃, nodeZero hy, atZero hx]

lemma appendX (hx : AdditiveLaw x) (y : ℂ → H) (g : N) (a : ℂ) :
    interpret x y (g * x₁ a) = interpret x y g * x a := by
  simp [interpret, expand, w₀, w₁, w₂, w₃, mulN, prod, x₁, hx g.t a, mul_assoc]

lemma appendY (hx : AdditiveLaw x) (hy : AdditiveLaw y) (h : Five x y) (g : N) (b : ℂ) :
    interpret x y (g * x₂ b) = interpret x y g * y b := by
  have he : expand x y (g * x₂ b) = expand x y g * expand x y (atom g.t b) := by
    unfold expand
    rw [← packAdd hx hy h]
    congr 1 <;> simp only [mulN, prod, x₂, atom, w₀, w₁, w₂, w₃] <;> ring
  have ht : (g * x₂ b).t = g.t := by simp [mulN, prod, x₂]
  rw [interpret, he, ht, interpolate hx hy h, mul_assoc, nodePush, interpret, mul_assoc]

lemma atNeg (hx : AdditiveLaw x) (t : ℂ) : x (-t) = (x t)⁻¹ := by
  apply mul_left_cancel (a := x t)
  rw [← hx, add_neg_cancel, atZero hx, mul_inv_cancel]

lemma appendNode (hx : AdditiveLaw x) (hy : AdditiveLaw y) (h : Five x y)
    (g : N) (t b : ℂ) :
    interpret x y (g * node x₁ x₂ t b) = interpret x y g * node x y t b := by
  rw [node, ← atNeg addX, ← mul_assoc g, ← mul_assoc g, appendX hx, appendY hx hy h,
    appendX hx, atNeg hx, node]
  simp only [mul_assoc]

/-- 在矩阵模型里，每个元素都等于其四点标准形。 -/
lemma decompose (g : N) : interpret x₁ x₂ g = g := by
  have point (t b : ℂ) : node x₁ x₂ t b = atom t b := by
    simp only [node, mulN, invN, inverse, prod, x₁, x₂, atom, N.mk.injEq]
    (repeat' apply And.intro) <;> ring1
  cases g
  simp only [interpret, expand, pack, point, mulN, prod, atom, x₁, w₀, w₁, w₂, w₃, N.mk.injEq]
  (repeat' apply And.intro) <;> ring1

lemma interpretMul (hx : AdditiveLaw x) (hy : AdditiveLaw y) (h : Five x y) (g j : N) :
    interpret x y (g*j) = interpret x y g * interpret x y j := by
  calc
    _ = interpret x y (g * interpret x₁ x₂ j) := by rw [decompose]
    _ = _ := by
      change interpret x y (g * (node x₁ x₂ 0 (w₀ j) * node x₁ x₂ 2 (w₂ j) *
        node x₁ x₂ 3 (w₃ j) * node x₁ x₂ 1 (w₁ j) * x₁ j.t)) = _
      rw [← mul_assoc g, ← mul_assoc g, ← mul_assoc g, ← mul_assoc g, appendX hx,
        appendNode hx hy h, appendNode hx hy h, appendNode hx hy h, appendNode hx hy h]
      simp only [interpret, expand, pack, mul_assoc]

end Abstract

lemma presentation : Presents := by
  intro H inst x y hx hy h
  let f : N →* H := {
    toFun := interpret x y
    map_one' := interpretOne hx hy
    map_mul' := interpretMul hx hy h }
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro a
    change interpret x y (x₁ a) = x a
    simpa only [one_mul, interpretOne hx hy] using appendX hx y 1 a
  · intro b
    change interpret x y (x₂ b) = y b
    simpa only [one_mul, interpretOne hx hy] using appendY hx hy h 1 b
  · rintro k ⟨kx, ky⟩
    have kn (t b : ℂ) : k (node x₁ x₂ t b) = node x y t b := by
      simp only [node, map_mul, map_inv, kx, ky]
    apply MonoidHom.ext
    intro g
    change k g = interpret x y g
    calc
      _ = k (interpret x₁ x₂ g) := by rw [decompose]
      _ = _ := by simp only [interpret, expand, pack, map_mul, kn, kx]

end FiveProof

open FiveProof

theorem OMA.solution : type_of% @OMA.S_mo_229904_c2.main := by
  refine ⟨model, nil, faithful, repOne, repMul, ?_, ?_, addX, addY, swapFive, full,
    ⟨leftFibre, rightFibre⟩, presentation⟩
  · exact fun _ _ h => congrArg N.t h
  · exact fun _ _ h => congrArg N.m₀ h

end
