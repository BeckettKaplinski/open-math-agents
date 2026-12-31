import OMAStatements.S_oeis_a068722_c2
open OMA.S_oeis_a068722_c2 Finset

noncomputable section
namespace FlowCount

def box (n : ℤ) := Icc (-n) n

def common (n x y : ℤ) :=
  Icc (max 0 (max x y) - n) (min 0 (min x y) + n)

abbrev Params (n : ℤ) :=
  (x : ↥(box n)) × (y : ↥(box n)) × ↥(common n x y) × ↥(common n x y)

/- 对角参数 x = a, y = -f 固定后，另两个角 z = b, t = -e
可在同一个区间内独立选取。其余速度由守恒唯一确定。 -/
def build (x y z t : ℤ) : Walls :=
  ⟨x, z, t-x, y-z, -t, -y, -x, x-z, z, -t, t-y, y⟩

lemma valid (n : ℕ) (x y z t : ℤ) :
    IsFlow n (build x y z t) ↔
      x ∈ box n ∧ y ∈ box n ∧ z ∈ common n x y ∧ t ∈ common n x y := by
  simp only [IsFlow, build, bounded, box, common, mem_Icc, show ∀ a b c d : ℤ, max a b - c ≤ d ↔ a ≤ d+c ∧ b ≤ d+c by
      intros; rw [sub_le_iff_le_add, max_le_iff], max_le_iff,
    show ∀ a b c d : ℤ, d ≤ min a b + c ↔ d-c ≤ a ∧ d-c ≤ b by
      intros; rw [← sub_le_iff_le_add, le_min_iff], le_min_iff]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals first | trivial | omega

lemma recover (n : ℕ) (w : Walls) (hw : IsFlow n w) :
    build w.a (-w.f) w.b (-w.e) = w := by
  cases w
  simp [IsFlow, bounded] at hw
  simp only [build, Walls.mk.injEq]
  repeat' apply And.intro
  all_goals first | trivial | omega

def encode (n : ℕ) (w : {w // IsFlow n w}) : Params n := by
  have h := (valid n w.val.a (-w.val.f) w.val.b (-w.val.e)).mp
    ((recover n _ w.property).symm ▸ w.property : IsFlow n (build w.val.a (-w.val.f) w.val.b (-w.val.e)))
  exact ⟨⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, ⟨_, h.2.2.2⟩⟩

lemma same {n : ℤ} (p q : Params n) (hx : p.1.val = q.1.val)
    (hy : p.2.1.val = q.2.1.val) (hz : p.2.2.1.val = q.2.2.1.val)
    (ht : p.2.2.2.val = q.2.2.2.val) : p = q := by
  rcases p with ⟨⟨x,_⟩,⟨y,_⟩,⟨z,_⟩,⟨t,_⟩⟩
  rcases q with ⟨⟨u,_⟩,⟨v,_⟩,⟨w,_⟩,⟨r,_⟩⟩
  dsimp at hx hy hz ht
  subst u v w r
  rfl

def coords (n : ℕ) : {w // IsFlow n w} ≃ Params n where
  toFun := encode n
  invFun := fun ⟨x,y,z,t⟩ => ⟨build x y z t,
    (valid n x y z t).mpr ⟨x.property,y.property,z.property,t.property⟩⟩
  left_inv := fun w => Subtype.ext (recover n _ w.property)
  right_inv := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨t,ht⟩⟩
    apply same <;> simp [encode, build]

def width (n x y : ℤ) := min 0 (min x y) + n + 1 - (max 0 (max x y) - n)

def row (n x : ℤ) := ∑ y ∈ box n, width n x y ^ 2

lemma count (n : ℕ) : (a n : ℤ) = ∑ x ∈ box (n : ℤ), row n x := by
  have h : a n = ∑ x ∈ box (n : ℤ), ∑ y ∈ box (n : ℤ), #(common n x y) ^ 2 := by
    unfold a
    rw [Nat.card_congr (coords n), Nat.card_eq_fintype_card]
    simp only [Params, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe, sq]
    rw [← sum_finset_coe (fun x => ∑ y ∈ box (n : ℤ), #(common n x y) * #(common n x y))]
    refine sum_congr rfl fun x _ => ?_
    exact sum_finset_coe (fun y => #(common n x y) * #(common n x y)) _
  rw [h]
  push_cast
  refine sum_congr rfl fun x hx => ?_
  unfold row
  refine sum_congr rfl fun y hy => ?_
  simp only [box, mem_Icc] at hx hy
  rw [common, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  rfl

lemma telescope (f F : ℤ → ℤ) (a b : ℤ) (h : a ≤ b)
    (step : ∀ i, a ≤ i → i < b → f i = F (i+1) - F i) :
    ∑ i ∈ Ico a b, f i = F b - F a := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hb ih =>
    have e : Ico a (b+1) = insert b (Ico a b) := by
      ext i
      simp only [mem_insert, mem_Ico]
      omega
    rw [e, sum_insert (by simp), ih (fun i hi hi' => step i hi (by omega)),
      step b hb (by omega)]
    ring

lemma splitSum (f : ℤ → ℤ) {a b c : ℤ} (h : a ≤ b) (k : b ≤ c) :
    ∑ i ∈ Ico a c, f i = (∑ i ∈ Ico a b, f i) + ∑ i ∈ Ico b c, f i := by
  have e : Ico a c = Ico a b ∪ Ico b c := by
    ext i
    simp only [mem_union, mem_Ico]
    omega
  rw [e, sum_union]
  simp only [disjoint_left, mem_Ico]
  omega

lemma boxEq (n : ℤ) : box n = Ico (-n) (n+1) := by
  ext i
  simp only [box, mem_Icc, mem_Ico]
  omega

def B (u : ℤ) := u * (u-1) * (2*u-1)

def P (n x : ℤ) := B (2*n+1-x) - B (n+1-x) + 6*x*(2*n+1-x)^2 +
  (B (2*n+2-x) - B (n+1))

lemma rowPoly (n x : ℤ) (hx : 0 ≤ x) (hn : x ≤ n) : 6 * row n x = P n x := by
  let f := fun y => 6 * width n x y ^ 2
  have h₁ := telescope f (fun y => B (2*n+1-x+y)) (-n) 0 (by omega) (by
    intro y _ hy
    have e : width n x y = 2*n+1-x+y := by
      unfold width
      rw [min_eq_right (show min x y ≤ 0 by exact (min_le_right _ _).trans hy.le),
        min_eq_right (by omega : y ≤ x), max_eq_left (by omega : y ≤ x), max_eq_right hx]
      ring
    dsimp [f, B]
    rw [e]
    ring)
  have h₂ := telescope f (fun y => 6*y*(2*n+1-x)^2) 0 x hx (by
    intro y hy hy'
    unfold f width
    rw [min_eq_right hy'.le, min_eq_left hy, max_eq_left hy'.le, max_eq_right hx]
    ring)
  have h₃ := telescope f (fun y => -B (2*n+2-y)) x (n+1) (by omega) (by
    intro y hy _
    unfold f width B
    rw [min_eq_left hy, min_eq_left hx, max_eq_right hy, max_eq_right (hx.trans hy)]
    ring)
  rw [row, boxEq, mul_sum]
  change ∑ y ∈ Ico (-n) (n+1), f y = _
  rw [splitSum f (show -n ≤ 0 by omega) (by omega), splitSum f hx (by omega), h₁, h₂, h₃]
  unfold P B
  ring

lemma rowNeg (n x : ℤ) : row n (-x) = row n x := by
  unfold row
  refine sum_bij' (fun y _ => -y) (fun y _ => -y) ?_ ?_ ?_ ?_ ?_
  · simp only [box, mem_Icc]; omega
  · simp only [box, mem_Icc]; omega
  · intros; simp
  · intros; simp
  · intro y _
    congr 1
    unfold width
    simp only [min_def, max_def]
    split_ifs <;> omega

def Q (n u : ℤ) :=
  28*n^3*u - 9*n^2*u^2 + 51*n^2*u - 2*n*u^3 - 6*n*u^2 +
    34*n*u + u^4 - 3*u^3 - u^2 + 9*u

lemma total (n : ℤ) (hn : 0 ≤ n) :
    6 * (∑ x ∈ box n, row n x) = 6 * ((1+2*n+2*n^2)*(1+3*n+3*n^2)) := by
  let f := fun x => 6 * row n x
  have pos := telescope f (Q n) 0 (n+1) (by omega) (by
    intro x hx hx'
    unfold f
    rw [rowPoly n x hx (by omega)]
    unfold P B Q
    ring)
  have neg := telescope f (fun x => -Q n (1-x)) (-n) 0 (by omega) (by
    intro x hx hx'
    unfold f
    rw [← rowNeg n x, rowPoly n (-x) (by omega) (by omega)]
    unfold P B Q
    ring)
  rw [boxEq, mul_sum, splitSum f (show -n ≤ 0 by omega) (by omega), neg, pos]
  unfold Q
  ring

lemma formula (n : ℕ) :
    a n = (1+2*n+2*n^2)*(1+3*n+3*n^2) := by
  have h := total n (Int.natCast_nonneg n)
  rw [← count] at h
  have e : (a n : ℤ) = (1+2*(n : ℤ)+2*(n : ℤ)^2)*(1+3*n+3*(n : ℤ)^2) := by
    omega
  exact_mod_cast e

lemma lengthEq (k : ℕ) : 2 * prefixLen k = 3*k*(k+1) := by
  induction k with
  | zero => simp [prefixLen]
  | succ k ih =>
    rw [prefixLen, mul_add, ih]
    ring

lemma first (n : ℕ) : a n = prefixLen (2*n+2*n^2) + (2*n+2*n^2+1) := by
  rw [formula]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [mul_add 2 (prefixLen _), lengthEq]
  ring

lemma skipped (k j u : ℕ) (hj : 1 ≤ j) (hk : j ≤ 2*k) : u^2 ≠ k^2+j := by
  rcases le_or_gt u k with h | h
  · have := Nat.pow_le_pow_left h 2
    omega
  · have := Nat.pow_le_pow_left (show k+1 ≤ u by omega) 2
    nlinarith

end FlowCount
end

open FlowCount

theorem OMA.solution : type_of% @OMA.S_oeis_a068722_c2.main := by
  intro n
  rw [first]
  have e : (2*n+1)^2 + 1 = 2*(2*n+2*n^2+1) := by ring
  constructor
  · refine ⟨2*n+2*n^2+1, by omega, 2*n+2*n^2+1, by omega, Or.inl ?_⟩
    exact ⟨le_rfl, by simp, by omega⟩
  · rintro m _ hm ⟨k, hk, j, hj, (⟨hjk, hmj, hv⟩ | ⟨hjk, _, hv⟩)⟩
    · have mono : Monotone prefixLen := by
        apply monotone_nat_of_le_succ
        intro t
        rw [prefixLen]
        omega
      have := mono (show 2*n+2*n^2 ≤ k-1 by omega)
      omega
    · exact skipped k j (2*n+1) hj hjk hv
