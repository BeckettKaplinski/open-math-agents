import OMAStatements.S_oeis_a230368_c2

open OMA.S_oeis_a230368_c2

/-! 每轮的插入只取决于旧列表中的相邻项。记录已固定的前 i 项和紧接着的一对数。 -/

private def AtPair (i a b : ℕ) : Prop :=
  ∃ (t : ℕ) (p tail : List ℕ), p.length = i ∧
    (∀ l : List ℕ, insertSums (p ++ a :: l) = p ++ insertSums (a :: l)) ∧
    stage t = p ++ a :: b :: tail

private lemma keepHead (a : ℕ) (l : List ℕ) :
    ∃ r, insertSums (a :: l) = a :: r := by
  cases l with
  | nil => exact ⟨[], rfl⟩
  | cons b l =>
    rw [insertSums]
    split <;> exact ⟨_, rfl⟩

private lemma AtPair.stable {i a b : ℕ} (h : AtPair i a b) :
    ∀ᶠ t in Filter.atTop, (stage t)[i]? = some a := by
  obtain ⟨t, p, tail, hp, fixed, ht⟩ := h
  have persist : ∀ s, t ≤ s → ∃ l, stage s = p ++ a :: l := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact ⟨b :: tail, ht⟩
    | succ s _ ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨r, hr⟩ := keepHead a l
      exact ⟨r, by rw [stage, hl, fixed, hr]⟩
  refine Filter.eventually_atTop.2 ⟨t, fun s hs => ?_⟩
  obtain ⟨l, hl⟩ := persist s hs
  rw [hl, ← hp, List.getElem?_append_right le_rfl]
  simp

private lemma AtPair.insert {i a b : ℕ} (h : AtPair i a b) (hab : 7 * b ≤ 11 * a) :
    AtPair i a (a + b) ∧ (11 * a < 7 * (a + b) → AtPair (i + 1) (a + b) b) := by
  obtain ⟨t, p, tail, hp, fixed, ht⟩ := h
  obtain ⟨r, hr⟩ := keepHead b tail
  have hs : stage (t + 1) = p ++ a :: (a + b) :: b :: r := by
    rw [stage, ht, fixed, insertSums, if_pos hab, hr]
  refine ⟨⟨t + 1, p, b :: r, hp, fixed, hs⟩, ?_⟩
  intro gap
  refine ⟨t + 1, p ++ [a], r, by simp [hp], ?_, by simpa using hs⟩
  intro l
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [fixed, insertSums, if_neg (not_le.mpr gap)]

/-! 写 (2 + √3)^k = x + y√3。三个插入轮次固定两项，并使 k 增加一。 -/

private def PellPair (k x y : ℕ) : Prop :=
  alpha ^ k = ⟨x, y⟩ ∧ (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1

private lemma PellPair.next {k x y : ℕ} (h : PellPair k x y) :
    PellPair (k + 1) (2 * x + 3 * y) (x + 2 * y) := by
  obtain ⟨hp, hn⟩ := h
  constructor
  · rw [pow_succ, hp]
    ext <;> simp [alpha] <;> ring
  · push_cast
    linear_combination hn

private lemma pairCycle {k x y : ℕ} (hxy : 5 * y < 3 * x)
    (h : AtPair (2 * k) (x + 3 * y) (x + y)) :
    AtPair (2 * k + 1) (2 * (x + 2 * y)) (x + y) ∧
    AtPair (2 * (k + 1)) ((2 * x + 3 * y) + 3 * (x + 2 * y))
      ((2 * x + 3 * y) + (x + 2 * y)) := by
  have h₁ := (h.insert (by omega)).2 (by omega)
  rw [show x + 3 * y + (x + y) = 2 * (x + 2 * y) by omega] at h₁
  refine ⟨h₁, ?_⟩
  have h₂ := (h₁.insert (by omega)).1
  have h₃ := (h₂.insert (by omega)).2 (by omega)
  convert h₃ using 1 <;> omega

private lemma reach (k : ℕ) :
    ∃ x y : ℕ, PellPair k x y ∧ 5 * y < 3 * x ∧ AtPair (2 * k) (x + 3 * y) (x + y) := by
  induction k with
  | zero =>
    exact ⟨1, 0, ⟨pow_zero _, by norm_num⟩, by decide, 0, [], [], rfl, fun _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨x, y, hp, hxy, h⟩ := ih
    exact ⟨_, _, hp.next, by omega, (pairCycle hxy h).2⟩

/-! 若两个坐标为 ar, as 且 ur + vs = 1，则整数因子恰好是 a 的因子。 -/

private lemma divisorTest {z : Zsqrtd 3} {a : ℕ} (r s u v : ℤ)
    (hre : z.re = (a : ℤ) * r) (him : z.im = (a : ℤ) * s)
    (hbez : u * r + v * s = 1) (d : ℕ) :
    (d : Zsqrtd 3) ∣ z ↔ d ∣ a := by
  rw [← Int.cast_natCast d, Zsqrtd.intCast_dvd, hre, him, ← Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨hr, hs⟩
    have he : (a : ℤ) = u * (a * r) + v * (a * s) := by
      linear_combination -(a : ℤ) * hbez
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hs _)
  · exact fun h => ⟨dvd_mul_of_dvd_left h _, dvd_mul_of_dvd_left h _⟩

private lemma PellPair.odd {k x y : ℕ} (h : PellPair k x y) (d : ℕ) :
    (d : Zsqrtd 3) ∣ alpha ^ (2 * k + 1) - 1 ↔ d ∣ x + 3 * y := by
  obtain ⟨hp, hn⟩ := h
  rw [pow_succ, two_mul, pow_add, hp]
  refine divisorTest (x + 3 * (y : ℤ)) (x + (y : ℤ)) (-(y : ℤ)) x ?_ ?_ ?_ d
  · simp [alpha]
    linear_combination hn
  · simp [alpha]
    ring
  · linear_combination hn

private lemma PellPair.even {k x y : ℕ} (h : PellPair k x y) (d : ℕ) :
    (d : Zsqrtd 3) ∣ alpha ^ (2 * k) - 1 ↔ d ∣ 2 * y := by
  obtain ⟨hp, hn⟩ := h
  rw [two_mul, pow_add, hp]
  refine divisorTest (3 * (y : ℤ)) x (-(y : ℤ)) x ?_ ?_ ?_ d
  · simp
    linear_combination hn
  · simp
    ring
  · linear_combination hn

private lemma termData (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, 0 < a ∧ (∀ᶠ t in Filter.atTop, (stage t)[n - 1]? = some a) ∧
      ∀ d : ℕ, (d : Zsqrtd 3) ∣ alpha ^ n - 1 ↔ d ∣ a := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k + 1 ∨ n = 2 * (k + 1) :=
    ⟨(n - 1) / 2, by omega⟩
  obtain ⟨x, y, hp, hxy, h⟩ := reach k
  rcases hk with rfl | rfl
  · refine ⟨x + 3 * y, by omega, ?_, hp.odd⟩
    rw [show 2 * k + 1 - 1 = 2 * k by omega]
    exact h.stable
  · refine ⟨2 * (x + 2 * y), by omega, ?_, hp.next.even⟩
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    exact (pairCycle hxy h).1.stable

private lemma termSpec (n : ℕ) (hn : 0 < n) :
    IsGreatest {d : ℕ | (d : Zsqrtd 3) ∣ alpha ^ n - 1} (silverman n) ∧
    (∀ᶠ t in Filter.atTop, (stage t)[n - 1]? = some (silverman n)) ∧
    ∀ d : ℕ, (d : Zsqrtd 3) ∣ alpha ^ n - 1 ↔ d ∣ silverman n := by
  obtain ⟨a, ha, hlim, hd⟩ := termData n hn
  have hmax : IsGreatest {d : ℕ | (d : Zsqrtd 3) ∣ alpha ^ n - 1} a :=
    ⟨(hd a).mpr (dvd_refl a), fun {d} h => Nat.le_of_dvd ha ((hd d).mp h)⟩
  have he : silverman n = a := hmax.isLUB.csSup_eq ⟨a, hmax.1⟩
  rw [he]
  exact ⟨hmax, hlim, hd⟩

/-! 在模 d 的商环中，幂等于 1 当且仅当元素的乘法阶整除指数。 -/

private lemma orderTest (d n : ℕ) (hn : 0 < n) :
    d ∣ silverman n ↔ orderOf (Ideal.Quotient.mk (Ideal.span {(d : Zsqrtd 3)}) alpha) ∣ n := by
  rw [← (termSpec n hn).2.2 d, orderOf_dvd_iff_pow_eq_one, ← map_pow,
    Ideal.Quotient.mk_eq_one_iff_sub_mem, Ideal.mem_span_singleton]

theorem OMA.solution : type_of% @OMA.S_oeis_a230368_c2.main := by
  constructor
  · intro n hn
    exact ⟨(termSpec n hn).1, (termSpec n hn).2.1⟩
  · intro m n hm hn
    have hd (d : ℕ) : d ∣ Nat.gcd (silverman m) (silverman n) ↔
        d ∣ silverman (Nat.gcd m n) := by
      rw [Nat.dvd_gcd_iff, orderTest d m hm, orderTest d n hn,
        orderTest d _ (Nat.gcd_pos_of_pos_left n hm), Nat.dvd_gcd_iff]
    exact Nat.dvd_antisymm ((hd _).mp (dvd_refl _)) ((hd _).mpr (dvd_refl _))
