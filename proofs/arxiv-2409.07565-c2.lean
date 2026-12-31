import OMAStatements.S_arxiv_2409_07565_c2

open OMA.S_arxiv_2409_07565_c2 PowerSeries Filter
open scoped Topology
open Letter
noncomputable section

namespace TwoMatrix

abbrev R := PowerSeries ℝ
abbrev T := PowerSeries R

def splitDisk (M : Moments) (i : Letter) (w : List Letter) : R :=
  ∑ k ∈ Finset.range w.length,
    if w[k]? = some i then M (w.take k) * M (w.drop (k+1)) else 0

lemma empty : moment [] = 1 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_one]
  simp only [moment, coeff_mk, diskCoeff]

lemma loopWord (i : Letter) (w : List Letter) :
    moment (i::w) + X * vertex moment i (other i) w = splitDisk moment i w := by
  apply PowerSeries.ext
  intro n
  have hc (w v : List Letter) :
      coeff n (moment w * moment v) =
        ∑ t : Fin (n+1), diskCoeff t.val w * diskCoeff (n - t.val) v := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => coeff k (moment w) * coeff l (moment v)) n]
    simp only [moment, coeff_mk]
    exact (Fin.sum_univ_eq_sum_range (fun t => diskCoeff t w * diskCoeff (n-t) v) (n+1)).symm
  rw [map_add, show coeff n (moment (i::w)) = diskCoeff n (i::w) from coeff_mk _ _, diskCoeff.eq_def n (i::w)]
  simp only [splitDisk, map_sum, apply_ite (coeff n), map_zero, hc]
  cases n with
  | zero => simp
  | succ m => simp only [coeff_succ_X_mul, vertex, map_add, moment, coeff_mk, sub_add_cancel]

lemma parityCoeff (a : Letter) (n : ℕ) (w : List Letter) (ho : w.count a % 2 = 1) :
    diskCoeff n w = 0 := by
  generalize he : 4*n + w.length = N
  induction N using Nat.strong_induction_on generalizing n w with
  | h N ih =>
    cases w with
    | nil => simp at ho
    | cons i w =>
      simp only [List.length_cons] at he
      have sub (m : ℕ) (v : List Letter) (hlt : 4*m + v.length < N)
          (hv : v.count a % 2 = 1) : diskCoeff m v = 0 := ih _ hlt m v hv rfl
      rw [diskCoeff.eq_def]
      dsimp only
      have hcut (k : ℕ) (hk : w[k]? = some i) :
          (w.take k).count a % 2 = 1 ∨ (w.drop (k+1)).count a % 2 = 1 := by
        obtain ⟨hlt,eq⟩ := List.getElem?_eq_some_iff.mp hk
        have hw : w.take k ++ i :: w.drop (k+1) = w := by
          rw [← eq, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
        rw [← hw, List.count_cons, List.count_append, List.count_cons] at ho
        omega
      have hz : (∑ k ∈ Finset.range w.length,
          if w[k]? = some i then ∑ t : Fin (n+1),
            diskCoeff t.val (w.take k) * diskCoeff (n-t.val) (w.drop (k+1))
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        split
        next hk =>
          apply Finset.sum_eq_zero
          intro t _
          apply mul_eq_zero.mpr
          rcases hcut k hk with h|h
          · exact Or.inl (sub _ _ (by simp; omega) h)
          · exact Or.inr (sub _ _ (by simp; omega) h)
        next => rfl
      rw [hz]
      cases n with
      | zero => simp
      | succ n =>
        have hodd (v : List Letter) (hl : v.length = w.length+3) (ho : v.count a % 2 = 1) :
            diskCoeff n v = 0 := sub _ _ (by omega) ho
        dsimp only
        rw [hodd (i::i::i::w) (by simp) (by simp only [List.count_cons] at ho ⊢; omega),
            hodd (i::other i::other i::w) (by simp) (by simp only [List.count_cons] at ho ⊢; omega),
            hodd (other i::i::other i::w) (by simp) (by simp only [List.count_cons] at ho ⊢; omega),
            hodd (other i::other i::i::w) (by simp) (by simp only [List.count_cons] at ho ⊢; omega)]
        ring

lemma parity (a : Letter) (w : List Letter) (ho : w.count a % 2 = 1) : moment w = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero, moment, coeff_mk]
  exact parityCoeff a n w ho

lemma swapCoeff (n : ℕ) (w : List Letter) : diskCoeff n (w.map other) = diskCoeff n w := by
  generalize he : 4*n + w.length = N
  induction N using Nat.strong_induction_on generalizing n w with
  | h N ih =>
    cases w with
    | nil => rfl
    | cons i w =>
      simp only [List.length_cons] at he
      have sub (m : ℕ) (v : List Letter) (hlt : 4*m + v.length < N) :
          diskCoeff m (v.map other) = diskCoeff m v := ih _ hlt m v rfl
      rw [List.map_cons, diskCoeff.eq_def n (other i :: w.map other), diskCoeff.eq_def n (i::w)]
      dsimp only
      congr 1
      · rw [List.length_map]
        apply Finset.sum_congr rfl
        intro k _
        have e : (w.map other)[k]? = some (other i) ↔ w[k]? = some i := by
          rw [List.getElem?_map]
          cases w[k]? with
          | none => simp
          | some j => cases i <;> cases j <;> decide
        simp only [e, ← List.map_take, ← List.map_drop]
        split
        · apply Finset.sum_congr rfl
          intro t _
          rw [sub _ _ (by simp; omega), sub _ _ (by simp; omega)]
        · rfl
      · cases n with
        | zero => rfl
        | succ n =>
          have h3 (a b c : Letter) : diskCoeff n (other a :: other b :: other c :: w.map other) =
              diskCoeff n (a::b::c::w) := sub n (a::b::c::w) (by simp; omega)
          simp only [h3]

/-- 展开由 n 个 A+B 组成的边界，对所有双色词求和。 -/
def total : ℕ → Moments → R
  | 0, f => f []
  | n+1, f => total n (fun w => f (A::w) + f (B::w))

lemma total_congr (n : ℕ) (f g : Moments) (h : ∀ w, w.length = n → f w = g w) :
    total n f = total n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [total, total]
    apply ih
    intro w hw
    rw [h _ (by simp [hw]), h (B::w) (by simp [hw])]

lemma total_add (n : ℕ) (f g : Moments) :
    total n (fun w => f w + g w) = total n f + total n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [total, total, total, ← ih]
    apply total_congr
    intros
    ring

lemma total_mul (n : ℕ) (a : R) (f : Moments) :
    total n (fun w => a * f w) = a * total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ← ih]
    apply total_congr
    intros
    ring

lemma total_sum (n m : ℕ) (f : ℕ → Moments) :
    total n (fun w => ∑ k ∈ Finset.range m, f k w) =
      ∑ k ∈ Finset.range m, total n (f k) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    simpa using total_mul n 0 (fun _ => 0)
  | succ m ih =>
    simp only [Finset.sum_range_succ, total_add, ih]

lemma cut_sum (n k : ℕ) (f g : Moments) (hk : k ≤ n) :
    total (n+1) (fun w => f (w.take k) * g (w.drop (k+1))) =
    2 * (total k f * total (n-k) g) := by
  induction k generalizing n f with
  | zero =>
    rw [total, total, Nat.sub_zero]
    simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, total_add, total_mul]
    ring
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [total, total.eq_2 f, Nat.succ_sub_succ, ← ih n _ (by omega)]
      apply total_congr
      intros
      simp only [List.take_succ_cons, List.drop_succ_cons]
      ring

def disk : T := mk fun n => total n moment

lemma both (w : List Letter) :
    moment (A::w) + moment (B::w) + X * (vertex moment A B w + vertex moment B A w) =
      ∑ k ∈ Finset.range w.length, moment (w.take k) * moment (w.drop (k+1)) := by
  have e : splitDisk moment A w + splitDisk moment B w =
      ∑ k ∈ Finset.range w.length, moment (w.take k) * moment (w.drop (k+1)) := by
    rw [splitDisk, splitDisk, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hl := Finset.mem_range.mp hk
    rw [List.getElem?_eq_getElem hl]
    cases w[k] <;> simp
  rw [← e, ← loopWord, ← loopWord]
  simp only [other]
  ring

lemma diskRec (n : ℕ) :
    total (n+2) moment + X * total (n+4) moment = 2 * coeff n (disk * disk) := by
  have hv : total (n+4) moment =
      total (n+1) (fun w => vertex moment A B w + vertex moment B A w) := by
    rw [total, total, total]
    apply total_congr
    intros
    unfold vertex
    ring
  rw [hv, total, ← total_mul, ← total_add]
  trans total (n+1) (fun w => ∑ k ∈ Finset.range (n+1),
      moment (w.take k) * moment (w.drop (k+1)))
  · apply total_congr
    intro w hw
    simpa only [hw] using both w
  rw [total_sum (n+1) (n+1) (fun k w => moment (w.take k) * moment (w.drop (k+1))),
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => coeff k disk * coeff l disk) n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [disk, coeff_mk]
  exact cut_sum n k moment moment (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

lemma swap : moment [B,B] = moment [A,A] := by
  apply PowerSeries.ext
  intro n
  simp only [moment, coeff_mk]
  exact swapCoeff n [A,A]

lemma marked :
    4 * derivative ℝ F₀ = -(vertex moment A B [A] + vertex moment B A [B]) := by
  apply PowerSeries.ext
  intro n
  rw [show (4 : R) = C (4 : ℝ) by rw [map_ofNat], coeff_C_mul, coeff_derivative, map_neg]
  simp only [F₀, coeff_mk]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- 取 A 的二阶矩，得到形式 Ward 恒等式 2g F₀' = m₂ - 1。 -/
lemma secondMoment : 2 * X * derivative ℝ F₀ = moment [A,A] - 1 := by
  have ha := loopWord A [A]
  have hb := loopWord B [B]
  simp [splitDisk, other, empty, swap] at ha hb
  apply mul_left_cancel₀ (show (2 : R) ≠ 0 by
    intro he
    have hh := congrArg constantCoeff he
    norm_num [map_ofNat] at hh)
  linear_combination X * marked - ha - hb

lemma probeTwo : total 2 moment = 2 * moment [A,A] := by
  simp only [total, parity A [A,B] (by decide), parity A [B,A] (by decide), swap]
  ring

lemma loop :
    (disk - 1) * X ^ 2 + C (X : R) * (disk - 1 - C (total 2 moment) * X ^ 2) =
      2 * (disk * disk) * X ^ 4 := by
  have e0 : total 0 moment = 1 := empty
  have e1 : total 1 moment = 0 := by
    simp [total, parity A [A] (by decide), parity B [B] (by decide)]
  have e3 : total 3 moment = 0 := by
    have e := both []
    simp only [vertex, parity A [A] (by decide), parity B [B] (by decide),
      List.length_nil, Finset.range_zero, Finset.sum_empty, zero_add] at e
    have h := (mul_eq_zero.mp e).resolve_left X_ne_zero
    simp only [total]
    linear_combination h
  apply PowerSeries.ext
  intro n
  by_cases hn : n < 4
  · interval_cases n <;>
      norm_num [map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_one, coeff_C, disk, e0, e1, e3]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
  rw [Nat.add_comm 4, map_add, coeff_mul_X_pow _ 4 k, show (2 : T) = C (2 : R) by rw [map_ofNat],
    coeff_C_mul, coeff_C_mul, map_sub, coeff_mul_X_pow _ 2 (k+2), coeff_mul_X_pow _ 2 (k+2)]
  simp only [map_sub, coeff_one, coeff_C, Nat.succ_ne_zero, if_false, sub_zero, disk, coeff_mk]
  exact diskRec k

/- 在 ℝ[[g]][[z]] 中，若 W 在原点为零且 W(0,z) 非零，则 W 无法整除只依赖 g 的非零级数。对 g 取模，再消去 g 并迭代。 -/
lemma vertical {W : T} (hw : PowerSeries.map constantCoeff W ≠ 0)
    (hw0 : constantCoeff (constantCoeff W) = 0)
    (p : R) (hd : W ∣ C p) : p = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n generalizing p with
  | zero =>
    obtain ⟨q,hq⟩ := hd
    have h := congrArg (fun f : T => constantCoeff (constantCoeff f)) hq
    simpa [coeff_zero_eq_constantCoeff, hw0] using h
  | succ n ih =>
    obtain ⟨q,hq⟩ := hd
    have h : constantCoeff p = 0 := by
      simpa [hw0] using congrArg (fun f : T => constantCoeff (constantCoeff f)) hq
    have hq0 : PowerSeries.map constantCoeff q = 0 := by
      have e := congrArg (PowerSeries.map (constantCoeff (R := ℝ))) hq
      rw [PowerSeries.map_C, h, map_zero, map_mul] at e
      exact (mul_eq_zero.mp e.symm).resolve_left hw
    have hqd : ∀ j, (X : R) ∣ coeff j q := by
      intro j
      rw [X_dvd_iff, ← coeff_map, hq0, map_zero]
    choose b hb using hqd
    have eq : q = C (X : R) * mk b := by
      apply PowerSeries.ext
      intro i
      rw [coeff_C_mul, coeff_mk, ← hb i]
    obtain ⟨p',hp⟩ := X_dvd_iff.mpr h
    rw [hp, map_mul, eq, mul_left_comm W] at hq
    have hn : C (X : R) ≠ (0 : T) := by
      intro e
      exact X_ne_zero (R := ℝ) (by simpa using congrArg constantCoeff e)
    rw [hp, coeff_succ_X_mul]
    exact ih p' ⟨mk b, mul_left_cancel₀ hn hq⟩

/-- 三次多项式与其导数的 Bézout 恒等式。 -/
lemma discr_dvd (w a b c d x : T)
    (p : w ∣ a*x^3 + b*x^2 + c*x + d) (q : w ∣ 3*a*x^2 + 2*b*x + c) :
    w ∣ b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d := by
  let u := -27*a^2*d + 15*a*b*c - 4*b^3 + x*(18*a^2*c - 6*a*b^2)
  let v := 3*a*b*d - 4*a*c^2 + b^2*c + x^2*(-6*a^2*c + 2*a*b^2) +
    x*(9*a^2*d - 7*a*b*c + 2*b^3)
  convert dvd_add (dvd_mul_of_dvd_right p u) (dvd_mul_of_dvd_right q v) using 1
  dsimp [u,v]
  ring

/-- 对 z² 的三次多项式，若它等于满足下述消失条件的形式级数的平方，则判别式为零。 -/
lemma discr (W : T) (a b c d : R)
    (hw : PowerSeries.map constantCoeff W ≠ 0)
    (hw0 : constantCoeff (constantCoeff W) = 0)
    (hw1 : constantCoeff W ≠ 0)
    (e : W^2 = C a * (X^2)^3 + C b * (X^2)^2 + C c * X^2 + C d) :
    b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d = 0 := by
  have der := congrArg (derivative R) e
  simp only [derivative_pow, map_add, Derivation.leibniz, derivative_C, derivative_X,
    smul_eq_mul, Nat.cast_ofNat] at der
  let q : T := 3 * C a * (X^2)^2 + 2 * C b * X^2 + C c
  have hd : W * derivative R W = X * q := by
    apply mul_left_cancel₀ (show (2 : T) ≠ 0 by
      intro he
      have hh := congrArg (fun f : T => constantCoeff (constantCoeff f)) he
      norm_num [map_ofNat] at hh)
    dsimp [q]
    linear_combination der
  have hq : X ∣ derivative R W := by
    rw [X_dvd_iff]
    have hh := congrArg constantCoeff hd
    rw [map_mul, map_mul, constantCoeff_X, zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hw1
  obtain ⟨y,hy⟩ := hq
  rw [hy, mul_left_comm W] at hd
  apply vertical hw hw0
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  apply discr_dvd W (C a) (C b) (C c) (C d) (X^2)
  · rw [← e, sq]
    exact dvd_mul_right _ _
  · exact ⟨y, (mul_left_cancel₀ X_ne_zero hd).symm⟩

def curve {K : Type} [CommRing K] (g u : K) : K :=
  1 + 36*g + 216*g^2 + 432*g^3*u

theorem algebraic :
    (1 + 36*X + 216*X^2*moment [A,A])^2 = (1+24*X)^3 := by
  let W : T := X^2 + C X - 4 * disk * X^4
  have hw : PowerSeries.map constantCoeff W ≠ 0 := by
    dsimp [W]
    rw [map_sub, map_add, PowerSeries.map_C, constantCoeff_X, map_zero, add_zero,
      map_mul, map_pow, map_pow, PowerSeries.map_X]
    intro e
    have hn := congrArg (coeff 2) e
    norm_num [coeff_mul_X_pow', coeff_X_pow] at hn
  have hwc : constantCoeff W = X := by simp [W]
  have e := discr W (-8*(1+X*total 2 moment)) (1-8*X) (2*X) (X^2) hw
    (by rw [hwc, constantCoeff_X]) (by rw [hwc]; exact X_ne_zero) (by
      dsimp [W]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, map_one]
      linear_combination -8 * (X : T)^4 * loop)
  rw [probeTwo] at e
  apply mul_left_cancel₀ (show -(4 : R)*X^2 ≠ 0 by
    exact mul_ne_zero (neg_ne_zero.mpr (by
      intro he
      have hh := congrArg constantCoeff he
      norm_num [map_ofNat] at hh)) (pow_ne_zero _ X_ne_zero))
  linear_combination 27 * e

/- 只使用自由能解析芽的收敛性，无需假定全部盘面级数同时收敛。 -/
def Sums (x : ℝ) (p : R) (a : ℝ) := HasSum (fun n => x^n * coeff n p) a

namespace Sums

variable {x a b : ℝ} {p q : R}

lemma const (x a : ℝ) : Sums x (C a) a := by
  apply (hasSum_ite_eq (0 : ℕ) a).congr_fun
  intro n
  by_cases h : n = 0 <;> simp [coeff_C, h]

lemma var (x : ℝ) : Sums x X x := by
  apply (hasSum_ite_eq (1 : ℕ) x).congr_fun
  intro n
  by_cases h : n = 1 <;> simp [coeff_X, h]

lemma add (ha : Sums x p a) (hb : Sums x q b) : Sums x (p+q) (a+b) := by
  apply (HasSum.add ha hb).congr_fun
  intro n
  rw [map_add, mul_add]

lemma convolution {u v : ℕ → ℝ} (hu : HasSum u a) (hv : HasSum v b) :
    HasSum (fun n => ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, u i.1 * v i.2) (a*b) := by
  have hs := summable_mul_of_summable_norm hu.summable.norm hv.summable.norm
  have hh := (summable_sum_mul_antidiagonal_of_summable_mul hs).hasSum
  rw [← hu.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hv.summable hs,
    hu.tsum_eq, hv.tsum_eq] at hh
  exact hh

lemma scale (x : ℝ) (n : ℕ) (p q : R) :
    x^n * coeff n (p*q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
       (x^ij.1 * coeff ij.1 p) * (x^ij.2 * coeff ij.2 q) := by
  rw [coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have h : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← h, pow_add]
  exact mul_mul_mul_comm _ _ _ _

lemma mul (ha : Sums x p a) (hb : Sums x q b) : Sums x (p*q) (a*b) := by
  unfold Sums at *
  exact (convolution ha hb).congr_fun (fun n => scale x n p q)

lemma pow (ha : Sums x p a) (n : ℕ) : Sums x (p^n) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using const x 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul ha

lemma identity (ha : Sums x (moment [A,A]) a) :
    (1+36*x+216*x^2*a)^2 = (1+24*x)^3 := by
  have hx := var x
  have hl : Sums x ((1+36*X+216*X^2*moment [A,A])^2) ((1+36*x+216*x^2*a)^2) := by
    simpa only [map_ofNat, map_one] using
      (((const x 1).add ((const x 36).mul hx)).add
        (((const x 216).mul (hx.pow 2)).mul ha)).pow 2
  have hr : Sums x ((1+24*X)^3) ((1+24*x)^3) := by
    simpa only [map_ofNat, map_one] using ((const x 1).add ((const x 24).mul hx)).pow 3
  rw [algebraic] at hl
  exact HasSum.unique hl hr
end Sums

lemma derivativeSeries {f : ℝ → ℝ} {gc : ℝ} (hb : Branch f gc) :
    ∀ᶠ x in 𝓝 (0 : ℝ), Sums x (derivative ℝ F₀) (deriv f x) := by
  obtain ⟨_, r, hr⟩ := hb
  filter_upwards [hr.fderiv.eventually_hasSum] with x hx
  have hs := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasSum hx
  rw [zero_add] at hs
  apply hs.congr_fun
  intro n
  rw [coeff_derivative, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  change _ = (x^n • (_ : ℝ →L[ℝ] ℝ)) (1 : ℝ)
  rw [smul_apply, FormalMultilinearSeries.derivSeries_coeff_one,
    FormalMultilinearSeries.coeff_ofScalars, nsmul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- 在零点的去心邻域内证明 §4.1.2 的实函数导数公式。 -/
lemma derivativeFormula {f : ℝ → ℝ} {gc : ℝ} (hb : Branch f gc) :
    ∀ᶠ g in 𝓝 (0 : ℝ), g ≠ 0 →
      ∃ m₂ : ℝ, Sums g (moment [A,A]) m₂ ∧ deriv f g = (m₂ - 1) / (2*g) := by
  filter_upwards [derivativeSeries hb] with g hg
  intro hne
  refine ⟨2*g*deriv f g + 1, ?_, ?_⟩
  · have h := (((Sums.const g 2).mul (Sums.var g)).mul hg).add (Sums.const g 1)
    rwa [map_ofNat, map_one, secondMoment, sub_add_cancel] at h
  · field_simp
    ring

lemma continuation {f : ℝ → ℝ} {gc : ℝ} (hg : gc < 0) (hb : Branch f gc) :
    ∀ g ∈ Set.Ioc gc 0, (curve g (deriv f g))^2 = (1+24*g)^3 := by
  have hf := hb.1
  have ha : AnalyticOnNhd ℝ (fun g => (curve g (deriv f g))^2) (Set.Ioc gc 0) := by
    intro x hx
    have hd := hf.deriv x hx
    unfold curve
    fun_prop
  have hb' : AnalyticOnNhd ℝ (fun g : ℝ => (1+24*g)^3) (Set.Ioc gc 0) := by
    intro x hx
    fun_prop
  apply ha.eqOn_of_preconnected_of_eventuallyEq hb' isPreconnected_Ioc (show (0 : ℝ) ∈
    Set.Ioc gc 0 from ⟨hg, le_rfl⟩)
  filter_upwards [derivativeFormula hb] with g h
  by_cases h0 : g = 0
  · simp [curve, h0]
  obtain ⟨m₂, hm, hder⟩ := h h0
  have e : curve g (deriv f g) = 1+36*g+216*g^2*m₂ := by
    rw [hder]
    unfold curve
    field_simp
    ring
  rw [e]
  exact Sums.identity hm

/-- 平方等于仿射函数的三次方时，平方的底数不能有非零的平方根修正项，在仿射函数的零点也成立。 -/
lemma cusp (L K r : ℝ) (U : ℝ → ℝ)
    (hu : Tendsto U (𝓝[>] 0) (𝓝 r))
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, (L + Real.sqrt h * U h)^2 = (K + 24*h)^3) :
    r = 0 := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using ht.sqrt
  have e0 : L^2 = K^3 := by
    have h1 := (tendsto_const_nhds (x := L) |>.add (hs.mul hu)).pow 2
    have h2 := (tendsto_const_nhds (x := K) |>.add (tendsto_const_nhds (x := (24 : ℝ)) |>.mul ht)).pow 3
    simpa using tendsto_nhds_unique_of_eventuallyEq h1 h2 he
  let P := fun h : ℝ => 72*K^2 + 1728*K*h + 13824*h^2
  have hp : Tendsto P (𝓝[>] 0) (𝓝 (72*K^2)) := by
    simpa [P] using ((tendsto_const_nhds (x := 72*K^2)).add
      ((tendsto_const_nhds (x := 1728*K)).mul ht)).add
        ((tendsto_const_nhds (x := (13824 : ℝ))).mul (ht.pow 2))
  have hdiff : ∀ᶠ h : ℝ in 𝓝[>] 0,
      2*L*U h + Real.sqrt h * (U h)^2 = Real.sqrt h * P h := by
    filter_upwards [he, self_mem_nhdsWithin] with h eh hh
    have hh' : 0 < h := hh
    apply mul_left_cancel₀ (Real.sqrt_pos.2 hh').ne'
    dsimp [P]
    linear_combination eh - e0 - (72*K^2 + 1728*K*h + 13824*h^2) * Real.sq_sqrt hh'.le
  have e1 : 2*L*r = 0 := by
    have h1 := ((tendsto_const_nhds (x := 2*L)).mul hu).add (hs.mul (hu.pow 2))
    simpa using tendsto_nhds_unique_of_eventuallyEq h1 (hs.mul hp) hdiff
  by_contra hr
  have hl : L = 0 := by
    have := (mul_eq_zero.mp e1).resolve_right hr
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hk : K = 0 := by simpa [hl] using e0.symm
  have hfinal : ∀ᶠ h : ℝ in 𝓝[>] 0, (U h)^2 = P h := by
    filter_upwards [hdiff, self_mem_nhdsWithin] with h eh hh
    apply mul_left_cancel₀ (Real.sqrt_pos.2 (show 0 < h from hh)).ne'
    simpa [hl] using eh
  have := tendsto_nhds_unique_of_eventuallyEq (hu.pow 2) hp hfinal
  simp [hk, hr] at this

end TwoMatrix
end

open TwoMatrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_07565_c2.main) := by
  rintro ⟨f, g, c, d, hg, hb, hd, ht⟩
  let P := fun h : ℝ => 36 + 216*(2*g+h) + 432*c*(3*g^2 + 3*g*h + h^2)
  let U := fun h : ℝ => Real.sqrt h * P h +
    432*(g+h)^3 * ((deriv f (g+h) - c) / Real.sqrt h)
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using hid.sqrt
  have hp : Tendsto P (𝓝[>] 0) (𝓝 (P 0)) := by
    apply Continuous.continuousWithinAt
    unfold P
    fun_prop
  have hg' : Tendsto (fun h : ℝ => 432*(g+h)^3) (𝓝[>] 0) (𝓝 (432*g^3)) := by
    simpa using (tendsto_const_nhds (x := (432 : ℝ))).mul
      (((tendsto_const_nhds (x := g)).add hid).pow 3)
  have hu : Tendsto U (𝓝[>] 0) (𝓝 (432*g^3*d)) := by
    simpa [U] using (hs.mul hp).add (hg'.mul ht)
  apply (show (432 : ℝ)*g^3*d ≠ 0 from mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hg.ne)) hd)
  apply cusp (curve g c) (1+24*g) _ U hu
  filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hg)] with h hh
  have e := continuation hg hb (g+h) ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have he : curve g c + Real.sqrt h * U h = curve (g+h) (deriv f (g+h)) := by
    have h0 := (Real.sqrt_pos.mpr hh.1).ne'
    unfold U P curve
    rw [mul_add (Real.sqrt h), ← mul_assoc (Real.sqrt h) (Real.sqrt h),
      ← sq, Real.sq_sqrt hh.1.le]
    field_simp
    ring
  rw [he, e]
  ring
