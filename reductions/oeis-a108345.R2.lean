import OMAStatements.S_oeis_a108345
import Mathlib

/-!
# A108345 via a triangular series and dyadic products

Source: OEIS A108345 and Monsky, arXiv:1009.3985
Credit: @kumagi

See also @para1lel's pending #256609 for the division into residue
classes. Here we eliminate the unknown set and all inverse series
from the remaining density tests, including the 15 mod 16 section.
-/

namespace OMA.R_oeis_a108345_R2

open PowerSeries Filter Finset
open scoped Topology
open Classical

/-- The square of a binary series doubles the indices.
Pair off the unequal summands before counting the diagonal. -/
theorem square (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f^2) = if 2 ∣ n then coeff (n/2) f else 0 := by
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j f)]
  let a := fun j : ℕ => coeff j f * coeff (n-j) f
  let p := fun j : ℕ => j = n-j
  have vanish : ∑ j ∈ (range (n+1)).filter (fun j => ¬ p j), a j = 0 := by
    refine sum_involution (fun j _ => n-j) ?_ ?_ ?_ ?_
    · intro j hj
      have le := (mem_range.mp (mem_filter.mp hj).1)
      dsimp [a]
      rw [show n-(n-j) = j by omega,mul_comm (coeff (n-j) f),CharTwo.add_self_eq_zero]
    · intro j hj _ eq
      exact (mem_filter.mp hj).2 eq.symm
    · intro j hj
      simp only [mem_filter,mem_range,p] at hj ⊢
      omega
    · intro j hj
      simp only [mem_filter,mem_range,p] at hj
      omega
  change (∑ j ∈ range (n+1), a j) = _
  rw [← sum_filter_add_sum_filter_not _ p,vanish,add_zero]
  split_ifs with h
  · have single : (range (n+1)).filter p = {n/2} := by
      ext j
      simp only [mem_filter,mem_range,p,mem_singleton]
      omega
    rw [single,sum_singleton]
    dsimp [a]
    rw [show n-n/2 = n/2 by omega,← sq,ZMod.pow_card]
  · have empty : (range (n+1)).filter p = ∅ := by
      ext j
      simp only [mem_filter,mem_range,p,notMem_empty,iff_false]
      omega
    rw [empty,sum_empty]

theorem scale (f : PowerSeries (ZMod 2)) (k n : ℕ) :
    coeff (2^k * n) (f^(2^k)) = coeff n f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_mul,show 2^k * 2 * n = 2 * (2^k * n) by ring,square]
    simpa using ih

theorem gap (f : PowerSeries (ZMod 2)) (k n : ℕ) (h : ¬ 2^k ∣ n) :
    coeff n (f^(2^k)) = 0 := by
  induction k generalizing n with
  | zero => simp at h
  | succ k ih =>
    rw [pow_succ,pow_mul,square]
    split_ifs with d
    · apply ih
      rintro ⟨m,hm⟩
      apply h
      exact ⟨m,by rw [pow_succ,mul_right_comm,← hm]; omega⟩
    · rfl

/-- The parity hypothesis is the coefficient identity, including
the constant term. Proving both directions avoids vacuity. -/
theorem reciprocal (N : Set ℕ) :
    let g := PowerSeries.mk fun n => if ∃ a : ℕ, a^2 = n then (1 : ZMod 2) else 0
    let B := PowerSeries.mk fun n => if n ∈ N then (1 : ZMod 2) else 0
    (0 ∈ N ∧ ∀ m : ℕ, 1 ≤ m →
      Even ((range (m+1)).filter (fun s => s^2 ≤ m ∧ m-s^2 ∈ N)).card) ↔
    g * B = 1 := by
  intro g B
  have atZero : coeff 0 (g*B) = 1 ↔ 0 ∈ N := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i g * coeff j B)]
    simp [g,B,coeff_mk]
  have count (m : ℕ) : coeff m (g*B) =
      (((range (m+1)).filter (fun s => s^2 ≤ m ∧ m-s^2 ∈ N)).card : ZMod 2) := by
    let p := fun i : ℕ => (∃ a : ℕ, a^2 = i) ∧ m-i ∈ N
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i g * coeff j B)]
    calc
      _ = ∑ i ∈ (range (m+1)).filter p, (1 : ZMod 2) := by
        rw [sum_filter]
        refine sum_congr rfl (fun i _ => ?_)
        by_cases h : ∃ a : ℕ, a^2 = i <;> simp [g,B,coeff_mk,h]
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        congr 1
        symm
        refine card_bij (fun s _ => s^2) ?_ ?_ ?_
        · intro s hs
          obtain ⟨_,h,t⟩ := mem_filter.mp hs
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),⟨s,rfl⟩,t⟩
        · intro s _ t _ h
          nlinarith
        · intro i hi
          obtain ⟨l,⟨s,rfl⟩,t⟩ := mem_filter.mp hi
          have := mem_range.mp l
          exact ⟨s,mem_filter.mpr ⟨mem_range.mpr (by nlinarith),by omega,t⟩,rfl⟩
  constructor
  · rintro ⟨z,e⟩
    ext m
    rw [coeff_one]
    split_ifs with hm
    · subst m; exact atZero.mpr z
    · rw [count,ZMod.natCast_eq_zero_iff]
      exact even_iff_two_dvd.mp (e m (by omega))
  · intro h
    refine ⟨atZero.mp (by rw [h,coeff_one,if_pos rfl]),?_⟩
    intro m hm
    rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff,← count,h,coeff_one,if_neg (by omega)]

theorem stride (f : PowerSeries (ZMod 2)) (k n : ℕ) :
    coeff n (f^(2^k)) = if 2^k ∣ n then coeff (n / 2^k) f else 0 := by
  split_ifs with h
  · obtain ⟨m,rfl⟩ := h
    rw [scale,Nat.mul_div_cancel_left _ (by positivity)]
  · exact gap f k n h

theorem shift (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff (n+1) (X * f) = coeff n f := by
  simpa only [pow_one] using coeff_X_pow_mul f 1 n

/-- For odd squares, ((2a+1)^2-1)/8 is triangular. -/
theorem dissect :
    let g := PowerSeries.mk fun n => if ∃ a : ℕ, a^2 = n then (1 : ZMod 2) else 0
    let T := PowerSeries.mk fun n => if ∃ a : ℕ, (2*a+1)^2 = 8*n+1 then (1 : ZMod 2) else 0
    g = g^4 + X * T^8 := by
  intro g T
  have four (n : ℕ) : coeff n (g^4) =
      if ∃ a : ℕ, (2*a)^2 = n then (1 : ZMod 2) else 0 := by
    rw [show (4 : ℕ) = 2^2 by decide,stride]
    by_cases e : ∃ a : ℕ, (2*a)^2 = n
    · rw [if_pos e]
      obtain ⟨a,rfl⟩ := e
      rw [show (2*a)^2 = 2^2*a^2 by ring,if_pos (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ (by decide)]
      exact (coeff_mk _ _).trans (if_pos ⟨a,rfl⟩)
    · rw [if_neg e]
      split_ifs with d
      · unfold g
        rw [coeff_mk,if_neg]
        rintro ⟨a,h⟩
        exact e ⟨a,by rw [mul_pow,h,Nat.mul_div_cancel' d]⟩
      · rfl
  have eight (n : ℕ) : coeff n (X * T^8) =
      if ∃ a : ℕ, (2*a+1)^2 = n then (1 : ZMod 2) else 0 := by
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul,if_neg]
      rintro ⟨a,h⟩
      exact (by positivity : 0 < (2*a+1)^2).ne' h
    | succ n =>
      rw [shift,show (8 : ℕ) = 2^3 by decide,stride]
      by_cases e : ∃ a : ℕ, (2*a+1)^2 = n+1
      · rw [if_pos e]
        obtain ⟨a,h⟩ := e
        have d : 8 ∣ n := by
          have q : n = 4*(a*(a+1)) := by nlinarith
          rcases Nat.even_or_odd a with ⟨b,rfl⟩|⟨b,rfl⟩
          · exact ⟨b*(b+b+1),by rw [q]; ring⟩
          · exact ⟨(2*b+1)*(b+1),by rw [q]; ring⟩
        rw [if_pos (show 2^3 ∣ n from d)]
        unfold T
        rw [coeff_mk,if_pos]
        exact ⟨a,by rw [show (2:ℕ)^3 = 8 by decide,Nat.mul_div_cancel' d,h]⟩
      · rw [if_neg e]
        split_ifs with d
        · unfold T
          rw [coeff_mk,if_neg]
          rintro ⟨a,h⟩
          have hd : 8 ∣ n := d
          change (2*a+1)^2 = 8*(n/8)+1 at h
          rw [Nat.mul_div_cancel' hd] at h
          exact e ⟨a,h⟩
        · rfl
  ext n
  rw [map_add,four,eight]
  unfold g
  rw [coeff_mk]
  by_cases h : ∃ a : ℕ, a^2 = n
  · rw [if_pos h]
    obtain ⟨a,rfl⟩ := h
    rcases Nat.even_or_odd a with ⟨b,rfl⟩|⟨b,rfl⟩
    · rw [if_pos ⟨b,by ring⟩,if_neg,add_zero]
      rintro ⟨a,r⟩
      have : 2*a+1 = b+b := by nlinarith
      omega
    · rw [if_neg (show ¬ ∃ a : ℕ, (2*a)^2 = (2*b+1)^2 from ?_),if_pos ⟨b,rfl⟩,zero_add]
      rintro ⟨a,r⟩
      have : 2*a = 2*b+1 := by nlinarith
      omega
  · rw [if_neg h,if_neg (fun ⟨a,e⟩ => h ⟨2*a,e⟩),
      if_neg (fun ⟨a,e⟩ => h ⟨2*a+1,e⟩),zero_add]

/-- The three summands of P occur at indices of valuations 0,1,2. -/
theorem holes (g T : PowerSeries (ZMod 2)) :
    let D := X * T^8
    let P := X * (g^2 + D*g^4 + D^3*g^8)
    ∀ n : ℕ, 8 ∣ n → coeff n P = 0 := by
  intro D P n h
  have factored : P = X^1*g^2 + X^2*(T^2*g)^4 + X^4*(T^3*g)^8 := by
    dsimp [P,D]
    ring
  rw [factored,map_add,map_add,coeff_X_pow_mul',coeff_X_pow_mul',coeff_X_pow_mul']
  have z (j k : ℕ) (f : PowerSeries (ZMod 2))
      (h' : j ≤ n → ¬ 2^k ∣ n-j) :
      (if j ≤ n then coeff (n-j) (f^(2^k)) else 0) = 0 := by
    split_ifs with d
    · exact gap _ _ _ (h' d)
    · rfl
  have a := z 1 1 g (by norm_num; omega)
  have b := z 2 2 (T^2*g) (by norm_num; omega)
  have c := z 4 3 (T^3*g) (by norm_num; omega)
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) a b) c).trans (by simp)

/-- Remove three layers of the reciprocal. Multiplication by X
makes the last summand a pure eighth power. -/
theorem peel (g T B : PowerSeries (ZMod 2)) (hg : g = g^4 + X*T^8) (hb : g*B = 1) :
    let D := X * T^8
    let P := X * (g^2 + D*g^4 + D^3*g^8)
    let R := X * T^7 * B
    X * B = P + R^8 ∧ R*T = 1+g^3 := by
  intro D P R
  have dbl (x : PowerSeries (ZMod 2)) : x+x = 0 := by
    ext n
    rw [map_add,map_zero,CharTwo.add_self_eq_zero]
  have addSquare (x y : PowerSeries (ZMod 2)) : (x+y)^2 = x^2 + y^2 := by
    calc
      _ = x^2 + y^2 + (x*y + x*y) := by ring
      _ = _ := by rw [dbl,add_zero]
  have e : B = g^2 + D*B^2 := calc
    B = g * B^2 := by rw [sq,← mul_assoc,hb,one_mul]
    _ = (g^4 + D)*B^2 := congrArg (· * B^2) hg
    _ = g^2*(g*B)^2 + D*B^2 := by ring
    _ = _ := by rw [hb]; ring
  have e2 : B^2 = g^4 + D^2*B^4 := calc
    B^2 = (g^2 + D*B^2)^2 := congrArg (· ^ 2) e
    _ = _ := by rw [addSquare]; ring
  have e4 : B^4 = g^8 + D^4*B^8 := calc
    B^4 = (g^4 + D^2*B^4)^2 := by rw [← e2]; ring
    _ = _ := by rw [addSquare]; ring
  constructor
  · calc
      X * B = X * (g^2 + D*(g^4 + D^2*(g^8 + D^4*B^8))) := by rw [← e4,← e2,← e]
      _ = _ := by dsimp [P,D,R]; ring
  · have u : D = g + g^4 := by
      calc
        D = (g^4 + D) + g^4 := by rw [add_comm (g^4),add_assoc,dbl,add_zero]
        _ = _ := congrArg (· + g^4) hg.symm
    calc
      R*T = D*B := by dsimp [D,R]; ring
      _ = g*B + g^3*(g*B) := by rw [u]; ring
      _ = _ := by rw [hb,mul_one]

/-- Below 2^k the triangular denominator can be replaced by a
finite product of k dilates. This includes k = 0. -/
theorem truncate_product (T R W : PowerSeries (ZMod 2))
    (c : coeff 0 T = 1) (h : R*T = W) (k n : ℕ) (hn : n < 2^k) :
    coeff n (W * T^(2^k-1)) = coeff n R := by
  have hk : 0 < (2:ℕ)^k := by positivity
  rw [← h,mul_assoc,← pow_succ',Nat.sub_add_cancel hk,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i R * coeff j (T^(2^k)))]
  rw [sum_eq_single n]
  · rw [Nat.sub_self,show 0 = 2^k * 0 by simp,scale,c,mul_one]
  · intro b hb ne
    have le := mem_range.mp hb
    rw [gap _ k _ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),mul_zero]
  · simp

/-- An exact count for every finite block. The first count is from
a fixed polynomial. The last count is from the changing product. -/
def H1 : Prop :=
    let g := PowerSeries.mk fun n => if ∃ a : ℕ, a^2 = n then (1 : ZMod 2) else 0
    let T := PowerSeries.mk fun n => if ∃ a : ℕ, (2*a+1)^2 = 8*n+1 then (1 : ZMod 2) else 0
    let D := X * T^8
    let P := X * (g^2 + D*g^4 + D^3*g^8)
    let U := fun k : ℕ => (1+g^3) * T^(2^k-1)
    ∀ N : Set ℕ, 0 ∈ N →
      (∀ m : ℕ, 1 ≤ m →
        Even ((range (m+1)).filter (fun s => s^2 ≤ m ∧ m-s^2 ∈ N)).card) →
    ∀ k : ℕ, ((Icc 1 (8*2^k-2)).filter (fun n => n ∈ N)).card =
      ((Ico 2 (8*2^k)).filter (fun i => coeff i P ≠ 0)).card +
      ((Ico 1 (2^k)).filter (fun j => coeff j (U k) ≠ 0)).card

theorem sections (N : Set ℕ) (P R : PowerSeries (ZMod 2))
    (eq : X * (PowerSeries.mk fun n => if n ∈ N then (1 : ZMod 2) else 0) = P + R^8)
    (hole : ∀ n : ℕ, 8 ∣ n → coeff n P = 0) (n : ℕ) :
    (8 ∣ n+1 → (n ∈ N ↔ coeff ((n+1)/8) R ≠ 0)) ∧
    (¬ 8 ∣ n+1 → (n ∈ N ↔ coeff (n+1) P ≠ 0)) := by
  have h := congrArg (coeff (n+1)) eq
  rw [shift,coeff_mk,map_add,show (8:ℕ) = 2^3 by decide,stride,
    show (2:ℕ)^3 = 8 by decide] at h
  constructor
  · intro d
    rw [if_pos d,hole _ d,zero_add] at h
    rw [← h]
    simp
  · intro d
    rw [if_neg d,add_zero] at h
    rw [← h]
    simp

/-- The unresolved 15 mod 16 coefficients with 0 < 2m < 2^k
are exactly the even entries of the finite product. -/
theorem fifteen :
    let g := PowerSeries.mk fun n => if ∃ a : ℕ, a^2 = n then (1 : ZMod 2) else 0
    let T := PowerSeries.mk fun n => if ∃ a : ℕ, (2*a+1)^2 = 8*n+1 then (1 : ZMod 2) else 0
    let U := fun k : ℕ => (1+g^3) * T^(2^k-1)
    ∀ N : Set ℕ, 0 ∈ N →
      (∀ m : ℕ, 1 ≤ m →
        Even ((range (m+1)).filter (fun s => s^2 ≤ m ∧ m-s^2 ∈ N)).card) →
    ∀ k m : ℕ, 0 < m → 2*m < 2^k →
      (16*m-1 ∈ N ↔ coeff (2*m) (U k) ≠ 0) := by
  intro g T U N z e k m hm lt
  let B := PowerSeries.mk fun n => if n ∈ N then (1 : ZMod 2) else 0
  have hb : g * B = 1 := (reciprocal N).mp ⟨z,e⟩
  obtain ⟨eq,rel⟩ := peel g T B dissect hb
  have c : coeff 0 T = 1 := (coeff_mk _ _).trans (if_pos ⟨0,rfl⟩)
  unfold U
  rw [truncate_product T _ _ c rel k _ lt]
  have h := (sections N _ _ eq (holes g T) (16*m-1)).1 (by omega)
  rwa [show (16*m-1+1)/8 = 2*m by omega] at h

theorem blocks : H1 := by
  unfold H1
  intro g T D P U N z e k
  let B := PowerSeries.mk fun n => if n ∈ N then (1 : ZMod 2) else 0
  have hb : g * B = 1 := (reciprocal N).mp ⟨z,e⟩
  obtain ⟨eq,rel⟩ := peel g T B dissect hb
  have c : coeff 0 T = 1 := (coeff_mk _ _).trans (if_pos ⟨0,rfl⟩)
  have s := sections N P _ eq (holes g T)
  have h (n : ℕ) (d : 8 ∣ n+1) (lt : (n+1)/8 < 2^k) :
      n ∈ N ↔ coeff ((n+1)/8) (U k) ≠ 0 := by
    unfold U
    rw [truncate_product T _ _ c rel k _ lt]
    exact (s n).1 d
  rw [← card_filter_add_card_filter_not (s := (Icc 1 (8*2^k-2)).filter (fun n => n ∈ N))
    (fun n => 8 ∣ n+1),add_comm]
  congr 1
  · refine card_bij (fun n _ => n+1) ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter,mem_Icc] at hn
      exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),((s n).2 hn.2).mp hn.1.2⟩
    · intro n _ i _ eq'
      omega
    · intro i hi
      obtain ⟨r,u⟩ := mem_filter.mp hi
      have b := mem_Ico.mp r
      have d : ¬ 8 ∣ i-1+1 := by
        rw [show i-1+1 = i by omega]
        exact fun hy => u (holes g T i hy)
      refine ⟨i-1,?_,by omega⟩
      simp only [mem_filter,mem_Icc]
      exact ⟨⟨by omega,((s _).2 d).mpr (by rwa [show i-1+1 = i by omega])⟩,d⟩
  · refine card_bij (fun n _ => (n+1)/8) ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter,mem_Icc] at hn
      exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),(h n hn.2 (by omega)).mp hn.1.2⟩
    · intro i hi n hn eq'
      simp only [mem_filter,mem_Icc] at hi hn
      omega
    · intro j hj
      obtain ⟨r,u⟩ := mem_filter.mp hj
      have b := mem_Ico.mp r
      refine ⟨8*j-1,?_,by omega⟩
      simp only [mem_filter,mem_Icc]
      refine ⟨⟨by omega,(h _ (by omega) (by omega)).mpr ?_⟩,by omega⟩
      rwa [show (8*j-1+1)/8 = j by omega]

/-- Count only at aligned block ends. The normalization costs a
bounded factor in both directions. -/
theorem dyadic (A : ℕ → ℕ) (mono : Monotone A) :
    Tendsto (fun n : ℕ => (A n : ℝ) / n) atTop (𝓝 0) ↔
    Tendsto (fun k : ℕ => (A (8*2^k-2) : ℝ) / (2:ℝ)^k) atTop (𝓝 0) := by
  constructor
  · intro h
    have big : Tendsto (fun k : ℕ => 8*2^k) atTop (atTop : Filter ℕ) := by
      refine tendsto_atTop_mono (f := fun k : ℕ => 2^k) (fun k => ?_)
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
      omega
    have up := (h.comp big).mul_const (8:ℝ)
    rw [zero_mul] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
      (Eventually.of_forall fun k => by positivity) (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    calc
      _ ≤ (A (8*2^k) : ℝ) / (2:ℝ)^k := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast mono (Nat.sub_le (8*2^k) 2)
      _ = _ := by field_simp
  · intro h
    have big : Tendsto (Nat.log 2) atTop atTop := by
      refine tendsto_atTop.2 (fun k => ?_)
      filter_upwards [eventually_ge_atTop (2^k)] with n hn
      exact Nat.le_log_of_pow_le (by decide) hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.comp big)
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have l := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have u := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ] at u
    have a : n ≤ 8*2^(Nat.log 2 n)-2 := by omega
    exact div_le_div₀ (by positivity) (by exact_mod_cast mono a)
      (by positivity) (by exact_mod_cast l)

/-- A limit of nonnegative counts splits without any independence
assumption. -/
theorem separate (A B C : ℕ → ℕ) (eq : ∀ k, A k = B k + C k) :
    let thin := fun f : ℕ → ℕ =>
      Tendsto (fun k : ℕ => (f k : ℝ) / (2:ℝ)^k) atTop (𝓝 0)
    thin A ↔ thin B ∧ thin C := by
  intro thin
  have down (f : ℕ → ℕ) (h : ∀ k, f k ≤ A k) (a : thin A) : thin f := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
      (Eventually.of_forall fun k => by positivity) (Eventually.of_forall fun k => ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h k) (by positivity)
  constructor
  · intro a
    exact ⟨down B (fun k => by rw [eq]; omega) a,down C (fun k => by rw [eq]; omega) a⟩
  · rintro ⟨b,c⟩
    unfold thin at *
    simpa only [eq,Nat.cast_add,add_div,zero_add] using b.add c

theorem witness : ∃ N : Set ℕ, 0 ∈ N ∧ ∀ m : ℕ, 1 ≤ m →
    Even ((range (m+1)).filter (fun s => s^2 ≤ m ∧ m-s^2 ∈ N)).card := by
  let g := PowerSeries.mk fun n => if ∃ a : ℕ, a^2 = n then (1 : ZMod 2) else 0
  let N : Set ℕ := {n | coeff n g⁻¹ ≠ 0}
  have c : constantCoeff g ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    unfold g
    rw [coeff_mk,if_pos ⟨0,rfl⟩]
    exact one_ne_zero
  refine ⟨N,(reciprocal N).mpr ?_⟩
  refine Eq.trans ?_ (PowerSeries.mul_inv_cancel g c)
  apply congrArg (g * ·)
  ext n
  rw [coeff_mk]
  split_ifs with h
  · have v : (coeff n g⁻¹).val ≠ 0 := by
      intro e
      exact h (ZMod.val_injective 2 (by simpa using e))
    have := ZMod.val_lt (coeff n g⁻¹)
    exact ((ZMod.val_eq_one (by decide : 1 < 2) _).mp (by omega)).symm
  · exact (not_not.mp (show ¬ coeff n g⁻¹ ≠ 0 from h)).symm

/-- Multiplication by T^(2^k) adds the first block to the second
because T starts with 1 + X. No higher coefficient enters. -/
theorem adjacent (T V : PowerSeries (ZMod 2)) (c : coeff 0 T = 1)
    (l : coeff 1 T = 1) (k j : ℕ) (hj : j < 2^k) :
    coeff (j+2^k) (T^(2^k) * V) = coeff (j+2^k) V + coeff j V := by
  let q := (2:ℕ)^k
  have hq : 0 < q := by unfold q; positivity
  have z : coeff 0 (T^q) = 1 := by
    simpa only [mul_zero] using (scale T k 0).trans c
  have o : coeff q (T^q) = 1 := by
    simpa only [mul_one] using (scale T k 1).trans l
  change coeff (j+q) (T^q * V) = _
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a (T^q) * coeff b V),
    ← add_sum_erase _ _ (show 0 ∈ range (j+q+1) by simp)]
  rw [sum_eq_single_of_mem q (by simp; omega)]
  · rw [z,o,Nat.sub_zero,Nat.add_sub_cancel,one_mul,one_mul]
  · intro i hi ne
    obtain ⟨nz,lt⟩ := mem_erase.mp hi
    have lt' := mem_range.mp lt
    have b : j < q := hj
    have h : ¬ q ∣ i := by
      rintro ⟨r,rfl⟩
      have r2 : 2 ≤ r := by
        by_contra! small
        interval_cases r <;> simp_all
      have := Nat.mul_le_mul_left q r2
      omega
    exact (congrArg (· * coeff (j+q-i) V) (gap T k i h)).trans (zero_mul _)

theorem increments (g T : PowerSeries (ZMod 2)) (c : coeff 0 T = 1)
    (l : coeff 1 T = 1) :
    let U := fun k : ℕ => (1+g^3) * T^(2^k-1)
    let A := fun k : ℕ => ((Ico 1 (2^k)).filter
      (fun j => coeff j (U k) ≠ 0 ∧ Even j)).card
    let M := fun k : ℕ => ((range (2^k)).filter (fun j =>
      Even (j+2^k) ∧ coeff (j+2^k) (U k) ≠ coeff j (U k))).card
    ∀ k : ℕ, A (k+1) = A k + M k := by
  intro U A M k
  have recu : U (k+1) = T^(2^k) * U k := by
    unfold U
    rw [show 2^(k+1)-1 = 2^k + (2^k-1) by rw [pow_succ]; have := Nat.two_pow_pos k; omega,
      pow_add,mul_left_comm]
  have low (j : ℕ) (hj : j < 2^k) : coeff j (U (k+1)) = coeff j (U k) := by
    rw [recu,mul_comm]
    have h := truncate_product T (U k) (U k*T) c rfl k j hj
    rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (Nat.two_pow_pos k)] at h
    exact h
  have high (j : ℕ) (hj : j < 2^k) :
      coeff (j+2^k) (U (k+1)) ≠ 0 ↔ coeff (j+2^k) (U k) ≠ coeff j (U k) := by
    rw [recu,adjacent _ _ c l k j hj,ne_eq,CharTwo.add_eq_zero]
  let p := fun j => coeff j (U (k+1)) ≠ 0 ∧ Even j
  change ((Ico 1 (2^(k+1))).filter p).card = _
  rw [← Ico_union_Ico_eq_Ico (Nat.two_pow_pos k)
    (show 2^k ≤ 2^(k+1) by rw [pow_succ]; omega),filter_union,
    card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      (Ico_disjoint_Ico_consecutive _ _ _))]
  congr 1
  · unfold A
    apply congrArg Finset.card
    exact filter_congr (fun j hj => by dsimp [p]; rw [low j (mem_Ico.mp hj).2])
  · symm
    unfold M
    refine card_bij (fun j _ => j+2^k) ?_ ?_ ?_
    · intro j hj
      obtain ⟨h,e,d⟩ := mem_filter.mp hj
      have b := mem_range.mp h
      exact mem_filter.mpr ⟨mem_Ico.mpr (by rw [pow_succ]; omega),(high j b).mpr d,e⟩
    · intro i _ j _ eq
      omega
    · intro i hi
      obtain ⟨h,d,e⟩ := mem_filter.mp hi
      have b := mem_Ico.mp h
      rw [pow_succ] at b
      have eq : i-2^k+2^k = i := by omega
      refine ⟨i-2^k,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [eq],?_⟩,eq⟩
      apply (high _ (by omega)).mp
      rwa [eq]

/-- For dyadic blocks the same limit governs total and new mass,
both divided by the old length. This also works at a nonzero limit. -/
theorem window (A M : ℕ → ℕ) (h : ∀ k, A (k+1) = A k + M k) (r : ℝ) :
    let avg := fun f : ℕ → ℕ =>
      Tendsto (fun k : ℕ => (f k : ℝ) / (2:ℝ)^k) atTop (𝓝 r)
    avg A ↔ avg M := by
  intro avg
  constructor
  · intro a
    unfold avg at a
    have t := ((a.comp (tendsto_add_atTop_nat 1)).mul_const (2:ℝ)).sub a
    rw [show r*2-r = r by ring] at t
    refine t.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply,h,Nat.cast_add,pow_succ]
    field_simp
    ring
  · intro m
    unfold avg at *
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have pos : 0 < ε / 2 := by positivity
    obtain ⟨K,hK⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp m) _ pos)
    have dist (x : ℝ) (k : ℕ) :
        |x / 2^k - r| = |x - r*2^k| / 2^k := by
      rw [div_sub' (by positivity : (2:ℝ)^k ≠ 0),mul_comm ((2:ℝ)^k) r,
        abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
    let c := |(A K : ℝ) - r*2^K|
    have bound (k : ℕ) (le : K ≤ k) :
        |(A k : ℝ) - r*2^k| ≤ c + ε/2 * 2^k := by
      induction le with
      | refl => exact le_add_of_nonneg_right (by positivity)
      | @step k le ih =>
        have w := hK k le
        rw [Real.dist_eq,dist,div_lt_iff₀ (by positivity)] at w
        rw [h,Nat.cast_add,pow_succ,show (A k : ℝ) + M k - r*(2^k*2) =
          (A k - r*2^k) + (M k - r*2^k) by ring]
        exact (abs_add_le _ _).trans (by linarith)
    have small : Tendsto (fun k : ℕ => c / (2:ℝ)^k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    filter_upwards [eventually_ge_atTop K,Metric.tendsto_nhds.mp small _ pos] with k le b
    rw [Real.dist_eq,sub_zero] at b
    have u := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^k)).mp ((le_abs_self _).trans_lt b)
    rw [Real.dist_eq,dist,div_lt_iff₀ (by positivity)]
    linarith [bound k le]

/-- Polynomial part, from the classes outside 7 mod 8. -/
def H2 : Prop :=
    let g := PowerSeries.mk fun n => if ∃ a : ℕ, a^2 = n then (1 : ZMod 2) else 0
    let T := PowerSeries.mk fun n => if ∃ a : ℕ, (2*a+1)^2 = 8*n+1 then (1 : ZMod 2) else 0
    let D := X * T^8
    let P := X * (g^2 + D*g^4 + D^3*g^8)
    Tendsto (fun k : ℕ => (((Ico 2 (8*2^k)).filter (fun i => coeff i P ≠ 0)).card : ℝ)
      / (2:ℝ)^k) atTop (𝓝 0)

/-- The class 7 mod 16, also covered by Monsky. -/
def H3 : Prop :=
    let g := PowerSeries.mk fun n => if ∃ a : ℕ, a^2 = n then (1 : ZMod 2) else 0
    let T := PowerSeries.mk fun n => if ∃ a : ℕ, (2*a+1)^2 = 8*n+1 then (1 : ZMod 2) else 0
    let U := fun k : ℕ => (1+g^3) * T^(2^k-1)
    Tendsto (fun k : ℕ => (((Ico 1 (2^k)).filter
      (fun j => coeff j (U k) ≠ 0 ∧ ¬ Even j)).card : ℝ)
      / (2:ℝ)^k) atTop (𝓝 0)

/-- The open 15 mod 16 case becomes near agreement of two adjacent
blocks on even positions. Only inputs through degree 2^(k+1)-1 enter.
Each U k is a product of k dyadic dilates of T times 1 + g^3. -/
def H4 : Prop :=
    let g := PowerSeries.mk fun n => if ∃ a : ℕ, a^2 = n then (1 : ZMod 2) else 0
    let T := PowerSeries.mk fun n => if ∃ a : ℕ, (2*a+1)^2 = 8*n+1 then (1 : ZMod 2) else 0
    let U := fun k : ℕ => (1+g^3) * T^(2^k-1)
    Tendsto (fun k : ℕ => (((range (2^k)).filter (fun j =>
      Even (j+2^k) ∧ coeff (j+2^k) (U k) ≠ coeff j (U k))).card : ℝ)
      / (2:ℝ)^k) atTop (𝓝 0)

theorem product_formula (T : PowerSeries (ZMod 2)) (k : ℕ) :
    T^(2^k-1) = ∏ i ∈ range k, T^(2^i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,← ih,← pow_add]
    congr 1
    rw [pow_succ]
    have := Nat.two_pow_pos k
    omega

/-- An unconditional quantitative equivalence for the difficult
class alone. In particular a mismatch fraction of one half among
even positions means r = 1/4 here and hence 1/32 of all indices
along these cutoffs. This makes no claim of convergence. -/
theorem transfer :
    let g := PowerSeries.mk fun n => if ∃ a : ℕ, a^2 = n then (1 : ZMod 2) else 0
    let T := PowerSeries.mk fun n => if ∃ a : ℕ, (2*a+1)^2 = 8*n+1 then (1 : ZMod 2) else 0
    let U := fun k : ℕ => (1+g^3) * T^(2^k-1)
    ∀ N : Set ℕ, 0 ∈ N →
      (∀ m : ℕ, 1 ≤ m →
        Even ((range (m+1)).filter (fun s => s^2 ≤ m ∧ m-s^2 ∈ N)).card) →
    ∀ r : ℝ,
    (Tendsto (fun k : ℕ =>
      (((Icc 1 (8*2^k-2)).filter (fun n => n % 16 = 15 ∧ n ∈ N)).card : ℝ)
        / (2:ℝ)^k) atTop (𝓝 r) ↔
    Tendsto (fun k : ℕ => (((range (2^k)).filter (fun j =>
      Even (j+2^k) ∧ coeff (j+2^k) (U k) ≠ coeff j (U k))).card : ℝ)
      / (2:ℝ)^k) atTop (𝓝 r)) := by
  intro g T U N z e r
  let A := fun k : ℕ =>
    ((Icc 1 (8*2^k-2)).filter (fun n => n % 16 = 15 ∧ n ∈ N)).card
  let E := fun k : ℕ => ((Ico 1 (2^k)).filter
      (fun j => coeff j (U k) ≠ 0 ∧ Even j)).card
  let M := fun k : ℕ => ((range (2^k)).filter (fun j =>
      Even (j+2^k) ∧ coeff (j+2^k) (U k) ≠ coeff j (U k))).card
  have count (k : ℕ) : A k = E k := by
    unfold A E
    refine card_bij (fun n _ => 2*((n+1)/16)) ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter,mem_Icc] at hn
      refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_,even_two_mul _⟩
      apply (fifteen N z e k _ (by omega) (by omega)).mp
      rw [show 16*((n+1)/16)-1 = n by omega]
      exact hn.2.2
    · intro i hi j hj eq
      simp only [mem_filter,mem_Icc] at hi hj
      omega
    · intro j hj
      obtain ⟨b,d,⟨m,hm⟩⟩ := mem_filter.mp hj
      have := mem_Ico.mp b
      rw [show j = 2*m by omega] at d
      exact ⟨16*m-1,mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega,
        (fifteen N z e k m (by omega) (by omega)).mpr d⟩,by omega⟩
  have c : coeff 0 T = 1 := (coeff_mk _ _).trans (if_pos ⟨0,rfl⟩)
  have l : coeff 1 T = 1 := (coeff_mk _ _).trans (if_pos ⟨1,rfl⟩)
  change Tendsto (fun k => (A k : ℝ) / (2:ℝ)^k) _ _ ↔ _
  rw [funext count]
  exact window E M (increments g T c l) r

/-- The two published ranges are separated from the difficult
correlation test. All three limits are necessary as well as sufficient. -/
theorem criterion (h1 : H1) :
    ∀ N : Set ℕ, 0 ∈ N →
      (∀ m : ℕ, 1 ≤ m →
        Even ((range (m+1)).filter (fun s => s^2 ≤ m ∧ m-s^2 ∈ N)).card) →
    (Tendsto (fun n : ℕ => (((Icc 1 n).filter (fun i => i ∈ N)).card : ℝ) / n) atTop (𝓝 0) ↔
    H2 ∧ H3 ∧ H4) := by
  intro N z e
  let g := PowerSeries.mk fun n => if ∃ a : ℕ, a^2 = n then (1 : ZMod 2) else 0
  let T := PowerSeries.mk fun n => if ∃ a : ℕ, (2*a+1)^2 = 8*n+1 then (1 : ZMod 2) else 0
  let D := X * T^8
  let P := X * (g^2 + D*g^4 + D^3*g^8)
  let U := fun k : ℕ => (1+g^3) * T^(2^k-1)
  let A := fun n : ℕ => ((Icc 1 n).filter (fun i => i ∈ N)).card
  let B := fun k : ℕ => ((Ico 2 (8*2^k)).filter (fun i => coeff i P ≠ 0)).card
  let C := fun k : ℕ => ((Ico 1 (2^k)).filter (fun j => coeff j (U k) ≠ 0)).card
  let E := fun k : ℕ => ((Ico 1 (2^k)).filter
      (fun j => coeff j (U k) ≠ 0 ∧ Even j)).card
  let O := fun k : ℕ => ((Ico 1 (2^k)).filter
      (fun j => coeff j (U k) ≠ 0 ∧ ¬ Even j)).card
  let M := fun k : ℕ => ((range (2^k)).filter (fun j =>
      Even (j+2^k) ∧ coeff (j+2^k) (U k) ≠ coeff j (U k))).card
  have a : Monotone A := fun _ _ le => card_le_card
    (filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl le))
  have split (k : ℕ) : C k = E k + O k := by
    unfold C E O
    simpa only [filter_filter] using
      (card_filter_add_card_filter_not (s := (Ico 1 (2^k)).filter
        (fun j => coeff j (U k) ≠ 0)) (fun j => Even j)).symm
  have c : coeff 0 T = 1 := (coeff_mk _ _).trans (if_pos ⟨0,rfl⟩)
  have l : coeff 1 T = 1 := (coeff_mk _ _).trans (if_pos ⟨1,rfl⟩)
  have r := window E M (increments g T c l) 0
  refine (dyadic A a).trans ((separate (fun k => A (8*2^k-2)) B C (h1 N z e)).trans ?_)
  have t := separate C E O split
  exact and_congr Iff.rfl (t.trans ((and_congr r Iff.rfl).trans and_comm))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a108345.main := by
  intro a b c d N z e
  exact (criterion a N z e).mpr ⟨b,c,d⟩

theorem exact_split : (type_of% @OMA.S_oeis_a108345.main) ↔ H1 ∧ H2 ∧ H3 ∧ H4 := by
  constructor
  · intro ok
    obtain ⟨N,z,e⟩ := witness
    exact ⟨blocks,(criterion blocks N z e).mp (ok N z e)⟩
  · exact fun ⟨a,b,c,d⟩ => main a b c d

end OMA.R_oeis_a108345_R2
