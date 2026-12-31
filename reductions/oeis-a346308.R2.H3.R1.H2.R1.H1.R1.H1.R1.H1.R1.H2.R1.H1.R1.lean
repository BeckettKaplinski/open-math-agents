import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset Real
open scoped Classical

/-!
From first returns to weighted square counts

Put s = 2^k. For each positive q up to s², let x(q) be 5s times the
larger of the two distances to the nearest integer. Write W(b) for the
sum of exp(-65536 q / s²) over x(q) < b. These sums only use membership
in squares. In particular the three estimates below involve neither
record denominators nor any comparison of two return times.

We prove at every scale that

  W(4)/W(5) - W(1)/W(5) ≤ 1_{first return in bins 1 to 3} + W(10).

The left side is the proportion of the weight in the three middle bins.
It is at most one. If the first return q is outside these bins, all
contributing weight comes from later returns j. The differences j-q
are distinct positive integers in the doubled square by the triangle
inequality. The exponential weight of j is exactly the weight of q
times that of j-q. So all the later weight together is at most
the weight of q times W(10). This also handles an empty square by
the convention for division by zero.

Summing costs at most 2 units of n/10000 for the doubled square and
260 for the innermost square. The 3352 units from the larger subsquare
leave 3090, as required. All three window estimates remain hypotheses.

The integer bin lemmas through joint_bin and the instance transfer
are adapted from @MonMothma1ABY in the defining reduction
https://github.com/lefttosolve2/open-math-agents/pull/417005
and its source https://github.com/lefttosolve2/open-math-agents/pull/415678
We also use the imported round_nearest by @MonMothma1ABY.
-/

private lemma scaled_root_bin (n M q : ℕ) (hn : 0 < n) :
    let v := Nat.sqrt ((M*q)^2 / n)
    (v:ℝ) ≤ (M:ℝ) * (q * (1/√(n:ℝ))) ∧
      (M:ℝ) * (q * (1/√(n:ℝ))) < v + 1 := by
  intro v
  have hlo : v^2 * n ≤ (M*q)^2 :=
    (Nat.le_div_iff_mul_le hn).mp (by rw [sq]; exact Nat.sqrt_le _)
  have hhi : (M*q)^2 < (v+1)^2 * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (by rw [sq (v+1)]; exact Nat.lt_succ_sqrt _)
  have hlo' : (v:ℝ)^2 * n ≤ ((M:ℝ)*q)^2 := by exact_mod_cast hlo
  have hhi' : ((M:ℝ)*q)^2 < ((v:ℝ)+1)^2 * n := by exact_mod_cast hhi
  rw [← mul_assoc, ← div_eq_mul_one_div]
  have hp : 0 < √(n:ℝ) := by positivity
  rw [le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [mul_pow (_+1 : ℝ), Real.sq_sqrt (by positivity)]

private lemma scaled_fold (M v : ℕ) (hM : 0 < M) (x : ℝ) (h : (v:ℝ) < M*x)
    (h' : (M:ℝ)*x < v + 1) :
    let r := v % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro r t
  let m := v / M
  have hr : r < M := Nat.mod_lt _ hM
  have hc : (↑(M - 1 - r) : ℝ) + 1 + r = (M:ℝ) := by
    exact_mod_cast (show M - 1 - r + 1 + r = M by omega)
  have hv : (r:ℝ) + M * (m:ℝ) = v := by exact_mod_cast Nat.mod_add_div v M
  have hp : (0:ℝ) < M := by positivity
  let y := (M:ℝ) * (x - m)
  have h1 : (r:ℝ) < y := by dsimp only [y]; linarith
  have h2 : y < r + 1 := by dsimp only [y]; linarith
  have h3 : (↑(M-1-r):ℝ) < M - y := by linarith
  have h4 : (M:ℝ) - y < ↑(M-1-r) + 1 := by linarith
  have hx : (m:ℝ) < x := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h1
    linarith [(Nat.cast_nonneg (α:=ℝ) r)]
  have hx' : x < (m:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h3
    linarith [(Nat.cast_nonneg (α:=ℝ) (M-1-r))]
  have he : (M:ℝ) * |x - ⌊x + 1/2⌋| = min y (M-y) := by
    by_cases hmid : x < (m:ℝ)+1/2
    · have hz : ⌊x + 1/2⌋ = (m:ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_natCast, abs_of_pos (by linarith : 0 < x - m), min_eq_left]
      dsimp only [y]
      nlinarith
    · have hz : ⌊x + 1/2⌋ = (m:ℤ)+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_neg (by linarith : x - (m+1:ℝ) < 0),
        min_eq_right]
      · dsimp only [y]; ring
      dsimp only [y]
      nlinarith
  rw [he]
  dsimp only [t]
  rw [Nat.cast_min, ← min_add_add_right]
  exact ⟨lt_min ((min_le_left _ _).trans_lt h1) ((min_le_right _ _).trans_lt h3),
    lt_min ((min_le_left _ _).trans_lt h2) ((min_le_right _ _).trans_lt h4)⟩

private lemma residual_bin (n M q : ℕ) (hn : 0 < n)
    (hi : Irrational √(n:ℝ)) (hM : 0 < M) (hq : 0 < q) :
    let x := (q:ℝ) * (1/√(n:ℝ))
    let r := Nat.sqrt ((M*q)^2 / n) % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro x r t
  have hx : Irrational x := by
    dsimp only [x]
    rw [one_div]
    exact hi.inv.natCast_mul hq.ne'
  obtain ⟨hl,hu⟩ := scaled_root_bin n M q hn
  exact scaled_fold M _ hM x (hl.lt_of_ne ((hx.natCast_mul hM.ne').ne_nat _).symm) hu

private lemma joint_bin (s q : ℕ) (hs : 0 < s) (hq : 0 < q) :
    let M := 5 * s
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M - 1 - r)
    let v := max (e 2) (e 3)
    let u := fun t : ℝ => q*t - ⌊q*t+1/2⌋
    let D := max |u (1/√2)| |u (1/√3)|
    (v:ℝ) < 5 * (s * D) ∧ 5 * (s * D) < v + 1 := by
  intro M e v u D
  have hm : 0 < M := by dsimp [M]; positivity
  have ha := residual_bin 2 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  have hb := residual_bin 3 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  norm_num only [Nat.cast_ofNat] at ha hb
  change ((e 2:ℝ) < M * |u (1/√2)| ∧ M * |u (1/√2)| < e 2 + 1) at ha
  change ((e 3:ℝ) < M * |u (1/√3)| ∧ M * |u (1/√3)| < e 3 + 1) at hb
  have hM : (M:ℝ) = 5 * s := by dsimp only [M]; push_cast; rfl
  rw [← mul_assoc, ← hM]
  dsimp only [v,D]
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity), ← max_add_add_right]
  exact ⟨max_lt (ha.1.trans_le (le_max_left _ _)) (hb.1.trans_le (le_max_right _ _)),
    max_lt (ha.2.trans_le (le_max_left _ _)) (hb.2.trans_le (le_max_right _ _))⟩

private lemma tail_sum (S T : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i j, w (i+j) = w i * w j)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → j-i ∈ T)
    (q : ℕ) (hq : q ∈ S) (hmin : ∀ j ∈ S, q ≤ j) :
    ∑ j ∈ S.erase q, w j ≤ (∑ i ∈ S, w i) * ∑ d ∈ T, w d := by
  let f := fun j : ℕ => j-q
  have lt (j : ℕ) (hj : j ∈ S.erase q) : q < j :=
    (hmin j (mem_of_mem_erase hj)).lt_of_ne (ne_of_mem_erase hj).symm
  have sub : (S.erase q).image f ⊆ T := by
    intro d h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact hd q hq j (mem_of_mem_erase hj) (lt j hj)
  have inj : Set.InjOn f ↑(S.erase q) := by
    intro i hi j hj he
    have a := lt i hi
    have b := lt j hj
    dsimp [f] at he
    omega
  have lone : w q ≤ ∑ i ∈ S, w i :=
    single_le_sum (f:=w) (fun i _ => hw i) hq
  calc
    _ = w q * ∑ d ∈ (S.erase q).image f, w d := by
      rw [sum_image inj, mul_sum]
      refine sum_congr rfl ?_
      intro i hi
      rw [← hm, Nat.add_sub_of_le (lt i hi).le]
    _ ≤ _ := mul_le_mul lone (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hw i))
      (sum_nonneg fun i _ => hw i) (sum_nonneg fun i _ => hw i)

private lemma mass_bound (S T A B : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hm : ∀ i j, w (i+j) = w i * w j)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → j-i ∈ T)
    (ha : A ⊆ S)
    (P : Prop) [Decidable P]
    (hit : ∀ q ∈ S, (∀ j ∈ S, q ≤ j) → q ∈ A → q ∉ B → P) :
    (∑ q ∈ A, w q) / (∑ q ∈ S, w q) - (∑ q ∈ B, w q) / (∑ q ∈ S, w q) ≤
      (if P then (1:ℝ) else 0) + ∑ q ∈ T, w q := by
  have nn (U : Finset ℕ) : 0 ≤ ∑ i ∈ U, w i := sum_nonneg fun i _ => (hw i).le
  by_cases h : S.Nonempty
  · have hz : 0 < ∑ i ∈ S, w i := sum_pos (fun i _ => hw i) h
    rw [← sub_div, div_le_iff₀ hz]
    have le : ∑ i ∈ A, w i ≤ ∑ i ∈ S, w i :=
      sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => (hw i).le)
    by_cases hp : P
    · rw [if_pos hp, add_mul, one_mul]
      linarith only [le,nn B,mul_nonneg (nn T) hz.le]
    rw [if_neg hp, zero_add, mul_comm]
    let q := S.min' h
    have hq : q ∈ S := min'_mem _ _
    have hm' : ∀ j ∈ S, q ≤ j := fun j hj => min'_le S j hj
    refine le_trans ?_ (tail_sum S T w (fun i => (hw i).le) hm hd q hq hm')
    by_cases hqa : q ∈ A
    · have hqb : q ∈ B := by
        by_contra hn
        exact hp (hit q hq hm' hqa hn)
      have lb : w q ≤ ∑ i ∈ B, w i := single_le_sum (f:=w) (fun i _ => (hw i).le) hqb
      linarith only [le,lb,add_sum_erase S w hq]
    · have sub : A ⊆ S.erase q := fun i hi =>
        mem_erase.mpr ⟨fun e => hqa (e ▸ hi),ha hi⟩
      exact (sub_le_self _ (nn B)).trans (sum_le_sum_of_subset_of_nonneg sub
        (fun i _ _ => (hw i).le))
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty, div_zero, div_zero, sub_zero]
    exact add_nonneg (by split <;> norm_num) (nn T)

private lemma scaled_difference (s a : ℝ) (hs : 0 < s) (i j : ℕ) (hij : i < j) :
    let r := fun q : ℕ => (q:ℝ)*a - ⌊(q:ℝ)*a+1/2⌋
    s * |r i| < 5 → s * |r j| < 5 → s * |r (j-i)| < 10 := by
  intro r hi hj
  have h := OMA.R_oeis_a346308_R2_H3_R1_H2_R1.round_nearest (((j-i : ℕ):ℝ)*a)
    (⌊(j:ℝ)*a+1/2⌋ - ⌊(i:ℝ)*a+1/2⌋)
  rw [Nat.cast_sub hij.le, Int.cast_sub,
    show ((j:ℝ)-i)*a - ((⌊(j:ℝ)*a+1/2⌋:ℝ) - ⌊(i:ℝ)*a+1/2⌋) = r j - r i by
      dsimp [r]; ring] at h
  have he : |r (j-i)| ≤ |r j| + |r i| := by
    dsimp only [r]
    rw [Nat.cast_sub hij.le]
    exact h.trans (abs_sub (r j) (r i))
  refine (mul_le_mul_of_nonneg_left he hs.le).trans_lt ?_
  rw [mul_add]
  linarith

private lemma scale_bound (s : ℕ) (hs : 0 < s)
    (v : ℕ → ℕ) (P : Prop) [Decidable P]
    (toP : (∃ q ∈ Ioc 0 (s*s), 1 ≤ v q ∧ v q < 4 ∧ ∀ i ∈ Ioo 0 q, 5 ≤ v i) → P) :
    let r := fun (a : ℝ) (q : ℕ) => (q:ℝ)*a - ⌊(q:ℝ)*a+1/2⌋
    let x := fun q : ℕ => (5*(s:ℝ)) * max |r (1/√2) q| |r (1/√3) q|
    let w := fun q : ℕ => exp (-65536 * q / ((s:ℝ)*s))
    let W := fun b : ℝ => ∑ q ∈ Ioc 0 (s*s) with x q < b, w q
    (∀ q, 0 < q → (v q:ℝ) < x q ∧ x q < v q + 1) →
    W 4 / W 5 - W 1 / W 5 ≤
      (if P then (1:ℝ) else 0) + W 10 := by
  intro r x w W hbin
  let S := fun t : ℝ => (Ioc 0 (s*s)).filter (fun q => x q < t)
  have hw (i : ℕ) : 0 < w i := exp_pos _
  have hm (i j : ℕ) : w (i+j) = w i * w j := by
    dsimp only [w]
    rw [← exp_add, Nat.cast_add, mul_add, add_div]
  have hp : 0 < 5*(s:ℝ) := by positivity
  have form (i : ℕ) (b : ℝ) :
      x i < b ↔ 5*(s:ℝ) * |r (1/√2) i| < b ∧ 5*(s:ℝ) * |r (1/√3) i| < b := by
    dsimp only [x]
    rw [mul_max_of_nonneg _ _ hp.le,max_lt_iff]
  have hd (i : ℕ) (hi : i ∈ S 5) (j : ℕ) (hj : j ∈ S 5) (hij : i<j) : j-i ∈ S 10 := by
    obtain ⟨hi₁,hi₂⟩ := (form i 5).mp (mem_filter.mp hi).2
    obtain ⟨hj₁,hj₂⟩ := (form j 5).mp (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.sub_pos_of_lt hij,
      (Nat.sub_le j i).trans (mem_Ioc.mp (mem_filter.mp hj).1).2⟩,
      (form _ _).mpr ⟨scaled_difference _ _ hp i j hij hi₁ hj₁,
        scaled_difference _ _ hp i j hij hi₂ hj₂⟩⟩
  have ha : S 4 ⊆ S 5 := fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans (by norm_num)⟩
  refine mass_bound (S 5) (S 10) (S 4) (S 1) w hw hm hd ha P ?_
  intro q hq hmin h4 h1
  have hq' := (mem_filter.mp hq).1
  have hv := hbin q (mem_Ioc.mp hq').1
  have hh : 1 ≤ x q := le_of_not_gt (fun h => h1 (mem_filter.mpr ⟨hq',h⟩))
  have hl : (0:ℝ) < v q := by linarith only [hv.2,hh]
  have hu : (v q:ℝ) < 4 := hv.1.trans (mem_filter.mp h4).2
  refine toP ⟨q,hq',by exact_mod_cast hl, by exact_mod_cast hu, ?_⟩
  intro i hi
  obtain ⟨hip,hiq⟩ := mem_Ioo.mp hi
  have hn : 5 ≤ x i := by
    by_contra! h
    exact hiq.not_ge (hmin i (mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hip,hiq.le.trans (mem_Ioc.mp hq').2⟩,h⟩))
  have hm' : (4:ℝ) < v i := by linarith only [hn,(hbin i hip).2]
  exact_mod_cast hm'

private lemma combine (n : ℕ) (a b c : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P]
    (ha : 3352 * (n:ℝ) ≤ 10000 * ∑ k ∈ Ico (n/2) n, a k)
    (hb : 10000 * (∑ k ∈ Ico (n/2) n, b k) ≤ 260 * (n:ℝ))
    (hc : 10000 * (∑ k ∈ Ico (n/2) n, c k) ≤ 2 * (n:ℝ))
    (h : ∀ k, a k - b k ≤ (if P k then (1:ℝ) else 0) + c k) :
    309*n ≤ 1000 * #((Ico (n/2) n).filter P) := by
  have he := sum_le_sum (s:=Ico (n/2) n) (fun k _ => h k)
  rw [sum_sub_distrib, sum_add_distrib, sum_boole] at he
  have goal : 309*(n:ℝ) ≤ 1000 * (#((Ico (n/2) n).filter P) : ℝ) := by
    linarith only [ha,hb,hc,he]
  exact_mod_cast goal

private lemma transfer {S : Finset ℕ} {P : ℕ → Prop} {d e : DecidablePred P}
    {x : ℕ} (h : x ≤ 1000 * #(@Finset.filter ℕ P d S)) :
    x ≤ 1000 * #(@Finset.filter ℕ P e S) := by
  rw [Subsingleton.elim e d]
  exact h

/-- Mean proportion of the weight inside the square of relative radius 4/5. -/
def H1 : Prop :=
  let r := fun (a : ℝ) (q : ℕ) => (q:ℝ)*a - ⌊(q:ℝ)*a+1/2⌋
  let W := fun (k : ℕ) (b : ℝ) =>
    let s : ℕ := 2^k
    let x := fun q : ℕ => (5*(s:ℝ)) * max |r (1/√2) q| |r (1/√3) q|
    let w := fun q : ℕ => exp (-65536 * q / ((s:ℝ)*s))
    ∑ q ∈ Ioc 0 (s*s) with x q < b, w q
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    3352 * (n:ℝ) ≤ 10000 * ∑ k ∈ Ico (n/2) n, W k 4 / W k 5

/-- Mean proportion of the weight inside the square of relative radius 1/5. -/
def H2 : Prop :=
  let r := fun (a : ℝ) (q : ℕ) => (q:ℝ)*a - ⌊(q:ℝ)*a+1/2⌋
  let W := fun (k : ℕ) (b : ℝ) =>
    let s : ℕ := 2^k
    let x := fun q : ℕ => (5*(s:ℝ)) * max |r (1/√2) q| |r (1/√3) q|
    let w := fun q : ℕ => exp (-65536 * q / ((s:ℝ)*s))
    ∑ q ∈ Ioc 0 (s*s) with x q < b, w q
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    10000 * (∑ k ∈ Ico (n/2) n, W k 1 / W k 5) ≤ 260 * (n:ℝ)

/-- An unnormalized sum over the square with twice the original radius. -/
def H3 : Prop :=
  let r := fun (a : ℝ) (q : ℕ) => (q:ℝ)*a - ⌊(q:ℝ)*a+1/2⌋
  let W := fun (k : ℕ) (b : ℝ) =>
    let s : ℕ := 2^k
    let x := fun q : ℕ => (5*(s:ℝ)) * max |r (1/√2) q| |r (1/√3) q|
    let w := fun q : ℕ => exp (-65536 * q / ((s:ℝ)*s))
    ∑ q ∈ Ioc 0 (s*s) with x q < b, w q
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    10000 * (∑ k ∈ Ico (n/2) n, W k 10) ≤ 2 * (n:ℝ)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  obtain ⟨z,hz⟩ := h₃
  refine ⟨u+v+z, ?_⟩
  intro n hn
  let r := fun (a : ℝ) (q : ℕ) => (q:ℝ)*a - ⌊(q:ℝ)*a+1/2⌋
  let W := fun (k : ℕ) (b : ℝ) =>
    let s : ℕ := 2^k
    let x := fun q : ℕ => (5*(s:ℝ)) * max |r (1/√2) q| |r (1/√3) q|
    let w := fun q : ℕ => exp (-65536 * q / ((s:ℝ)*s))
    ∑ q ∈ Ioc 0 (s*s) with x q < b, w q
  let V := fun s q : ℕ =>
    let M := 5*s
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M-1-r)
    max (e 2) (e 3)
  let C := fun s : ℕ => ∃ q ∈ Ioc 0 (s*s),
    1 ≤ V s q ∧ V s q < 4 ∧ ∀ i ∈ Ioo 0 q, 5 ≤ V s i
  have bound (k : ℕ) :
      W k 4 / W k 5 - W k 1 / W k 5 ≤
        (if C (2^k) then (1:ℝ) else 0) + W k 10 := by
    let s : ℕ := 2^k
    have hs : 0 < s := by dsimp only [s]; positivity
    refine scale_bound (2^k) hs (V (2^k)) (C (2^k)) (fun h => h) ?_
    intro q hq
    have hg := joint_bin s q hs hq
    dsimp only at hg
    rw [← mul_assoc 5 (s:ℝ)] at hg
    exact hg
  exact transfer (combine n (fun k => W k 4 / W k 5) (fun k => W k 1 / W k 5)
    (fun k => W k 10) (fun k => C (2^k))
    (hu n (by omega)) (hv n (by omega)) (hz n (by omega)) bound)

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
