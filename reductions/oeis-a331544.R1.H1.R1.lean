import OMAReductions.R_oeis_a331544_R1

-- Reduction oeis-a331544.R1.H1.R1 of step oeis-a331544.R1.H1
-- Credit: @para1lel

/-!
## Consecutive prime gaps via two-sided thresholds and a triple sieve

Let p_i start at 2, s = floor(p_N/N)+1 and w = floor(s/m)+1. In H1
the bin of a gap g is floor(g/w). The two indicators test survival
above two adjacent bin thresholds, then exchange those thresholds.
Only the difference of their frequencies needs a limit. We assume
neither a prescribed marginal distribution nor independence of gaps.

Summing these tests over r < Bm gives the sign of the difference of
bins unless both are at least Bm. Large gaps cost at most N/B by
telescoping. For the remaining error, equal bins (including genuine
ties), at most Bm w² different ordered pairs of gaps can occur.
Chebyshev's upper bound gives s → ∞ and hence mw ≤ 2s eventually.

H2 concerns all prime triples p, p+a, p+a+b starting among the first
N primes, with 1 ≤ a,b < A s. They need not be consecutive. By
Cauchy-Schwarz its mean-square bound controls the equal-bin error
by N times the square root of 4B C(2B)/m. First take B large,
then m large, then N large. The endpoint in the original indexing
costs at most one count.

For a possible sieve route to H2, ofPointwise proves sufficiency of
an upper bound with divisor weights at a, b and a+b. The estimate
for their mean uses the convergent 3/2-series. Both analytic
hypotheses remain open here.
-/

open Filter Finset
open scoped Topology

namespace OMA.R_oeis_a331544_R1_H1_R1
open OMA.S_oeis_a331544

def H1 : Prop := ∀ m : ℕ, 0 < m → ∀ r : ℕ, Tendsto (fun N : ℕ =>
    let w := (Nat.nth Nat.Prime N / N + 1) / m + 1
    (∑ i ∈ range N,
      ((if r < d i / w ∧ r ≤ d (i+1) / w then (1:ℝ) else 0) -
       (if r ≤ d i / w ∧ r < d (i+1) / w then (1:ℝ) else 0))) / N)
    atTop (𝓝 0)

def H2 : Prop := ∀ A : ℕ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    let s := Nat.nth Nat.Prime N / N + 1
    (s:ℝ)^2 * (∑ z ∈ range (A*s) ×ˢ range (A*s),
      (∑ i ∈ range N, if 0 < z.1 ∧ 0 < z.2 ∧
        (Nat.nth Nat.Prime i + z.1).Prime ∧ (Nat.nth Nat.Prime i + z.1 + z.2).Prime
        then (1:ℝ) else 0)^2) ≤ C * (N:ℝ)^2

lemma primesMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma isPrime (i : ℕ) : Nat.Prime (Nat.nth Nat.Prime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

lemma gapPos (i : ℕ) : 0 < d i := Nat.sub_pos_of_lt (primesMono (Nat.lt_succ_self i))

lemma gapNext (i : ℕ) : Nat.nth Nat.Prime i + d i = Nat.nth Nat.Prime (i+1) :=
  Nat.add_sub_of_le (primesMono.monotone (Nat.le_succ i))

lemma gapSum (N : ℕ) : (∑ i ∈ range N, d i) + 2 = Nat.nth Nat.Prime N := by
  induction N with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ N ih =>
    rw [sum_range_succ,add_right_comm,ih,gapNext]

lemma upperScale {a b : ℕ} (hb : 0 < b) : a ≤ b*(a/b+1) := by
  have := Nat.mod_lt a hb
  rw [mul_add,mul_one]
  have := Nat.div_add_mod a b
  omega

lemma eventuallyLarge (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, m ≤ Nat.nth Nat.Prime N / N + 1 := by
  have ht : Tendsto (fun i => (Nat.nth Nat.Prime i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp primesMono.tendsto_atTop
  let c := Real.log 4 + 1
  have hc : 0 < c := by have := Real.log_pos (by norm_num : (1:ℝ) < 4); unfold c; linarith
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (c * m)),
    ht.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with N hp hlog hN h0
  change c * (m:ℝ) ≤ Real.log (Nat.nth Nat.Prime N) at hlog
  rw [Nat.floor_natCast] at hp
  have hn : N ≤ Nat.primeCounting (Nat.nth Nat.Prime N) := by
    have e : Nat.primeCounting' (Nat.nth Nat.Prime N) = N :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime N
    exact e.ge.trans (Nat.monotone_primeCounting' (Nat.le_succ _))
  have hcN := (le_div_iff₀ (Real.log_pos hN)).mp ((Nat.cast_le.mpr hn).trans hp)
  have hh : (m:ℝ)*N ≤ Nat.nth Nat.Prime N := by
    apply le_of_mul_le_mul_left _ hc
    calc
      _ = N*(c*m) := by ring
      _ ≤ N*Real.log (Nat.nth Nat.Prime N) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ ≤ _ := hcN
  exact le_trans ((Nat.le_div_iff_mul_le h0).mpr (by exact_mod_cast hh)) (Nat.le_succ _)

lemma staircase (x y K : ℕ) :
    (∑ r ∈ range K,
      ((if r < x ∧ r ≤ y then (1:ℝ) else 0) - (if r ≤ x ∧ r < y then (1:ℝ) else 0))) =
    (if y < K ∧ y < x then (1:ℝ) else 0) - (if x < K ∧ x < y then (1:ℝ) else 0) := by
  have e (r : ℕ) :
      ((if r < x ∧ r ≤ y then (1:ℝ) else 0) - (if r ≤ x ∧ r < y then (1:ℝ) else 0)) =
      ((if r = y then (if y < x then (1:ℝ) else 0) else 0) -
       (if r = x then (if x < y then (1:ℝ) else 0) else 0)) := by
    rcases lt_trichotomy x y with h|h|h <;>
      by_cases a : r=x <;> by_cases b : r=y <;>
      simp only [a,b,if_true,if_false] <;> split_ifs <;> first | norm_num; done | omega
  simp_rw [e]
  rw [sum_sub_distrib,sum_ite_eq',sum_ite_eq']
  simp only [mem_range,ite_and]

lemma sameCell {x y K w : ℕ} (hw : 0 < w) (eq : x/w=y/w) (h : x/w<K) :
    (x,y) ∈ ((range K ×ˢ (range w ×ˢ range w)).image
      (fun z : ℕ × ℕ × ℕ => (w*z.1+z.2.1,w*z.1+z.2.2))) := by
  refine mem_image.mpr ⟨(x/w,x%w,y%w),?_,?_⟩
  · simp only [mem_product,mem_range]
    exact ⟨h,Nat.mod_lt _ hw,Nat.mod_lt _ hw⟩
  · exact Prod.ext (Nat.div_add_mod x w) (by dsimp;rw [eq,Nat.div_add_mod])

lemma gridSize {K w L : ℕ} (bound : K*w ≤ L) :
    let D := ((range K ×ˢ (range w ×ˢ range w)).image
      (fun z : ℕ × ℕ × ℕ => (w*z.1+z.2.1,w*z.1+z.2.2)))
    D ⊆ range L ×ˢ range L ∧ D.card ≤ K*w*w := by
  dsimp only
  constructor
  · intro p hp
    obtain ⟨⟨r,u,v⟩,hu,rfl⟩ := mem_image.mp hp
    simp only [mem_product,mem_range] at *
    have rle : w*r+w ≤ K*w := by
      rw [← Nat.mul_succ, mul_comm]
      exact Nat.mul_le_mul_right _ hu.1
    omega
  · exact card_image_le.trans (by simp [mul_assoc])

lemma energyBound {B m w s : ℕ} {C δ n : ℝ} (hB : 0 < B) (hm : 0 < m)
    (hs : 0 < s) (hw : m*w ≤ 2*s) (hn : 0 ≤ n)
    (hd : 0 < δ) (fine : 4*(B:ℝ)*C ≤ m*δ^2)
    (f : ℕ × ℕ → ℝ) (H : (s:ℝ)^2 * ∑ z ∈ range (2*B*s) ×ˢ range (2*B*s),
      f z ^ 2 ≤ C*n^2) (D : Finset (ℕ × ℕ))
    (sub : D ⊆ range (2*B*s) ×ˢ range (2*B*s)) (size : D.card ≤ B*m*w*w) :
    ∑ z ∈ D, f z ≤ δ*n := by
  have h : (m:ℝ) * w ≤ 2*s := by exact_mod_cast hw
  have a : (m:ℝ) * D.card ≤ 4*B*(s:ℝ)^2 := by
    calc
      _ ≤ (m:ℝ) * ((B:ℝ)*m*w*w) := by gcongr; exact_mod_cast size
      _ = B*((m:ℝ)*w)^2 := by ring
      _ ≤ B*(2*(s:ℝ))^2 := by gcongr
      _ = _ := by ring
  have b : (s:ℝ)^2 * ∑ z ∈ D, f z ^ 2 ≤ C*n^2 :=
    le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)) H
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m *(s:ℝ)^2 by positivity)
  calc
    _ ≤ (m:ℝ)*(s:ℝ)^2 * (D.card * ∑ z ∈ D, f z ^ 2) :=
      mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (by positivity)
    _ = ((m:ℝ)*D.card) * ((s:ℝ)^2 * ∑ z ∈ D, f z ^ 2) := by ring
    _ ≤ (4*B*(s:ℝ)^2) * (C*n^2) := by
      exact mul_le_mul a b (by positivity) (by positivity)
    _ = (4*(B:ℝ)*C) * ((s:ℝ)^2*n^2) := by ring
    _ ≤ ((m:ℝ)*δ^2) * ((s:ℝ)^2*n^2) := by gcongr
    _ = _ := by ring

lemma triple (i : ℕ) : 0 < d i ∧ 0 < d (i+1) ∧
    (Nat.nth Nat.Prime i + d i).Prime ∧ (Nat.nth Nat.Prime i + d i + d (i+1)).Prime := by
  rw [gapNext,gapNext]
  exact ⟨gapPos _,gapPos _,isPrime _,isPrime _⟩

lemma discrepancy (x y K w L : ℕ)
    (hw : 0 < w) (hL : 0 < L) (hK : L ≤ K*w) {a : ℝ} (ha : 0 ≤ a)
    (cell : x/w = y/w → x/w < K → 1 ≤ a) :
    |(2 * (if y ≤ x then (1:ℝ) else 0) - 1) -
      (∑ r ∈ range K, ((if r < x/w ∧ r ≤ y/w then (1:ℝ) else 0) -
                        (if r ≤ x/w ∧ r < y/w then (1:ℝ) else 0)))| ≤
      (x:ℝ) / L + a := by
  rw [staircase]
  have pos : 0 ≤ (x:ℝ) / L := by positivity
  have far (hx : K ≤ x/w) : 1 ≤ (x:ℝ) / L := by
    apply (one_le_div (by positivity : 0 < (L:ℝ))).mpr
    exact_mod_cast hK.trans ((Nat.le_div_iff_mul_le hw).mp hx)
  rcases lt_trichotomy (x/w) (y/w) with h|h|h
  · have n : ¬ y ≤ x := fun l => h.not_ge (Nat.div_le_div_right l)
    by_cases t : x/w < K
    · simp [n,h,h.not_gt,t]; positivity
    · have := far (by omega)
      simp [n,h,h.not_gt,t]; linarith
  · have z : 1 ≤ (x:ℝ)/L + a := by
      by_cases t : x/w < K
      · exact (cell h t).trans (le_add_of_nonneg_left pos)
      · exact (far (by omega)).trans (le_add_of_nonneg_right ha)
    simp only [h,lt_self_iff_false,and_false,if_false]
    split <;> norm_num <;> exact z
  · have l : y ≤ x := le_of_not_gt (fun t => h.not_ge (Nat.div_le_div_right t.le))
    by_cases t : y/w < K
    · simp [l,h,h.not_gt,t]; norm_num; positivity
    · have := far (by omega)
      simp [l,h,h.not_gt,t]; norm_num; linarith

lemma combine {K N L w : ℕ} (hw : 0 < w) (hL : 0 < L) (hK : L ≤ K*w)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (cell : ∀ i, d i / w = d (i+1) / w → d i / w < K → 1 ≤ a i) :
    |2 * (∑ i ∈ range N, if d (i+1) ≤ d i then (1:ℝ) else 0) - N| ≤
    |∑ r ∈ range K, ∑ i ∈ range N,
       ((if r < d i / w ∧ r ≤ d (i+1) / w then (1:ℝ) else 0) -
        (if r ≤ d i / w ∧ r < d (i+1) / w then (1:ℝ) else 0))| +
    ((∑ i ∈ range N, (d i:ℝ)) / L + ∑ i ∈ range N, a i) := by
  rw [sum_comm (s := range K) (t := range N),mul_sum,sum_div]
  rw [show (N:ℝ)=(∑ _i ∈ range N, (1:ℝ)) by simp,← sum_sub_distrib,← sum_add_distrib]
  rw [add_comm _ (∑ _ ∈ range N, _),← sub_le_iff_le_add]
  apply le_trans (abs_sub_abs_le_abs_sub _ _)
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  exact sum_le_sum fun i _ => discrepancy _ _ _ _ _ hw hL hK (ha i) (cell i)

lemma boundTriple {N B m w s : ℕ} (hB : 0 < B) (hm : 0 < m) (hs : 0 < s)
    (hw : 0 < w) (hw' : m*w ≤ 2*s)
    {C δ : ℝ} (hd : 0 < δ) (fine : 4*(B:ℝ)*C ≤ m*δ^2)
    (sieve : (s:ℝ)^2 * (∑ z ∈ range (2*B*s) ×ˢ range (2*B*s),
      (∑ i ∈ range N, if 0 < z.1 ∧ 0 < z.2 ∧
        (Nat.nth Nat.Prime i + z.1).Prime ∧ (Nat.nth Nat.Prime i + z.1 + z.2).Prime
        then (1:ℝ) else 0)^2) ≤ C * (N:ℝ)^2) :
    ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧
      (∀ i, d i / w = d (i+1) / w → d i / w < B*m → 1 ≤ a i) ∧
      ∑ i ∈ range N, a i ≤ δ*N := by
  let D := ((range (B*m) ×ˢ (range w ×ˢ range w)).image
      (fun z : ℕ × ℕ × ℕ => (w*z.1+z.2.1,w*z.1+z.2.2)))
  let T (i : ℕ) (z : ℕ × ℕ) : ℝ := if 0 < z.1 ∧ 0 < z.2 ∧
        (Nat.nth Nat.Prime i + z.1).Prime ∧ (Nat.nth Nat.Prime i + z.1 + z.2).Prime
        then 1 else 0
  have nonneg (i z) : 0 ≤ T i z := by unfold T; split <;> norm_num
  refine ⟨fun i => ∑ z ∈ D, T i z, fun i => sum_nonneg fun z _ => nonneg i z,?_,?_⟩
  · intro i eq lt
    have e : T i (d i,d (i+1)) = 1 := if_pos (triple i)
    exact e.ge.trans (single_le_sum (f := T i) (fun z _ => nonneg i z) (sameCell hw eq lt))
  · have lr : B*m*w ≤ 2*B*s := by
      rw [mul_assoc,mul_comm 2 B,mul_assoc B 2]
      exact Nat.mul_le_mul_left _ hw'
    obtain ⟨sub,sz⟩ := gridSize lr
    rw [sum_comm]
    exact energyBound hB hm hs hw' (Nat.cast_nonneg _) hd fine
      (fun z => ∑ i ∈ range N, T i z) sieve D sub sz

lemma reflection (h : H1) {m K : ℕ} (hm : 0 < m) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, let w := (Nat.nth Nat.Prime N / N + 1) / m + 1
    |∑ r ∈ range K, ∑ i ∈ range N,
       ((if r < d i / w ∧ r ≤ d (i+1) / w then (1:ℝ) else 0) -
        (if r ≤ d i / w ∧ r < d (i+1) / w then (1:ℝ) else 0))| ≤ δ*N := by
  have ht := tendsto_finsetSum (range K) (fun r _ => h m hm r)
  rw [sum_const_zero] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht δ hd, eventually_gt_atTop 0] with N hN hp
  dsimp only at *
  rw [Real.dist_eq,sub_zero,← sum_div,abs_div,Nat.abs_cast] at hN
  exact ((div_lt_iff₀ (by positivity : 0 < (N:ℝ))).mp hN).le

lemma tailBound {B N s : ℕ} (hB : 0 < B) (hs : 0 < s)
    (scale : Nat.nth Nat.Prime N ≤ N*s)
    {δ : ℝ} (far : 1 ≤ δ*B) :
    (∑ i ∈ range N, (d i:ℝ)) / ((B*s:ℕ):ℝ) ≤ δ*N := by
  apply (div_le_iff₀ (by positivity : 0 < ((B*s:ℕ):ℝ))).mpr
  have ht : (∑ i ∈ range N, d i) ≤ N*s := by have := gapSum N; omega
  calc
    _ ≤ (N:ℝ)*s := by exact_mod_cast ht
    _ ≤ (δ*B)*((N:ℝ)*s) := le_mul_of_one_le_left (by positivity) far
    _ = _ := by push_cast; ring

lemma signedBound (h : H1) (sieve : H2) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
    |2 * (∑ i ∈ range N, if d (i+1) ≤ d i then (1:ℝ) else 0) - N| ≤ 3*δ*N := by
  obtain ⟨B,hb⟩ := exists_nat_gt (1/δ)
  have hB : 0 < B := by exact_mod_cast (lt_trans (by positivity : 0 < (1:ℝ)/δ) hb)
  have far : 1 ≤ δ*B := by rw [mul_comm];exact ((div_lt_iff₀ hd).mp hb).le
  obtain ⟨C,hC,H⟩ := sieve (2*B) (by positivity)
  obtain ⟨m,hf⟩ := exists_nat_gt (4*B*C/δ^2)
  have hm : 0 < m := by exact_mod_cast (lt_trans (by positivity : 0 < 4*B*C/δ^2) hf)
  have fine := ((div_lt_iff₀ (by positivity : 0 < δ^2)).mp hf).le
  filter_upwards [H, eventuallyLarge m, reflection (K:=B*m) h hm hd,
    eventually_gt_atTop 0] with N hN hlarge href hn
  let s := Nat.nth Nat.Prime N / N + 1
  let w := s/m + 1
  have hs : 0 < s := Nat.succ_pos _
  have hw : 0 < w := Nat.succ_pos _
  have up : m*w ≤ 2*s := by
    have hu := Nat.mul_div_le s m
    change m ≤ s at hlarge
    unfold w
    rw [mul_add,mul_one]
    omega
  have low : B*s ≤ B*m*w := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left B (upperScale hm)
  obtain ⟨a,ha,hc,he⟩ := boundTriple hB hm hs hw up hd fine hN
  have ht := tailBound hB hs (upperScale hn) far (N:=N) (s:=s)
  apply le_trans (combine (N:=N) hw (by positivity) low a ha hc)
  calc
    _ ≤ δ*N + (δ*N+δ*N) := add_le_add href (add_le_add ht he)
    _ = _ := by ring

/-- The divisor majorant has bounded mean, including the convention W(0) = 0. -/
lemma divisorAverage (L : ℕ) :
    ∑ k ∈ range L, (∑ a ∈ k.divisors, 1 / (a:ℝ) ^ (1/2:ℝ)) ≤
      L * (∑' a : ℕ, 1 / (a:ℝ) ^ (3/2:ℝ)) := by
  let f (a : ℕ) := 1 / (a:ℝ) ^ (1/2:ℝ)
  let g (a : ℕ) := 1 / (a:ℝ) ^ (3/2:ℝ)
  have h (k : ℕ) (hk : k ∈ range (L+1)) :
      (∑ a ∈ k.divisors, f a) =
      ∑ a ∈ range (L+1), if k ≠ 0 ∧ a ∣ k then f a else 0 := by
    rw [← sum_filter]
    have hd : k.divisors = (range (L+1)).filter (fun a => k ≠ 0 ∧ a ∣ k) := by
      ext a
      simp only [Nat.mem_divisors,mem_filter,mem_range]
      exact ⟨fun ⟨t,u⟩ => ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero u) t)
        (mem_range.mp hk),u,t⟩,fun ⟨_,u,t⟩ => ⟨t,u⟩⟩
    rw [hd]
  have key (a : ℕ) : (L:ℝ)/a*f a = L*g a := by
    rcases eq_or_ne a 0 with rfl|ha
    · simp [f,g,Real.zero_rpow]
    unfold f g
    rw [show (3/2:ℝ)=1+1/2 by norm_num, Real.rpow_add (by positivity),Real.rpow_one]
    ring
  change ∑ k ∈ range L, (∑ a ∈ k.divisors, f a) ≤ L * ∑' a, g a
  calc
    _ ≤ ∑ k ∈ range (L+1), ∑ a ∈ k.divisors, f a := by
      rw [sum_range_succ]
      apply le_add_of_nonneg_right
      exact sum_nonneg fun a _ => by unfold f; positivity
    _ = ∑ a ∈ range (L+1), ((L/a:ℕ):ℝ)*f a := by
      rw [sum_congr rfl h,sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter, sum_const, Nat.card_multiples',nsmul_eq_mul]
    _ ≤ ∑ a ∈ range (L+1), L*g a := by
      refine sum_le_sum fun a _ => ?_
      rw [← key]
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le (by unfold f; positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      have hg : Summable g := Real.summable_one_div_nat_rpow.mpr (by norm_num)
      exact mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun k _ => by unfold g; positivity))
        (by positivity)

lemma boxMean (W : ℕ → ℝ) (hp : ∀ i, 0 ≤ W i) {Z : ℝ} (hz : 0 ≤ Z)
    (mean : ∀ n : ℕ, (∑ i ∈ range n, W i) ≤ n*Z) (L : ℕ) :
    (∑ z ∈ range L ×ˢ range L, (W z.1 + W z.2 + W (z.1 + z.2))) ≤ 4*Z*(L:ℝ)^2 := by
  have shift (x : ℕ) (hx : x ∈ range L) : (∑ y ∈ range L, W (x+y)) ≤ 2*L*Z := by
    have h := mean (x+L)
    rw [sum_range_add] at h
    have h' : ((x+L:ℕ):ℝ) ≤ 2*L := by exact_mod_cast (show x+L≤2*L by simp at hx;omega)
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun i _ => hp i))
      (h.trans (mul_le_mul_of_nonneg_right h' hz))
  rw [sum_product]
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  have es := sum_le_sum shift
  rw [sum_const,card_range,nsmul_eq_mul] at es
  linarith only [es,mul_le_mul_of_nonneg_left (mean L) (Nat.cast_nonneg (α:=ℝ) L)]

/-- One possible input for the mean-square estimate: allow an explicit divisor
weight at each of the three distances between the primes. -/
lemma ofPointwise
    (point : ∀ A : ℕ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let s := Nat.nth Nat.Prime N / N + 1
      let W (k : ℕ) := ∑ a ∈ k.divisors, 1 / (a:ℝ) ^ (1/2:ℝ)
      ∀ z ∈ range (A*s) ×ˢ range (A*s),
        (s:ℝ)^4 * (∑ i ∈ range N, if 0 < z.1 ∧ 0 < z.2 ∧
          (Nat.nth Nat.Prime i + z.1).Prime ∧ (Nat.nth Nat.Prime i + z.1 + z.2).Prime
          then (1:ℝ) else 0)^2 ≤ C * (N:ℝ)^2 * (W z.1 + W z.2 + W (z.1+z.2))) : H2 := by
  intro A hA
  obtain ⟨C,hC,h⟩ := point A hA
  let W (k : ℕ) := ∑ a ∈ k.divisors, 1 / (a:ℝ) ^ (1/2:ℝ)
  let Z := ∑' a : ℕ, 1 / (a:ℝ) ^ (3/2:ℝ)
  have hZ : 0 ≤ Z := tsum_nonneg fun i => by positivity
  have hw (k : ℕ) : 0 ≤ W k := sum_nonneg fun a _ => by positivity
  refine ⟨4*C*Z*A^2+1,by positivity,?_⟩
  filter_upwards [h] with N hN
  let s := Nat.nth Nat.Prime N / N + 1
  have hs : 0 < s := Nat.succ_pos _
  have t := sum_le_sum hN
  rw [← mul_sum, ← mul_sum] at t
  have u := boxMean W hw hZ divisorAverage (A*s)
  have v := t.trans (mul_le_mul_of_nonneg_left u (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ)^2)
  rw [← mul_assoc,← pow_add]
  apply v.trans
  push_cast
  nlinarith only [mul_nonneg (sq_nonneg (s:ℝ)) (sq_nonneg (N:ℝ))]

lemma endpoint (N : ℕ) :
    (∑ i ∈ range N, if 1 ≤ i ∧ d i ≤ d (i-1) then (1:ℝ) else 0) +
      (if 1 ≤ N ∧ d N ≤ d (N-1) then (1:ℝ) else 0) =
    (∑ i ∈ range N, if d (i+1) ≤ d i then (1:ℝ) else 0) := by
  rw [← sum_range_succ,sum_range_succ']
  simp

theorem main : H1 → H2 → OMA.R_oeis_a331544_R1.H1 := by
  intro h s
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hd : 0 < ε/4 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  filter_upwards [signedBound h s hd, eventually_ge_atTop k,
    eventually_gt_atTop 0] with N hn hkn hp
  have hN : 0 < (N:ℝ) := by positivity
  have lk : 2 < ε*N := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (hk.trans_le (by exact_mod_cast hkn))
  rw [endpoint N |>.symm] at hn
  rw [Real.dist_eq,div_sub' hN.ne',abs_div,abs_of_pos hN,div_lt_iff₀ hN]
  rcases abs_le.mp hn with ⟨hl,hu⟩
  rw [abs_lt]
  split_ifs at hl hu <;> constructor <;> linarith

end OMA.R_oeis_a331544_R1_H1_R1
